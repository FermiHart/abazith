/* SPDX-License-Identifier: BSD-3-Clause
   SPDX-FileCopyrightText: 2026 F E R M I ∞ H A R T <contact@fermihart.com>

   Copyright (c) 2026, F E R M I ∞ H A R T
   https://github.com/fermihart  ·  contact@fermihart.com

   BSD 3-Clause License

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are met:

   1. Redistributions of source code must retain the above copyright notice,
      this list of conditions and the following disclaimer.

   2. Redistributions in binary form must reproduce the above copyright notice,
      this list of conditions and the following disclaimer in the documentation
      and/or other materials provided with the distribution.

   3. Neither the name of the copyright holder nor the names of its contributors
      may be used to endorse or promote products derived from this software
      without specific prior written permission.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
   AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
   IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
   ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE
   LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
   CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
   SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
   INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
   CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
   ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
   POSSIBILITY OF SUCH DAMAGE.
*/
/* =====================================================================
   ABAZITH ENGINE  ·  abazith.c  ·  v3.0 (unified CLI + TUI)
   ---------------------------------------------------------------------
   NON-OFFICIAL C11 implementation (no external dependencies beyond
   ncurses for the interface) of the Abazith system
   (https://abazith.com/), created by Samuel Alderson and Matt Garrett:
   24 sound elements x 5 registers = 120 glyphs.

   This single file contains ALL subsystems:
     · System model       : elements, registers, glyphs, syllables
     · G2P engine         : Latin text -> glyph sequence (PT/EN)
     · SVG renderer       : official glyphs, word, grid and wheel
     · HTML playground    : clickable wheel/grid, WebAudio sound, quiz
     · DSP synthesizer    : formant/biquad synthesis -> WAV file
     · Persistent lexicon : open hash table + FNV-1a + CRC32 + file
     · Analyzer           : histogram, energy density, entropy
     · Game and discovery : deterministic quiz + element of the day
     · CLI / REPL         : dispatch through a function-pointer table
     · Selftest           : internal verification battery
     · ncurses TUI        : seven panels, terminal art, UTF-8 editor,
                            popups, polar wheel, mouse, export and lexicon

   Usage modes:
     ./abazith                 opens the TUI (ncurses interface)
     ./abazith tui             opens the TUI explicitly
     ./abazith repl            opens the text REPL
     ./abazith <command> ...   runs one command and exits
     ./abazith help            lists the commands

   Build (requires ncursesw):
     make                      (or the command below)
     gcc -O2 -std=c11 -Wall -Wextra -o abazith abazith.c -lncursesw -lm
   Debian/Ubuntu: sudo apt install libncurses-dev
   Fedora:        sudo dnf install ncurses-devel
   The TUI uses UTF-8; run it in a terminal with a UTF-8 locale.

   NOTE: the transliteration rules and the element "essences" are
   LOCAL DEMONSTRATION HEURISTICS. The glyph outlines follow the
   official chart published at abazith.com; the official meanings are
   in the Grid/Wheel there.

   Local implementation: F E R M I ∞ H A R T · contact@fermihart.com
   github.com/fermihart · BSD-3-Clause license (full text above and in
   the LICENSE file).
   ===================================================================== */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#define _XOPEN_SOURCE_EXTENDED 1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdbool.h>
#include <math.h>
#include <time.h>
#include <ctype.h>
#include <locale.h>
#include <signal.h>
#include <stdarg.h>
#include <unistd.h>
#include <ncurses.h>

#define PI 3.14159265358979323846
#define FS 44100
#define AZ_VERSION "3.0"

/* ------------------------------------------------------------------ */
/* 0. Basic utilities                                                  */
/* ------------------------------------------------------------------ */
static void die(const char *msg){ fprintf(stderr,"fatal error: %s\n",msg); exit(1); }
static void *xmalloc(size_t n){ void *p=malloc(n?n:1); if(!p) die("out of memory"); return p; }
static void *xcalloc(size_t n,size_t s){ void *p=calloc(n?n:1,s?s:1); if(!p) die("out of memory"); return p; }
static void *xrealloc(void *p,size_t n){ void *q=realloc(p,n?n:1); if(!q) die("out of memory"); return q; }
static char *xstrdup(const char *s){ size_t n=strlen(s)+1; char *p=xmalloc(n); memcpy(p,s,n); return p; }

/* Dynamic byte vector (serialization / buffer building) */
typedef struct { uint8_t *v; size_t n, cap; } ByteBuf;
static void bb_need(ByteBuf *b,size_t extra){
    if(b->n+extra>b->cap){ b->cap=(b->cap?b->cap*2:256);
        while(b->cap<b->n+extra) b->cap*=2;
        b->v=xrealloc(b->v,b->cap);
    }
}
static void bb_u8 (ByteBuf *b,uint8_t x){ bb_need(b,1); b->v[b->n++]=x; }
static void bb_u16(ByteBuf *b,uint16_t x){ bb_u8(b,(uint8_t)x); bb_u8(b,(uint8_t)(x>>8)); }
static void bb_u32(ByteBuf *b,uint32_t x){ bb_u16(b,(uint16_t)x); bb_u16(b,(uint16_t)(x>>16)); }
static void bb_u64(ByteBuf *b,uint64_t x){ bb_u32(b,(uint32_t)x); bb_u32(b,(uint32_t)(x>>32)); }
static void bb_mem(ByteBuf *b,const void *p,size_t n){ bb_need(b,n); memcpy(b->v+b->n,p,n); b->n+=n; }
static void bb_str(ByteBuf *b,const char *s){ size_t n=strlen(s); bb_u16(b,(uint16_t)n); bb_mem(b,s,n); }

/* CRC32 (reflected polynomial 0xEDB88320) */
static uint32_t crc_tab[256]; static bool crc_ready=false;
static void crc_init(void){
    for(uint32_t i=0;i<256;i++){ uint32_t c=i;
        for(int k=0;k<8;k++) c=(c&1)?0xEDB88320u^(c>>1):c>>1;
        crc_tab[i]=c;
    }
    crc_ready=true;
}
static uint32_t crc32(const void *data,size_t n){
    if(!crc_ready) crc_init();
    const uint8_t *p=data; uint32_t c=0xFFFFFFFFu;
    for(size_t i=0;i<n;i++) c=crc_tab[(c^p[i])&0xFF]^(c>>8);
    return c^0xFFFFFFFFu;
}

/* UTF-8 folding -> uppercase ASCII (common Latin accents).
   Note: ç/Ç become "SS" (not "S") so the pipeline tells
   "CAÇA" from "CASA" before the intervocalic S -> Z rule.          */
static const char *C3_MAP[64]={
 "A","A","A","A","A","A","AE","SS","E","E","E","E","I","I","I","I",
 "D","N","O","O","O","O","O"," ","O","U","U","U","U","Y","TH","SS",
 "A","A","A","A","A","A","AE","SS","E","E","E","E","I","I","I","I",
 "D","N","O","O","O","O","O"," ","O","U","U","U","U","Y","TH","Y"};
static void fold_utf8(const char *src,char *dst,size_t cap){
    size_t o=0; const unsigned char *s=(const unsigned char*)src;
    while(*s && o+3<cap){
        if(s[0]==0xC3 && s[1]>=0x80 && s[1]<=0xBF){
            const char *m=C3_MAP[s[1]-0x80];
            while(*m && o+1<cap) dst[o++]=*m++;
            s+=2;
        } else if((*s>='a'&&*s<='z')||(*s>='A'&&*s<='Z')){
            dst[o++]=(char)toupper(*s); s++;
        } else if(*s==' '||*s=='\t'||*s=='\n'||*s=='\r'){
            dst[o++]=' '; s++;
        } else if(*s>=0x80){ s++; }        /* other UTF-8: skip */
        else { s++; }                       /* punctuation: skip */
    }
    dst[o]=0;
    /* squeeze spaces */
    size_t r=0,w=0; bool sp=false;
    while(dst[r]){ if(dst[r]==' '){ if(!sp&&w) dst[w++]=' '; sp=true; }
                   else { dst[w++]=dst[r]; sp=false; } r++; }
    if(w&&dst[w-1]==' ') w--;
    dst[w]=0;
}

/* ------------------------------------------------------------------ */
/* 1. The Abazith system model                                         */
/* ------------------------------------------------------------------ */
enum { M_VOGAL, M_PLOSIVA, M_FRICATIVA, M_AFRIC, M_NASAL, M_APROX };
enum { FAM_VOGAL, FAM_PLOSIVA, FAM_FRICATIVA, FAM_SONORANTE };
enum { REG_A=0, REG_U=1, REG_GERAL=2, REG_I=3, REG_E=4 };
enum { EL_AE=0,EL_B,EL_G,EL_D,EL_I,EL_Z,EL_V,EL_L,EL_R,EL_H,EL_T,EL_J,
       EL_Y,EL_K,EL_W,EL_M,EL_N,EL_S,EL_O,EL_F,EL_P,EL_CH,EL_SH,EL_TH,
       N_ELEM=24 };

typedef struct {
    const char *name;    /* element name on the wheel       */
    const char *ipa;     /* approximate phonetic value      */
    int manner;          /* manner of articulation          */
    int family;          /* glyph shape family              */
    int voiced;          /* voiced?                         */
    int sides;           /* sides/points/cycles/rings       */
    double hp;           /* high-pass coeff. for fricatives */
    const char *essence; /* LOCAL interpretive summary      */
} Element;

/* Wheel order (abazith.com): AE B G D I Z V L R H T J Y K W M N S O F P CH SH TH */
static const Element ELEMENTS[N_ELEM]={
 {"AE","ae",M_VOGAL,FAM_VOGAL,1,2,0.0,"primordial opening, the breath that begins"},
 {"B","b",M_PLOSIVA,FAM_PLOSIVA,1,4,0.0,"closure and release, body that is born"},
 {"G","g",M_PLOSIVA,FAM_PLOSIVA,1,5,0.0,"guttural impact, mass that moves"},
 {"D","d",M_PLOSIVA,FAM_PLOSIVA,1,4,0.0,"delimitation, the cut that gives shape"},
 {"I","i",M_VOGAL,FAM_VOGAL,1,1,0.0,"intensity, the point that asserts itself"},
 {"Z","z",M_FRICATIVA,FAM_FRICATIVA,1,5,0.93,"continuous vibration, buzz that permeates"},
 {"V","v",M_FRICATIVA,FAM_FRICATIVA,1,4,0.86,"conveyance, flow that crosses"},
 {"L","l",M_APROX,FAM_SONORANTE,1,3,0.0,"surface where radiation arrives (R lesson)"},
 {"R","r",M_APROX,FAM_SONORANTE,1,4,0.0,"source and radiation: leave, circle, return (official)"},
 {"H","h",M_FRICATIVA,FAM_FRICATIVA,0,3,0.55,"free breath, space between things"},
 {"T","t",M_PLOSIVA,FAM_PLOSIVA,0,3,0.0,"tension, the touch that separates"},
 {"J","j",M_AFRIC,FAM_FRICATIVA,1,4,0.82,"junction, leap between states"},
 {"Y","y",M_APROX,FAM_SONORANTE,1,3,0.0,"passage, bridge that connects"},
 {"K","k",M_PLOSIVA,FAM_PLOSIVA,0,4,0.0,"dry cut, structure that sustains"},
 {"W","w",M_APROX,FAM_SONORANTE,1,6,0.0,"wave, embrace that involves"},
 {"M","m",M_NASAL,FAM_SONORANTE,1,5,0.0,"inner mass, what nurtures from within"},
 {"N","n",M_NASAL,FAM_SONORANTE,1,6,0.0,"inner continuity, thread that follows"},
 {"S","s",M_FRICATIVA,FAM_FRICATIVA,0,6,0.96,"subtle spreading, what diffuses"},
 {"O","o",M_VOGAL,FAM_VOGAL,1,3,0.0,"totality: physical and energetic together (R lesson)"},
 {"F","f",M_FRICATIVA,FAM_FRICATIVA,0,4,0.88,"soft friction, diffusion at the edge"},
 {"P","p",M_PLOSIVA,FAM_PLOSIVA,0,5,0.0,"pulse, projection that departs"},
 {"CH","tsh",M_AFRIC,FAM_FRICATIVA,0,3,0.82,"full rupture, bursting forth"},
 {"SH","sh",M_FRICATIVA,FAM_FRICATIVA,0,5,0.82,"serene spreading, field that calms"},
 {"TH","th",M_FRICATIVA,FAM_FRICATIVA,0,4,0.92,"threshold, crossing between inside and outside"},
};

static const char *REG_NAME[5]={
 "Physical","Veiled physical","General","Embodied energetic","Energetic"};
static const char REG_VOWEL[5]={'A','U',0,'I','E'};
static const char *REG_SHORT[5]={"A","U","·","I","E"};

typedef struct { int el; int reg; } AzGlyph;      /* el=-1: separator */
typedef struct { AzGlyph *v; size_t n,cap; } AzWord;

static void aw_push(AzWord *w,int el,int reg){
    if(w->n==w->cap){ w->cap=w->cap?w->cap*2:16; w->v=xrealloc(w->v,w->cap*sizeof(AzGlyph)); }
    w->v[w->n].el=el; w->v[w->n].reg=reg; w->n++;
}
static void aw_free(AzWord *w){ free(w->v); w->v=NULL; w->n=w->cap=0; }

static void glyph_name(const AzGlyph *g,char *out){
    if(g->el<0){ strcpy(out,"|"); return; }
    if(g->el==EL_AE){
        if(g->reg==REG_GERAL){ strcpy(out,"AE"); }
        else { out[0]=REG_VOWEL[g->reg]; out[1]=REG_VOWEL[g->reg]; out[2]=0; }
        return;
    }
    strcpy(out,ELEMENTS[g->el].name);
    if(g->reg!=REG_GERAL){ size_t l=strlen(out); out[l]=REG_VOWEL[g->reg]; out[l+1]=0; }
}
static void word_strip(const AzWord *w,char *out,size_t cap){
    if(cap) out[0]=0;
    size_t o=0; char nm[8];
    for(size_t i=0;i<w->n && o+10<cap;i++){
        glyph_name(&w->v[i],nm);
        o+=(size_t)snprintf(out+o,cap-o,"%s[%s]",i?" ":"",nm);
    }
}
/* Approximate phonetic reading: element IPA + register vowel.
   E.g.: [KA] [SA] -> "ka sa"; [THU] -> "thu"; [II] -> "i".         */
static void word_spell(const AzWord *w,char *out,size_t cap){
    if(!cap) return;
    out[0]=0; size_t o=0;
    for(size_t i=0;i<w->n&&o+16<cap;i++){
        const AzGlyph *g=&w->v[i];
        char syl[16];
        if(g->el<0) snprintf(syl,sizeof syl,"|");
        else if(g->el==EL_AE){
            if(g->reg==REG_GERAL) snprintf(syl,sizeof syl,"ae");
            else snprintf(syl,sizeof syl,"%c",(char)tolower((unsigned char)REG_VOWEL[g->reg]));
        } else {
            const char *ipa=ELEMENTS[g->el].ipa;
            if(g->reg==REG_GERAL) snprintf(syl,sizeof syl,"%s",ipa);
            else snprintf(syl,sizeof syl,"%s%c",ipa,(char)tolower((unsigned char)REG_VOWEL[g->reg]));
        }
        o+=(size_t)snprintf(out+o,cap-o,"%s%s",i?" ":"",syl);
    }
}

/* ------------------------------------------------------------------ */
/* 2. G2P engine (grapheme -> glyph). Local heuristic, PT and EN.      */
/*    Core rule: a vowel after a consonant becomes that consonant's    */
/*    REGISTER (each glyph = one syllable). Consonant + O = closed     */
/*    consonant + glyph O, as in official RO. No vowel -> General.     */
/*    v3: more contextual rules (see az_parse) for PT and EN.          */
/* ------------------------------------------------------------------ */
static int g_lang=1; /* 0=PT, 1=EN */

static int reg_of_vowel(char v){
    switch(v){case 'A':return REG_A;case 'U':return REG_U;
              case 'I':return REG_I;case 'E':return REG_E;}
    return REG_GERAL;
}
static int single_cons(char c,char next){
    switch(c){
    case 'B':return EL_B; case 'D':return EL_D; case 'F':return EL_F;
    case 'G':return (!g_lang&&(next=='E'||next=='I'))?EL_J:EL_G;
    case 'H':return EL_H; case 'J':return EL_J; case 'K':return EL_K;
    case 'L':return EL_L; case 'M':return EL_M; case 'N':return EL_N;
    case 'P':return EL_P; case 'Q':return EL_K; case 'R':return EL_R;
    case 'S':return EL_S; case 'T':return EL_T; case 'V':return EL_V;
    case 'W':return EL_W; case 'X':return g_lang?EL_S:EL_SH;
    case 'Y':return EL_Y; case 'Z':return EL_Z;
    case 'C':return (next=='E'||next=='I')?EL_S:EL_K;
    }
    return -1;
}
static bool is_vowel(char c){ return c=='A'||c=='E'||c=='I'||c=='O'||c=='U'; }

static void az_parse(const char *s,AzWord *w){
    int pend=-1; size_t i=0,L=strlen(s);
    bool had_vowel=false;
    while(i<L){
        char c=s[i];
        if(c==' '){ if(pend>=0){aw_push(w,pend,REG_GERAL);pend=-1;} aw_push(w,-1,-1); had_vowel=false; i++; continue; }
        /* --- digraphs / trigraphs --- */
        if(i+1<L){
            char a=c,b=s[i+1]; int seq[2]={-1,-1},ns=0,adv=0; bool silent=false;
            if(a=='C'&&b=='H'){ seq[0]=g_lang?EL_CH:EL_SH; ns=1; adv=2; }
            else if(a=='S'&&b=='H'){ seq[0]=EL_SH; ns=1; adv=2; }
            else if(a=='T'&&b=='H'){ seq[0]=g_lang?EL_TH:EL_T; ns=1; adv=2; }
            else if(a=='P'&&b=='H'){ seq[0]=EL_F; ns=1; adv=2; }
            else if(a=='T'&&b=='C'&&i+2<L&&s[i+2]=='H'){ seq[0]=EL_CH; ns=1; adv=3; }
            else if(!g_lang&&a=='L'&&b=='H'){ seq[0]=EL_L;seq[1]=EL_Y; ns=2; adv=2; }
            else if(!g_lang&&a=='N'&&b=='H'){ seq[0]=EL_N;seq[1]=EL_Y; ns=2; adv=2; }
            else if(a=='R'&&b=='R'){ seq[0]=EL_R; ns=1; adv=2; }
            else if(a=='S'&&b=='S'){ seq[0]=EL_S; ns=1; adv=2; }
            else if(a=='Q'&&b=='U'){
                char n2=(i+2<L)?s[i+2]:' ';
                if((!g_lang&&(n2=='A'||n2=='O'))||g_lang){ seq[0]=EL_K;seq[1]=EL_W; ns=2; }
                else { seq[0]=EL_K; ns=1; }
                adv=2;
            }
            else if(!g_lang&&a=='G'&&b=='U'&&i+2<L){
                char n2=s[i+2];
                if(n2=='E'||n2=='I'){ seq[0]=EL_G; ns=1; adv=2; }
                else if(n2=='A'||n2=='O'){ seq[0]=EL_G;seq[1]=EL_W; ns=2; adv=2; }
            }
            else if(g_lang&&a=='W'&&b=='H'){ seq[0]=EL_W; ns=1; adv=2; }
            else if(g_lang&&a=='C'&&b=='K'){ seq[0]=EL_K; ns=1; adv=2; }
            else if(g_lang&&a=='N'&&b=='G'){ seq[0]=EL_N; ns=1; adv=2; }
            else if(g_lang&&a=='E'&&b=='E'){ seq[0]=EL_I; ns=1; adv=2; }
            else if(g_lang&&a=='D'&&b=='G'&&i+2<L&&s[i+2]=='E'){ seq[0]=EL_J; ns=1; adv=3; }
            else if(g_lang&&a=='G'&&b=='H'&&i>0&&is_vowel(s[i-1])){ silent=true; adv=2; }
            if(ns||silent){
                if(pend>=0){ aw_push(w,pend,REG_GERAL); pend=-1; }
                for(int k=0;k<ns-1;k++) aw_push(w,seq[k],REG_GERAL);
                if(ns) pend=seq[ns-1];
                i+=(size_t)adv; continue;
            }
        }
        /* --- vowels --- */
        if(is_vowel(c)){
            /* Silent final E (magic E) in English: MAKE -> [MA][K];
               but THE/BE/HE keep the E (no vowel before it).             */
            if(g_lang&&c=='E'&&i==L-1&&pend>=0&&had_vowel){
                aw_push(w,pend,REG_GERAL); pend=-1; i++; continue;
            }
            had_vowel=true;
            if(pend>=0){
                if(c=='O'){ aw_push(w,pend,REG_GERAL); aw_push(w,EL_O,REG_GERAL); }
                else aw_push(w,pend,reg_of_vowel(c));
                pend=-1;
            } else {
                switch(c){
                case 'A': aw_push(w,EL_AE,REG_A); break;
                case 'E': aw_push(w,EL_AE,REG_E); break;
                case 'I': aw_push(w,EL_I,REG_GERAL); break;
                case 'O': aw_push(w,EL_O,REG_GERAL); break;
                case 'U': aw_push(w,EL_W,REG_U); break; /* local approximation */
                }
            }
            i++; continue;
        }
        /* --- single consonants --- */
        {
            char prev=i?s[i-1]:' ';
            char next=(i+1<L)?s[i+1]:' ';
            int el=single_cons(c,next);
            if(el<0){ i++; continue; }
            if(!g_lang&&c=='S'&&is_vowel(prev)&&is_vowel(next)) el=EL_Z; /* CASA */
            if(c=='X'){
                if(g_lang){ /* English: X = /ks/ */
                    if(pend>=0){ aw_push(w,pend,REG_GERAL); pend=-1; }
                    aw_push(w,EL_K,REG_GERAL); pend=EL_S;
                    i++; continue;
                }
                if(!is_vowel(next)) el=EL_S;                       /* text   */
                else if(prev=='E'&&(i==1||s[i-2]==' ')) el=EL_Z;  /* exam   */
                /* otherwise SH: xícara, abacaxi */
            }
            if(pend>=0){ aw_push(w,pend,REG_GERAL); pend=-1; }
            pend=el;
            i++;
        }
    }
    if(pend>=0) aw_push(w,pend,REG_GERAL);
    while(w->n&&w->v[w->n-1].el<0) w->n--; /* trim trailing separator */
}
static void az_from_text(const char *text,AzWord *w){
    char *fold=xmalloc(strlen(text)*3+8);
    fold_utf8(text,fold,strlen(text)*3+8);
    az_parse(fold,w);
    free(fold);
}

/* ------------------------------------------------------------------ */
/* 3. Glyph renderer (official chart from abazith.com)                  */
/*    Paths come from GLYPH_PATH (abazith_glyphs.h): the same 24x24     */
/*    official outline feeds the wheel, the grid, the playground and   */
/*    the TUI text art, so one glyph looks the same everywhere.         */
/* ------------------------------------------------------------------ */
#define COL_BG "#0d0f14"
#define COL_INK "#e9e4d6"
#define COL_ACC "#d9a441"
#define COL_DIM "#565d6e"

static void svg_open(FILE *f,int w,int h){
    fprintf(f,"<svg xmlns='http://www.w3.org/2000/svg' width='%d' height='%d' "
              "viewBox='0 0 %d %d'>\n",w,h,w,h);
    fprintf(f,"<rect width='%d' height='%d' fill='%s'/>\n",w,h,COL_BG);
}
static void svg_close(FILE *f){ fprintf(f,"</svg>\n"); }
static void svg_circle(FILE *f,double cx,double cy,double r,double sw,const char *col,const char *dash){
    fprintf(f,"<circle cx='%.2f' cy='%.2f' r='%.2f' fill='none' stroke='%s' stroke-width='%.2f'",cx,cy,r,col,sw);
    if(dash) fprintf(f," stroke-dasharray='%s'",dash);
    fprintf(f,"/>\n");
}
static void svg_dot(FILE *f,double cx,double cy,double r,const char *col){
    fprintf(f,"<circle cx='%.2f' cy='%.2f' r='%.2f' fill='%s'/>\n",cx,cy,r,col);
}
static void svg_escape(FILE *f,const char *s){
    for(const unsigned char *p=(const unsigned char *)s;*p;p++){
        if(*p<0x20&&*p!='\t'&&*p!='\n'&&*p!='\r') continue;
        switch(*p){
        case '&':  fputs("&amp;",f);  break;
        case '<':  fputs("&lt;",f);   break;
        case '>':  fputs("&gt;",f);   break;
        case '\'': fputs("&apos;",f); break;
        case '"':  fputs("&quot;",f); break;
        default:   fputc(*p,f);       break;
        }
    }
}
static void svg_text(FILE *f,double x,double y,int size,const char *col,const char *txt){
    fprintf(f,"<text x='%.2f' y='%.2f' font-family='monospace' font-size='%d' "
              "fill='%s' text-anchor='middle'>",x,y,size,col);
    svg_escape(f,txt);
    fputs("</text>\n",f);
}
/* Glyph geometry: the official chart (GLYPH_PATH, abazith_glyphs.h)
   in the 24x24 viewBox space of abazith.com. The same outline feeds the
   wheel, grid and playground SVG and the TUI text art.                 */
#include "abazith_glyphs.h"

/* Minimal SVG path parser (M L C Q Z h v and implicit relative numbers
   after h/v). Each segment goes to the callback in 24x24 coordinates.  */
typedef void (*PathSeg)(void *ctx,double x0,double y0,double x1,double y1,
                        double x2,double y2,double x3,double y3,int kind);
/* kind: 0=line, 1=cubic (x1,y1..x3,y3), 2=quadratic (x1,y1..x2,y2), 3=move, 4=close */
static void path_walk(const char *d,PathSeg fn,void *ctx){
    double x=0,y=0,sx=0,sy=0;
    const char *p=d;
    while(*p){
        while(*p==' '||*p==',') p++;
        char c=*p;
        if(!c) break;
        if(strchr("MLCQZhvmlcqz",c)){
            p++;
            if(c=='Z'||c=='z'){ fn(ctx,x,y,sx,sy,0,0,0,0,4); x=sx; y=sy; continue; }
            if(c=='h'||c=='v'){
                while(*p==' '||*p==',') p++;
                char *end; double v=strtod(p,&end);
                if(end==p) break;
                p=end;
                if(c=='h'){ fn(ctx,x,y,x+v,y,0,0,0,0,0); x+=v; }
                else      { fn(ctx,x,y,x,y+v,0,0,0,0,0); y+=v; }
                continue;
            }
            int abs=isupper((unsigned char)c);
            int up=toupper((unsigned char)c);
            for(;;){
                double n[6]; int need=up=='M'||up=='L'?2:up=='C'?6:4;
                int got=0;
                for(int k=0;k<need;k++){
                    while(*p==' '||*p==',') p++;
                    char *end; double v=strtod(p,&end);
                    if(end==p){ got=k; break; }
                    n[k]=v; p=end; got=k+1;
                }
                if(got<need) break;
                double ax=abs?n[0]:x+n[0], ay=abs?n[1]:y+n[1];
                if(up=='M'){
                    fn(ctx,x,y,ax,ay,0,0,0,0,3);  /* 3 = move, no stroke */
                    x=ax; y=ay; sx=x; sy=y;
                    up='L';  /* following commands after M are implicit L */
                } else if(up=='L'){
                    fn(ctx,x,y,ax,ay,0,0,0,0,0); x=ax; y=ay;
                } else if(up=='C'){
                    double bx=abs?n[2]:x+n[2], by=abs?n[3]:y+n[3];
                    double cx=abs?n[4]:x+n[4], cy=abs?n[5]:y+n[5];
                    fn(ctx,x,y,ax,ay,bx,by,cx,cy,1); x=cx; y=cy;
                } else { /* Q */
                    double bx=abs?n[2]:x+n[2], by=abs?n[3]:y+n[3];
                    fn(ctx,x,y,ax,ay,bx,by,0,0,2); x=bx; y=by;
                }
                while(*p==' '||*p==',') p++;
                if(!isdigit((unsigned char)*p)&&*p!='-'&&*p!='+') break;
            }
            continue;
        }
        p++;
    }
}

/* Also walks the chart's <circle cx= cy= r=> items (the dots). */
typedef void (*CircleFn)(void *ctx,double cx,double cy,double r);
static void circles_walk(const char *g,CircleFn fn,void *ctx){
    const char *p=g;
    while((p=strstr(p,"<circle "))){
        double cx=0,cy=0,r=0;
        const char *a;
        if((a=strstr(p,"cx=\""))) cx=strtod(a+4,NULL);
        if((a=strstr(p,"cy=\""))) cy=strtod(a+4,NULL);
        if((a=strstr(p,"r=\"")))  r =strtod(a+3,NULL);
        fn(ctx,cx,cy,r);
        p+=8;
    }
}
/* Emits the official outline as an SVG element, scaling 24x24 -> (cx,cy,r). */
typedef struct { FILE *f; double cx,cy,s; } SvgPathCtx;
static void svg_path_seg(void *vc,double x0,double y0,double x1,double y1,
                         double x2,double y2,double x3,double y3,int kind){
    (void)x0; (void)y0;
    SvgPathCtx *c=vc;
    double s=c->s;
    #define PX(px) (c->cx+((px)-12.0)*s)
    #define PY(py) (c->cy+((py)-12.0)*s)
    if(kind==3)      fprintf(c->f,"M%.2f %.2f",PX(x1),PY(y1));
    else if(kind==4) fprintf(c->f,"Z");
    else if(kind==0) fprintf(c->f,"L%.2f %.2f",PX(x1),PY(y1));
    else if(kind==1) fprintf(c->f,"C %.2f %.2f %.2f %.2f %.2f %.2f",
                            PX(x1),PY(y1),PX(x2),PY(y2),PX(x3),PY(y3));
    else             fprintf(c->f,"Q %.2f %.2f %.2f %.2f",PX(x1),PY(y1),PX(x2),PY(y2));
    #undef PX
    #undef PY
}
typedef struct { FILE *f; double cx,cy,s; const char *ink; double sw; } SvgCircleCtx;
static void svg_circle_seg(void *vc,double gx,double gy,double gr){
    SvgCircleCtx *c=vc;
    fprintf(c->f,"<circle cx='%.2f' cy='%.2f' r='%.2f' fill='none' stroke='%s' stroke-width='%.2f'/>\n",
            c->cx+(gx-12.0)*c->s,c->cy+(gy-12.0)*c->s,gr*c->s,c->ink,c->sw);
}
static void draw_glyph(FILE *f,int el,int reg,double cx,double cy,double r){
    double sw=r/11.0;
    if(reg==REG_E) sw*=0.55;
    if(reg==REG_A) sw*=1.25;
    const char *ink=(reg==REG_E)?COL_ACC:COL_INK;
    SvgPathCtx c={f,cx,cy,r/12.0};
    const char *g=GLYPH_PATH[el][reg];
    fprintf(f,"<path d='");
    const char *p=g;
    while((p=strstr(p,"d=\""))){
        p+=3;
        const char *q=strchr(p,'"');
        if(!q) break;
        char *d=xmalloc((size_t)(q-p)+1);
        memcpy(d,p,(size_t)(q-p)); d[q-p]=0;
        path_walk(d,svg_path_seg,&c);
        free(d);
        p=q;
    }
    fprintf(f,"' fill='none' stroke='%s' stroke-width='%.2f' "
              "stroke-linecap='round' stroke-linejoin='round'/>\n",ink,sw);
    SvgCircleCtx cc={f,cx,cy,r/12.0,ink,sw};
    circles_walk(GLYPH_PATH[el][reg],svg_circle_seg,&cc);
}
static int svg_word_file(const AzWord *w,const char *path,const char *title){
    FILE *f=fopen(path,"w"); if(!f) return -1;
    int cell=100, W=(int)w->n*cell+20, H=170;
    svg_open(f,W,H);
    svg_text(f,W/2.0,24,13,COL_DIM,title);
    char nm[8];
    for(size_t i=0;i<w->n;i++){
        double cx=10+cell*i+cell/2.0;
        if(w->v[i].el<0){ svg_dot(f,cx,72,3,COL_DIM); continue; }
        draw_glyph(f,w->v[i].el,w->v[i].reg,cx,72,30);
        glyph_name(&w->v[i],nm);
        svg_text(f,cx,132,15,COL_INK,nm);
        svg_text(f,cx,150,9,COL_DIM,REG_SHORT[w->v[i].reg]);
    }
    svg_close(f); fclose(f); return 0;
}
static int svg_grid_file(const char *path){
    FILE *f=fopen(path,"w"); if(!f) return -1;
    const int order[5]={REG_E,REG_I,REG_GERAL,REG_U,REG_A};
    int cell=76, left=64, top=52;
    int W=left+N_ELEM*cell+16, H=top+5*cell+42;
    svg_open(f,W,H);
    svg_text(f,W/2.0,22,14,COL_DIM,"ABAZITH · 24 elements x 5 registers = 120 glyphs (official chart outlines)");
    for(int c=0;c<N_ELEM;c++)
        svg_text(f,left+c*cell+cell/2.0,top-10,12,COL_ACC,ELEMENTS[c].name);
    for(int r=0;r<5;r++){
        int reg=order[r];
        svg_text(f,left/2.0,top+r*cell+cell/2.0+4,13,COL_DIM,REG_SHORT[reg]);
        for(int c=0;c<N_ELEM;c++)
            draw_glyph(f,c,reg,left+c*cell+cell/2.0,top+r*cell+cell/2.0,23);
    }
    svg_text(f,W/2.0,H-14,11,COL_DIM,"E = energetic (top) · A = physical (bottom) · · = general");
    svg_close(f); fclose(f); return 0;
}
static int svg_wheel_file(const char *path){
    FILE *f=fopen(path,"w"); if(!f) return -1;
    const int S=960; const double C=S/2.0;
    const double ring[5]={150,205,260,315,372}; /* A U General I E */
    svg_open(f,S,S);
    for(int r=0;r<5;r++) svg_circle(f,C,C,ring[r],0.8,COL_DIM,NULL);
    for(int i=0;i<N_ELEM;i++){
        double a=-PI/2+2*PI*i/N_ELEM;
        fprintf(f,"<line x1='%.2f' y1='%.2f' x2='%.2f' y2='%.2f' stroke='%s' stroke-width='0.6'/>\n",
                C+120*cos(a),C+120*sin(a),C+398*cos(a),C+398*sin(a),COL_DIM);
        svg_text(f,C+424*cos(a),C+424*sin(a)+4,14,COL_ACC,ELEMENTS[i].name);
        for(int r=0;r<5;r++)
            draw_glyph(f,i,r,C+ring[r]*cos(a),C+ring[r]*sin(a),16);
    }
    svg_text(f,C,C-4,16,COL_INK,"ABAZITH");
    svg_text(f,C,C+16,10,COL_DIM,"the wheel of 24 sounds");
    svg_close(f); fclose(f); return 0;
}

/* ------------------------------------------------------------------ */
/* 4. Self-contained HTML playground                                  */
/*     Generates a single .html with no external dependencies: wheel  */
/*     and grid follow the same official outlines as the C engine      */
/*     (via <symbol>), and the interaction (audio, word building, quiz) */
/*     runs in embedded JS.                                           */
/* ------------------------------------------------------------------ */
static void js_str(FILE *f,const char *s){
    fputc('\'',f);
    for(const unsigned char *p=(const unsigned char *)s;*p;p++){
        if(*p=='\''||*p=='\\'){ fputc('\\',f); fputc(*p,f); }
        else if(*p=='\n') fputs("\\n",f);
        else fputc(*p,f);
    }
    fputc('\'',f);
}
static void html_symbols(FILE *f){
    fputs("<svg id='defs' width='0' height='0' style='position:absolute'>\n",f);
    for(int el=0;el<N_ELEM;el++) for(int reg=0;reg<5;reg++){
        fprintf(f,"<symbol id='g%d_%d' viewBox='0 0 100 100'>",el,reg);
        draw_glyph(f,el,reg,50,50,32);
        fputs("</symbol>\n",f);
    }
    fputs("</svg>\n",f);
}
#define WHEEL_SIZE 640
static const double WHEEL_RING[5]={96,138,180,222,264};
static void html_wheel(FILE *f){
    const int S=WHEEL_SIZE; const double C=S/2.0;
    fprintf(f,"<svg id='wheel' viewBox='0 0 %d %d'>\n",S,S);
    for(int r=0;r<5;r++)
        fprintf(f,"<circle class='ring' cx='%.1f' cy='%.1f' r='%.1f'/>\n",C,C,WHEEL_RING[r]);
    for(int el=0;el<N_ELEM;el++){
        double a=-PI/2+2*PI*el/N_ELEM;
        fprintf(f,"<line class='spoke' x1='%.1f' y1='%.1f' x2='%.1f' y2='%.1f'/>\n",
                C+70*cos(a),C+70*sin(a),C+292*cos(a),C+292*sin(a));
        fprintf(f,"<text class='ename' x='%.1f' y='%.1f'>%s</text>\n",
                C+312*cos(a),C+312*sin(a)+4,ELEMENTS[el].name);
        for(int reg=0;reg<5;reg++){
            double x=C+WHEEL_RING[reg]*cos(a), y=C+WHEEL_RING[reg]*sin(a);
            fprintf(f,"<use href='#g%d_%d' x='%.1f' y='%.1f' width='17' height='17' class='wgl'/>\n",
                    el,reg,x-8.5,y-8.5);
            fprintf(f,"<circle cx='%.1f' cy='%.1f' r='8' fill='transparent' class='hit' data-el='%d' data-reg='%d'/>\n",
                    x,y,el,reg);
        }
    }
    fprintf(f,"<text class='ctr' x='%.1f' y='%.1f'>ABAZITH</text>\n",C,C-6);
    fprintf(f,"<text class='ctrs' x='%.1f' y='%.1f'>24 sounds · 5 registers</text>\n",C,C+12);
    fprintf(f,"<circle id='wsel' r='7' cx='-99' cy='-99'/>\n");
    fputs("</svg>\n",f);
}
static void html_grid(FILE *f){
    static const int order[5]={4,3,2,1,0};
    fputs("<div id='grid'>\n",f);
    for(int r=0;r<5;r++){
        int reg=order[r];
        fprintf(f,"<div class='grow'><span class='rlab'>%s</span>",REG_SHORT[reg]);
        for(int el=0;el<N_ELEM;el++)
            fprintf(f,"<svg class='cell' viewBox='0 0 100 100' data-el='%d' data-reg='%d'><use href='#g%d_%d'/></svg>",
                    el,reg,el,reg);
        fputs("</div>\n",f);
    }
    fputs("</div>\n",f);
}
static void html_presets(FILE *f){
    static const char *names[]={"ABAZITH","LIGHT","SOUND","RADIATION","REALITY"};
    fputs("const PRESETS=[",f);
    for(size_t k=0;k<sizeof names/sizeof names[0];k++){
        AzWord w={0}; int lang=g_lang; g_lang=1; az_from_text(names[k],&w); g_lang=lang;
        fprintf(f,"%s{name:",k?",":"");
        js_str(f,names[k]);
        fputs(",w:[",f);
        bool first=true;
        for(size_t i=0;i<w.n;i++) if(w.v[i].el>=0){
            fprintf(f,"%s[%d,%d]",first?"":",",w.v[i].el,w.v[i].reg);
            first=false;
        }
        fputs("]}",f);
        aw_free(&w);
    }
    fputs("];\n",f);
}
static void js_elements(FILE *f){
    fputs("const EL=[",f);
    for(int e=0;e<N_ELEM;e++){
        const Element *x=&ELEMENTS[e];
        fprintf(f,"%s[",e?",":"");
        js_str(f,x->name); fputc(',',f);
        js_str(f,x->ipa);  fprintf(f,",%d,%d,%d,%d,%.2f,",
                                  x->manner,x->family,x->voiced,x->sides,x->hp);
        js_str(f,x->essence);
        fputc(']',f);
    }
    fputs("];\n",f);
    fputs("const REGN=[",f);
    for(int r=0;r<5;r++){ fprintf(f,"%s",r?",":""); js_str(f,REG_NAME[r]); }
    fputs("];const REGS=['A','U','·','I','E'];const REGV=['A','U',null,'I','E'];\n",f);
    fputs("const MANNER=['vowel','plosive','fricative','affricate','nasal','approximant'];\n",f);
    fprintf(f,"const RING=[");
    for(int r=0;r<5;r++) fprintf(f,"%s%.0f",r?",":"",WHEEL_RING[r]);
    fprintf(f,"],WC=%.0f;\n",WHEEL_SIZE/2.0);
}

/* Playground CSS (one rule per line, no dependencies) */
static const char *HTML_CSS[]={
":root{--bg:#0d0f14;--ink:#e9e4d6;--acc:#d9a441;--dim:#565d6e;--card:#141821;--line:#232a38}\n",
"*{box-sizing:border-box}\n",
"body{margin:0;background:var(--bg);color:var(--ink);font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace}\n",
"header{padding:18px 22px;border-bottom:1px solid var(--line)}\n",
"h1{margin:0;font-size:20px;letter-spacing:.18em;color:var(--acc)}\n",
"h1 small{color:var(--dim);letter-spacing:0;font-size:11px}\n",
"header p{margin:6px 0 0;color:var(--dim);font-size:12px}\n",
"main{display:grid;grid-template-columns:1.15fr .85fr;gap:14px;padding:14px;max-width:1180px;margin:0 auto}\n",
".card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:12px 14px;min-width:0}\n",
".card h2{font-size:13px;letter-spacing:.08em;color:var(--acc);margin:0 0 10px;font-weight:600}\n",
".wheelcard{grid-row:span 2}\n",
".gridcard{grid-column:1/-1}\n",
"#wheel{width:100%;height:auto;display:block}\n",
".ring{fill:none;stroke:#2a3242;stroke-width:1.2}\n",
".spoke{stroke:var(--line);stroke-width:.8}\n",
".ename{fill:var(--acc);font-size:12px;text-anchor:middle}\n",
".ctr{fill:var(--ink);font-size:16px;text-anchor:middle;letter-spacing:.2em}\n",
".ctrs{fill:var(--dim);font-size:9px;text-anchor:middle}\n",
".wgl{pointer-events:none}\n",
".hit{cursor:pointer}\n",
".hit:hover{fill:rgba(217,164,65,.25)}\n",
".big svg{width:150px;height:150px;display:block;margin:0 auto}\n",
"#iforms{display:flex;gap:8px;margin:10px 0;flex-wrap:wrap}\n",
"#iforms svg{width:34px;height:34px}\n",
"#iforms span{display:block;width:34px;text-align:center;font-size:9px;color:var(--dim)}\n",
".acc{color:var(--acc)}\n",
".dim{color:var(--dim);font-size:12px}\n",
"button{background:#1d2431;color:var(--ink);border:1px solid #33405a;border-radius:6px;padding:6px 12px;cursor:pointer;font:inherit;font-size:12px;margin:2px}\n",
"button:hover{border-color:var(--acc);color:var(--acc)}\n",
".row{margin-top:8px;display:flex;gap:6px;flex-wrap:wrap}\n",
"#strip{min-height:86px;display:flex;gap:6px;flex-wrap:wrap;align-items:center;background:#0f131b;border:1px dashed #2a3242;border-radius:8px;padding:8px}\n",
"#strip .g{text-align:center}\n",
"#strip svg{width:44px;height:44px}\n",
"#strip span{display:block;font-size:9px;color:var(--dim)}\n",
".qwrap{display:grid;grid-template-columns:120px 1fr;gap:12px;align-items:start}\n",
"#qbig{width:110px;height:110px}\n",
"#qopts{display:grid;grid-template-columns:1fr 1fr;gap:6px}\n",
"#qopts button{text-align:left}\n",
"#qopts button.right{border-color:#3fae6a;color:#7fe0a0}\n",
"#qopts button.wrong{border-color:#c05050;color:#ff9b9b}\n",
"#qfb{min-height:18px;font-size:12px;color:var(--acc)}\n",
"#grid{display:flex;flex-direction:column;gap:4px;overflow-x:auto}\n",
".grow{display:flex;gap:3px;align-items:center}\n",
".rlab{width:18px;color:var(--dim);font-size:10px;flex:none}\n",
".cell{width:34px;height:34px;flex:none;cursor:pointer;border-radius:4px}\n",
".cell:hover{background:#222a38}\n",
"footer{color:var(--dim);font-size:11px;text-align:center;padding:10px 0 24px}\n",
"body{background:radial-gradient(900px 520px at 82% -5%,rgba(217,164,65,.09),transparent 60%),radial-gradient(720px 420px at 8% 28%,rgba(90,165,176,.06),transparent 65%),var(--bg);background-attachment:fixed}\n",
".card{transition:border-color .25s ease,box-shadow .25s ease}\n",
".card:hover{border-color:#33405a;box-shadow:0 10px 40px rgba(0,0,0,.35)}\n",
"#viz{width:100%;height:64px;display:block;background:#0b0d12;border:1px solid var(--line);border-radius:8px;margin:10px 0}\n",
"#iforms div{cursor:pointer;border-radius:6px;padding:2px}\n",
"#iforms div:hover{background:#1d2431}\n",
"#iforms div:hover span{color:var(--acc)}\n",
"#wsel{fill:none;stroke:var(--acc);stroke-width:1.3;pointer-events:none;filter:drop-shadow(0 0 5px rgba(217,164,65,.8))}\n",
".pulse{animation:gpulse .45s ease}\n",
"@keyframes gpulse{0%{transform:scale(.9);opacity:.5}100%{transform:scale(1);opacity:1}}\n",
"kbd{background:#1d2431;border:1px solid #33405a;border-radius:4px;padding:0 5px;font-size:11px}\n",
".hint{text-align:center;color:var(--dim);font-size:11px;margin:8px 0 0}\n",
"@media(max-width:820px){main{grid-template-columns:1fr}.wheelcard{grid-row:auto}#qopts{grid-template-columns:1fr}}\n",
NULL};

/* Playground JS: compact port of the DSP synth + interaction.
   No template strings that break C: backticks are literals.        */
static const char *HTML_JS[]={
"const $ = id => document.getElementById(id);\n",
"const nm = (el,reg) => { if(el===0){ if(reg===2) return 'AE'; return REGV[reg]+REGV[reg]; } let s=EL[el][0]; if(reg!==2) s+=REGV[reg]; return s; };\n",
"/* ---- audio: formant synth + compressor + reverb ---- */\n",
"let AC=null, MASTER=null, ANALYSER=null, VERB=null, VERBGAIN=null;\n",
"let FS=44100; /* becomes the native context rate on first click */\n",
"const makeImpulse = (dur, decay) => { const n=(FS*dur)|0, b=AC.createBuffer(2,n,FS);\n",
"  for(let ch=0;ch<2;ch++){ const d=b.getChannelData(ch);\n",
"    for(let i=0;i<n;i++) d[i]=(Math.random()*2-1)*Math.pow(1-i/n,decay); }\n",
"  return b; };\n",
"const ac = () => {\n",
"  if(AC){ if(AC.state==='suspended') AC.resume(); return AC; }\n",
"  AC=new (window.AudioContext||window.webkitAudioContext)();\n",
"  FS=AC.sampleRate;\n",
"  MASTER=AC.createGain(); MASTER.gain.value=0.9;\n",
"  const comp=AC.createDynamicsCompressor();\n",
"  comp.threshold.value=-18; comp.knee.value=18; comp.ratio.value=4;\n",
"  ANALYSER=AC.createAnalyser(); ANALYSER.fftSize=2048;\n",
"  VERB=AC.createConvolver(); VERB.buffer=makeImpulse(2.6,2.6);\n",
"  VERBGAIN=AC.createGain(); VERBGAIN.gain.value=0.24;\n",
"  MASTER.connect(comp); comp.connect(AC.destination);\n",
"  MASTER.connect(ANALYSER);\n",
"  MASTER.connect(VERB); VERB.connect(VERBGAIN); VERBGAIN.connect(comp);\n",
"  return AC; };\n",
"let rngState=0x1234ABCD;\n",
"const noise = () => { rngState^=rngState<<13; rngState^=rngState>>>17; rngState^=rngState<<5; return (rngState|0)/2147483648; };\n",
"const bq = (f0,Q) => { const w0=2*Math.PI*f0/FS,cw=Math.cos(w0),al=Math.sin(w0)/(2*Q),a0=1+al; return {b0:al/a0,b1:0,b2:-al/a0,a1:-2*cw/a0,a2:(1-al)/a0,z1:0,z2:0}; };\n",
"const run = (b,x) => { const y=b.b0*x+b.z1; b.z1=b.b1*x-b.a1*y+b.z2; b.z2=b.b2*x-b.a2*y; return y; };\n",
"const tone = (n,f0,F1,F2,amp) => { const o=new Array(n),b1=bq(F1,7),b2=bq(F2,9); let ph=0; for(let i=0;i<n;i++){ ph+=f0/FS; if(ph>=1) ph-=1; const s=2*ph-1; o[i]=amp*(run(b1,s)+0.65*run(b2,s)); } return o; };\n",
"const env = a => { const at=Math.min((0.006*FS)|0,a.length>>1),rl=Math.min((0.012*FS)|0,a.length>>1); for(let i=0;i<at;i++) a[i]*=i/at; for(let i=0;i<rl;i++) a[a.length-1-i]*=i/rl; };\n",
"const REG_FORM=[[800,1200],[320,800],[500,1500],[300,2300],[500,1900]];\n",
"const VOW_FORM=[[660,1720],[300,2300],[450,800]];\n",
"const cons = el => { const e=EL[el],o=[];\n",
"  if(e[2]===1){ const nc=(0.012*FS)|0,nb=(0.010*FS)|0,na=e[4]?0:(0.018*FS)|0;\n",
"    for(let i=0;i<nc;i++) o.push(noise()*0.03+(e[4]?0.10*Math.sin(2*Math.PI*110*i/FS):0));\n",
"    let y=0,xp=0;\n",
"    for(let i=0;i<nb;i++){ const x=noise(); y=0.7*(y+x-xp); xp=x; o.push(0.8*y+(e[4]?0.18*Math.sin(2*Math.PI*110*i/FS):0)); }\n",
"    for(let i=0;i<na;i++) o.push(noise()*0.18*(1-i/na));\n",
"  } else if(e[2]===2){ const n=(0.09*FS)|0; let y=0,xp=0;\n",
"    for(let i=0;i<n;i++){ const x=noise(); y=e[6]*(y+x-xp); xp=x; let s=0.55*y; if(e[4]) s+=0.22*Math.sin(2*Math.PI*110*i/FS); o.push(s); }\n",
"  } else if(e[2]===3){ const nb=(0.008*FS)|0,nf=(0.06*FS)|0; let y=0,xp=0;\n",
"    for(let i=0;i<nb;i++){ const x=noise(); y=0.7*(y+x-xp); xp=x; o.push(0.8*y); }\n",
"    for(let i=0;i<nf;i++){ const x=noise(); y=0.82*(y+x-xp); xp=x; o.push(0.5*y+(e[4]?0.2*Math.sin(2*Math.PI*110*i/FS):0)); }\n",
"  } else if(e[2]===4){ const n=(0.06*FS)|0,b=bq(260,5); let ph=0;\n",
"    for(let i=0;i<n;i++){ ph+=110/FS; if(ph>=1) ph-=1; o.push(0.9*run(b,2*ph-1)+0.15*Math.sin(2*Math.PI*110*i/FS)); }\n",
"  } else if(e[2]===5){ const n=(0.06*FS)|0; let F1=350,F2=1200;\n",
"    if(el===7){F1=360;F2=1100;} else if(el===8){F1=330;F2=1350;} else if(el===12){F1=300;F2=2200;} else if(el===14){F1=300;F2=750;}\n",
"    const t=tone(n,110,F1,F2,0.9);\n",
"    for(let i=0;i<n;i++){ let v=t[i]; if(el===8) v*=0.65+0.35*Math.sin(2*Math.PI*27*i/FS); o.push(v); }\n",
"  }\n",
"  return o; };\n",
"const synthGlyph = (el,reg) => { const e=EL[el]; let o=[];\n",
"  if(e[2]===0){ const vi=el===0?0:el===4?1:2,n=(0.24*FS)|0; o=Array.from(tone(n,105+6*reg,VOW_FORM[vi][0],VOW_FORM[vi][1],0.9)); env(o);\n",
"  } else { const p=cons(el); env(p); o=o.concat(p);\n",
"    if(reg!==2){ const n=(0.20*FS)|0,v=tone(n,110,REG_FORM[reg][0],REG_FORM[reg][1],0.9); env(v); for(const x of v) o.push(x); } }\n",
"  for(let i=0;i<((0.02*FS)|0);i++) o.push(0);\n",
"  return o; };\n",
"const playSeq = seq => { if(!seq.length) return; const ctx=ac();\n",
"  const chunks=seq.map(g=>synthGlyph(g[0],g[1]));\n",
"  const fade=Math.min(384,(FS*0.006)|0);\n",
"  let n=0; chunks.forEach((c,i)=>{ n+=c.length-(i?fade:0); });\n",
"  const out=new Float32Array(n); let o=0, peak=1e-9;\n",
"  chunks.forEach((c,i)=>{\n",
"    if(i) o-=fade;\n",
"    for(let k=0;k<c.length;k++){\n",
"      let g=1;\n",
"      if(i&&k<fade) g=k/fade;\n",
"      if(i<chunks.length-1&&k>=c.length-fade) g*=(c.length-k)/fade;\n",
"      out[o+k]+=c[k]*g;\n",
"      if(Math.abs(out[o+k])>peak) peak=Math.abs(out[o+k]);\n",
"    }\n",
"    o+=c.length;\n",
"  });\n",
"  if(peak>1e-6){ const g=0.85/peak; for(let i=0;i<n;i++) out[i]*=g; }\n",
"  const buf=ctx.createBuffer(1,n,FS), d=buf.getChannelData(0); d.set(out);\n",
"  const src=ctx.createBufferSource(); src.buffer=buf; src.connect(MASTER); src.start();\n",
"  vizStart(n/FS); };\n",
"/* ---- selection and information ---- */\n",
"let sel=[8,4];\n",
"const setSel = (el,reg,play) => { sel=[el,reg];\n",
"  $('iname').textContent=EL[el][0]+' · '+nm(el,reg);\n",
"  $('ireg').textContent='register '+REGS[reg]+' · '+REGN[reg];\n",
"  $('iipa').textContent='/'+EL[el][1]+'/ · '+MANNER[EL[el][2]]+' · '+(EL[el][4]?'voiced':'voiceless');\n",
"  $('iess').textContent=EL[el][7];\n",
"  $('iuse').setAttribute('href','#g'+el+'_'+reg);\n",
"  const forms=$('iforms'); forms.innerHTML='';\n",
"  for(let r=0;r<5;r++){ const d=document.createElement('div');\n",
"    d.innerHTML=`<svg viewBox='0 0 100 100'><use href='#g${el}_${r}'/></svg><span>${nm(el,r)}</span>`;\n",
"    d.onclick=()=>setSel(el,r,true);\n",
"    forms.appendChild(d); }\n",
"  const a=-Math.PI/2+2*Math.PI*el/24, mark=$('wsel');\n",
"  if(mark){ mark.setAttribute('cx',(WC+RING[reg]*Math.cos(a)).toFixed(1));\n",
"            mark.setAttribute('cy',(WC+RING[reg]*Math.sin(a)).toFixed(1)); }\n",
"  if(play){ playSeq([[el,reg]]);\n",
"    const big=$('ibig');\n",
"    if(big&&big.classList){ big.classList.remove('pulse'); void (big.offsetWidth||0); big.classList.add('pulse'); } } };\n",
"document.addEventListener('click',ev=>{ const t=ev.target.closest&&ev.target.closest('.hit'); if(!t) return; setSel(+t.dataset.el,+t.dataset.reg,true); });\n",
"$('iplay').onclick=()=>playSeq([sel]);\n",
"/* ---- build a word ---- */\n",
"let word=[];\n",
"const renderStrip = () => { const s=$('strip'); s.innerHTML='';\n",
"  word.forEach(g=>{ const d=document.createElement('div'); d.className='g';\n",
"    d.innerHTML=`<svg viewBox='0 0 100 100'><use href='#g${g[0]}_${g[1]}'/></svg><span>${nm(g[0],g[1])}</span>`;\n",
"    s.appendChild(d); }); };\n",
"document.addEventListener('click',ev=>{ const t=ev.target.closest&&ev.target.closest('.cell'); if(!t) return; const g=[+t.dataset.el,+t.dataset.reg]; setSel(g[0],g[1],true); word.push(g); renderStrip(); });\n",
"$('wadd').onclick=()=>{ word.push(sel); renderStrip(); };\n",
"$('wplay').onclick=()=>playSeq(word);\n",
"$('wclear').onclick=()=>{ word=[]; renderStrip(); };\n",
"$('wback').onclick=()=>{ word.pop(); renderStrip(); };\n",
"const renderPresets = () => { const p=$('presets'); PRESETS.forEach(pr=>{ const b=document.createElement('button'); b.textContent=pr.name; b.onclick=()=>{ word=pr.w.slice(); renderStrip(); }; p.appendChild(b); }); };\n",
"/* ---- live visualizer + keyboard ---- */\n",
"let vizRAF=0, vizUntil=0;\n",
"const vizStart = dur => { vizUntil=performance.now()+dur*1000+400;\n",
"  if(!vizRAF&&typeof requestAnimationFrame==='function') vizRAF=requestAnimationFrame(drawViz); };\n",
"const drawViz = () => { vizRAF=0; const cv=$('viz');\n",
"  if(!cv||!cv.getContext) return;\n",
"  const ctx=cv.getContext('2d'), w=cv.width, h=cv.height;\n",
"  ctx.clearRect(0,0,w,h); ctx.fillStyle='#0b0d12'; ctx.fillRect(0,0,w,h);\n",
"  if(ANALYSER){ const a=new Float32Array(ANALYSER.fftSize); ANALYSER.getFloatTimeDomainData(a);\n",
"    ctx.beginPath();\n",
"    for(let i=0;i<a.length;i++){ const x=i/(a.length-1)*w, y=h/2-a[i]*h*0.45;\n",
"      if(i) ctx.lineTo(x,y); else ctx.moveTo(x,y); }\n",
"    ctx.strokeStyle='#d9a441'; ctx.lineWidth=1.4; ctx.shadowColor='#d9a441'; ctx.shadowBlur=8; ctx.stroke(); }\n",
"  if(performance.now()<vizUntil&&typeof requestAnimationFrame==='function') vizRAF=requestAnimationFrame(drawViz); };\n",
"document.addEventListener('keydown',ev=>{\n",
"  if(ev.target&&/INPUT|TEXTAREA/.test(ev.target.tagName)) return;\n",
"  const k=ev.key;\n",
"  if(k==='ArrowLeft'){ setSel((sel[0]+23)%24,sel[1],true); ev.preventDefault(); }\n",
"  else if(k==='ArrowRight'){ setSel((sel[0]+1)%24,sel[1],true); ev.preventDefault(); }\n",
"  else if(k==='ArrowUp'){ setSel(sel[0],Math.min(4,sel[1]+1),true); ev.preventDefault(); }\n",
"  else if(k==='ArrowDown'){ setSel(sel[0],Math.max(0,sel[1]-1),true); ev.preventDefault(); }\n",
"  else if(k===' '){ playSeq([sel]); ev.preventDefault(); }\n",
"});\n",
"$('irandom').onclick=()=>setSel((Math.random()*24)|0,(Math.random()*5)|0,true);\n",
"/* ---- quiz ---- */\n",
"let qseed=(Date.now()>>>0)||1,qscore=0,qstreak=0,qbest=0,Q=null,qAnswered=false;\n",
"const qr = () => { qseed^=qseed<<13; qseed^=qseed>>>17; qseed^=qseed<<5; return qseed>>>0; };\n",
"const renderQuiz = () => { $('quse').setAttribute('href','#g'+Q.el+'_'+Q.reg);\n",
"  $('qprompt').textContent='Which element is this glyph?';\n",
"  const o=$('qopts'); o.innerHTML='';\n",
"  Q.opts.forEach((el,i)=>{ const b=document.createElement('button'); b.textContent=(i+1)+') '+EL[el][0];\n",
"    b.onclick=()=>answerQuiz(i,b); o.appendChild(b); });\n",
"  $('qfb').textContent=''; $('qscore').textContent=qscore; $('qstreak').textContent=qstreak; $('qbest').textContent=qbest; };\n",
"const newQuiz = () => { const el=qr()%24,reg=qr()%5,opts=[el];\n",
"  while(opts.length<4){ const x=qr()%24; if(!opts.includes(x)) opts.push(x); }\n",
"  for(let i=3;i>0;i--){ const j=qr()%(i+1),t=opts[i]; opts[i]=opts[j]; opts[j]=t; }\n",
"  Q={el,reg,opts}; qAnswered=false; renderQuiz(); };\n",
"const answerQuiz = (i,btn) => { if(qAnswered) return; qAnswered=true;\n",
"  const right=Q.opts[i]===Q.el;\n",
"  btn.classList.add(right?'right':'wrong');\n",
"  if(!right) [...$('qopts').children].forEach((b,k)=>{ if(Q.opts[k]===Q.el) b.classList.add('right'); });\n",
"  if(right){ qscore++; qstreak++; if(qstreak>qbest) qbest=qstreak; $('qfb').textContent='✓ '+EL[Q.el][7]; }\n",
"  else { qstreak=0; $('qfb').textContent='✗ it was '+EL[Q.el][0]+' — '+EL[Q.el][7]; }\n",
"  playSeq([[Q.el,Q.reg]]);\n",
"  $('qscore').textContent=qscore; $('qstreak').textContent=qstreak; $('qbest').textContent=qbest; };\n",
"$('qnext').onclick=newQuiz;\n",
"setSel(8,4,false); renderStrip(); renderPresets(); newQuiz();\n",
NULL};

static int html_file(const char *path){
    FILE *f=fopen(path,"w"); if(!f) return -1;
    fputs("<!doctype html>\n"
          "<!-- ABAZITH · playground · NON-OFFICIAL local implementation of the Abazith system\n"
          "     Author: F E R M I ∞ H A R T · contact@fermihart.com · github.com/fermihart\n"
          "     License: BSD-3-Clause (text in LICENSE / abazith.c)\n"
          "     Abazith system: Samuel Alderson and Matt Garrett · abazith.com -->\n"
          "<html lang='en'><head><meta charset='utf-8'>\n"
          "<meta name='viewport' content='width=device-width,initial-scale=1'>\n"
          "<title>ABAZITH · playground</title>\n<style>\n",f);
    for(size_t i=0;HTML_CSS[i];i++) fputs(HTML_CSS[i],f);
    fputs("</style></head><body>\n"
          "<header><h1>ABAZITH <small>playground v" AZ_VERSION "</small></h1>\n"
          "<p>click the wheel or the grid to hear and see a glyph · build words · play the quiz</p></header>\n"
          "<main>\n",f);
    fputs("<section class='card wheelcard'><h2>The wheel · 24 sounds × 5 registers</h2>\n",f);
    html_wheel(f);
    fputs("<p class='hint'>click a point · <kbd>←</kbd><kbd>→</kbd> sound · <kbd>↑</kbd><kbd>↓</kbd> register · <kbd>space</kbd> plays</p>\n</section>\n",f);
    fputs("<section class='card infocard'><h2 id='iname'>…</h2>\n"
          "<div class='big'><svg id='ibig' viewBox='0 0 100 100'><use id='iuse' href='#g8_4'/></svg></div>\n"
          "<p id='ireg' class='acc'></p><p id='iipa' class='dim'></p><p id='iess'></p>\n"
          "<canvas id='viz' width='520' height='64'></canvas>\n"
          "<div id='iforms' class='forms'></div><div class='row'><button id='iplay'>▶ listen</button>"
          "<button id='irandom'>✦ surprise me</button></div></section>\n",f);
    fputs("<section class='card wordcard'><h2>Build a word</h2>\n"
          "<div id='strip'></div><div class='row'><button id='wplay'>▶ listen</button>"
          "<button id='wclear'>clear</button><button id='wback'>⌫ remove</button>"
          "<button id='wadd'>+ selected glyph</button></div>"
          "<div id='presets' class='row'></div></section>\n",f);
    fputs("<section class='card quizcard'><h2>Quiz</h2>\n"
          "<div class='qwrap'><svg id='qbig' viewBox='0 0 100 100'><use id='quse' href='#g8_4'/></svg>\n"
          "<div><p id='qprompt'></p><div id='qopts'></div><p id='qfb'></p>\n"
          "<p class='dim'>correct: <b id='qscore'>0</b> · streak: <b id='qstreak'>0</b> · record: <b id='qbest'>0</b></p>\n"
          "<button id='qnext'>next →</button></div></div></section>\n",f);
    fputs("<section class='card gridcard'><h2>The 120 glyphs · from energetic (E) to physical (A)</h2>\n",f);
    html_grid(f);
    fputs("</section>\n</main>\n"
          "<footer>non-official local implementation · system by Samuel Alderson and Matt Garrett (abazith.com)<br>"
          "F E R M I ∞ H A R T · contact@fermihart.com · github.com/fermihart · BSD-3-Clause</footer>\n",f);
    html_symbols(f);
    fputs("<script>\n",f);
    js_elements(f);
    html_presets(f);
    for(size_t i=0;HTML_JS[i];i++) fputs(HTML_JS[i],f);
    fputs("</script>\n</body></html>\n",f);
    fclose(f);
    return 0;
}

/* ------------------------------------------------------------------ */
/* 5. DSP synthesizer -> WAV (44.1 kHz, mono, 16 bit)                  */
/*    Vowels/registers: glottal source train + 2 parallel band-pass    */
/*    biquad filters (RBJ) = formant synthesis.                        */
/*    Fricatives: xorshift noise through a 1-pole high-pass.           */
/*    Plosives: closure + burst + aspiration.                          */
/* ------------------------------------------------------------------ */
typedef struct { double *v; size_t n,cap; } FVec;
static void fv_push(FVec *a,double x){
    if(a->n==a->cap){ a->cap=a->cap?a->cap*2:4096; a->v=xrealloc(a->v,a->cap*sizeof(double)); }
    a->v[a->n++]=x;
}
static void fv_add(FVec *a,const double *s,size_t n){
    if(a->n+n>a->cap){ while(a->n+n>a->cap) a->cap=a->cap?a->cap*2:4096;
        a->v=xrealloc(a->v,a->cap*sizeof(double)); }
    memcpy(a->v+a->n,s,n*sizeof(double)); a->n+=n;
}
static uint32_t rng_state=0x1234ABCDu;
static double noise(void){
    rng_state^=rng_state<<13; rng_state^=rng_state>>17; rng_state^=rng_state<<5;
    return (double)(int32_t)rng_state/2147483648.0;
}
typedef struct { double b0,b1,b2,a1,a2,z1,z2; } Biquad;
static void bp_init(Biquad *b,double f0,double Q){
    double w0=2*PI*f0/FS, cw=cos(w0), al=sin(w0)/(2*Q), a0=1+al;
    b->b0=al/a0; b->b1=0; b->b2=-al/a0; b->a1=-2*cw/a0; b->a2=(1-al)/a0;
    b->z1=b->z2=0;
}
static double bp_run(Biquad *b,double x){
    double y=b->b0*x+b->z1;
    b->z1=b->b1*x-b->a1*y+b->z2;
    b->z2=b->b2*x-b->a2*y;
    return y;
}
static void synth_tone(double *buf,int n,double f0,double F1,double F2,double amp){
    Biquad b1,b2; bp_init(&b1,F1,7); bp_init(&b2,F2,9);
    double ph=0;
    for(int i=0;i<n;i++){
        ph+=f0/FS; if(ph>=1) ph-=1;
        double src=2*ph-1;
        buf[i]=amp*(bp_run(&b1,src)+0.65*bp_run(&b2,src));
    }
}
static void envelope(double *buf,int n){
    int at=(int)(0.006*FS), rl=(int)(0.012*FS);
    if(at>n/2) at=n/2;
    if(rl>n/2) rl=n/2;
    for(int i=0;i<at;i++) buf[i]*=(double)i/at;
    for(int i=0;i<rl;i++) buf[n-1-i]*=(double)i/rl;
}
static const double REG_FORM[5][2]={
    {800,1200},{320,800},{500,1500},{300,2300},{500,1900}};
static const double VOW_FORM[3][2]={{660,1720},{300,2300},{450,800}}; /* AE I O */

static void synth_cons(FVec *out,int el){
    const Element *e=&ELEMENTS[el];
    switch(e->manner){
    case M_PLOSIVA:{
        int nc=(int)(0.012*FS), nb=(int)(0.010*FS), na=e->voiced?0:(int)(0.018*FS);
        for(int i=0;i<nc;i++)
            fv_push(out,noise()*0.03+(e->voiced?0.10*sin(2*PI*110*i/FS):0));
        double y=0,xp=0;
        for(int i=0;i<nb;i++){
            double x=noise(); y=0.7*(y+x-xp); xp=x;
            fv_push(out,0.8*y+(e->voiced?0.18*sin(2*PI*110*i/FS):0));
        }
        for(int i=0;i<na;i++) fv_push(out,noise()*0.18*(1-(double)i/na));
        break;}
    case M_FRICATIVA:{
        int n=(int)(0.09*FS); double y=0,xp=0;
        for(int i=0;i<n;i++){
            double x=noise(); y=e->hp*(y+x-xp); xp=x;
            double s=0.55*y;
            if(e->voiced) s+=0.22*sin(2*PI*110*i/FS);
            fv_push(out,s);
        }
        break;}
    case M_AFRIC:{
        int nb=(int)(0.008*FS), nf=(int)(0.06*FS); double y=0,xp=0;
        for(int i=0;i<nb;i++){ double x=noise(); y=0.7*(y+x-xp); xp=x; fv_push(out,0.8*y); }
        for(int i=0;i<nf;i++){
            double x=noise(); y=0.82*(y+x-xp); xp=x;
            fv_push(out,0.5*y+(e->voiced?0.2*sin(2*PI*110*i/FS):0));
        }
        break;}
    case M_NASAL:{
        int n=(int)(0.06*FS); Biquad b; bp_init(&b,260,5); double ph=0;
        for(int i=0;i<n;i++){
            ph+=110.0/FS; if(ph>=1) ph-=1;
            fv_push(out,0.9*bp_run(&b,2*ph-1)+0.15*sin(2*PI*110*i/FS));
        }
        break;}
    case M_APROX:{
        int n=(int)(0.06*FS);
        double F1=350,F2=1200;
        if(el==EL_L){F1=360;F2=1100;} else if(el==EL_R){F1=330;F2=1350;}
        else if(el==EL_Y){F1=300;F2=2200;} else if(el==EL_W){F1=300;F2=750;}
        double *buf=xmalloc((size_t)n*sizeof(double));
        synth_tone(buf,n,110,F1,F2,0.9);
        if(el==EL_R) /* light trill */
            for(int i=0;i<n;i++) buf[i]*=0.65+0.35*sin(2*PI*27*i/FS);
        fv_add(out,buf,(size_t)n); free(buf);
        break;}
    default: break;
    }
}
static void synth_glyph(FVec *out,int el,int reg){
    const Element *e=&ELEMENTS[el];
    if(e->manner==M_VOGAL){
        int vi=(el==EL_AE)?0:(el==EL_I)?1:2;
        int n=(int)(0.24*FS);
        double *buf=xmalloc((size_t)n*sizeof(double));
        synth_tone(buf,n,105+6*reg,VOW_FORM[vi][0],VOW_FORM[vi][1],0.9);
        envelope(buf,n); fv_add(out,buf,(size_t)n); free(buf);
    } else {
        FVec part={0};
        synth_cons(&part,el);
        if(part.n){ envelope(part.v,(int)part.n); fv_add(out,part.v,part.n); }
        free(part.v);
        if(reg!=REG_GERAL){
            int n=(int)(0.20*FS);
            double *buf=xmalloc((size_t)n*sizeof(double));
            synth_tone(buf,n,110,REG_FORM[reg][0],REG_FORM[reg][1],0.9);
            envelope(buf,n); fv_add(out,buf,(size_t)n); free(buf);
        }
    }
    for(int i=0;i<(int)(0.02*FS);i++) fv_push(out,0);
}
static void wr_u16(FILE *f,uint16_t x){ fputc(x&0xFF,f); fputc((x>>8)&0xFF,f); }
static void wr_u32(FILE *f,uint32_t x){ wr_u16(f,(uint16_t)x); wr_u16(f,(uint16_t)(x>>16)); }
static int wav_write(const char *path,const FVec *a){
    FILE *f=fopen(path,"wb"); if(!f) return -1;
    bool ok=true;
    double peak=1e-9;
    for(size_t i=0;i<a->n;i++){ double v=fabs(a->v[i]); if(v>peak) peak=v; }
    double g=0.85*32767.0/peak;
    uint32_t data=(uint32_t)(a->n*2);
    fputs("RIFF",f); wr_u32(f,36+data); fputs("WAVE",f);
    fputs("fmt ",f); wr_u32(f,16);
    wr_u16(f,1);            /* PCM            */
    wr_u16(f,1);            /* mono           */
    wr_u32(f,FS);           /* sample rate    */
    wr_u32(f,FS*2);         /* bytes/second   */
    wr_u16(f,2);            /* block align    */
    wr_u16(f,16);           /* bits/sample    */
    fputs("data",f); wr_u32(f,data);
    for(size_t i=0;i<a->n;i++){
        double s=a->v[i]*g;
        if(s>32767) s=32767;
        if(s<-32768) s=-32768;
        int16_t q=(int16_t)lrint(s);
        wr_u16(f,(uint16_t)q);
    }
    if(ferror(f)) ok=false;
    if(fclose(f)!=0) ok=false;
    return ok?0:-1;
}

/* ------------------------------------------------------------------ */
/* 6. Persistent lexicon: open-addressing hash table                   */
/*    FNV-1a, linear probing, tombstones, automatic rehash (0.7 load) */
/*    Binary file: magic AZLX + version + entries + CRC32              */
/* ------------------------------------------------------------------ */
#define LEX_MAGIC 0x415A4C58u   /* "AZLX" */
#define LEX_VERSION 1u
typedef struct { char *word; char *def; int64_t created; } LexEntry;
typedef struct { LexEntry *slots; size_t cap,count; bool dirty; size_t rev; } Lexicon;
static char *const TOMB=(char *)(uintptr_t)1;
static Lexicon g_lex;
static char g_lex_path[512]="lexicon.azlx"; /* auto-load/save (or $ABAZITH_LEX) */
static long g_lex_load_rc=-1;              /* initial load result -1=missing */

static uint64_t fnv1a(const char *s){
    uint64_t h=1469598103934665603ull;
    while(*s){ h^=(uint8_t)*s++; h*=1099511628211ull; }
    return h;
}
static void lex_init(Lexicon *L,size_t cap){
    L->cap=cap; L->count=0; L->dirty=false; L->rev=0; L->slots=xcalloc(cap,sizeof(LexEntry));
}
static void lex_free(Lexicon *L){
    for(size_t i=0;i<L->cap;i++){
        char *w=L->slots[i].word;
        if(w&&w!=TOMB){ free(w); free(L->slots[i].def); }
    }
    free(L->slots); L->slots=NULL; L->cap=L->count=0; L->dirty=false;
}
static LexEntry *lex_slot(Lexicon *L,const char *word,bool for_insert){
    size_t mask=L->cap-1, idx=(size_t)fnv1a(word)&mask;
    LexEntry *tomb=NULL;
    for(size_t probe=0;probe<L->cap;probe++){
        LexEntry *e=&L->slots[(idx+probe)&mask];
        if(!e->word) return for_insert?(tomb?tomb:e):e;
        if(e->word==TOMB){ if(!tomb) tomb=e; continue; }
        if(strcmp(e->word,word)==0) return e;
    }
    return tomb;
}
static void lex_rehash(Lexicon *L){
    size_t oldcap=L->cap; LexEntry *old=L->slots;
    bool was_dirty=L->dirty; size_t was_rev=L->rev;
    lex_init(L,oldcap*2);
    L->dirty=was_dirty; L->rev=was_rev;
    for(size_t i=0;i<oldcap;i++){
        if(old[i].word&&old[i].word!=TOMB){
            LexEntry *e=lex_slot(L,old[i].word,true);
            *e=old[i]; L->count++;
        }
    }
    free(old);
}
static void lex_put(Lexicon *L,const char *word,const char *def){
    if((L->count+1)*10>L->cap*7) lex_rehash(L);
    LexEntry *e=lex_slot(L,word,true);
    if(!e) die("lexicon full");
    if(e->word&&e->word!=TOMB){
        if(strcmp(e->def,def)!=0){ free(e->def); e->def=xstrdup(def); L->dirty=true; L->rev++; }
        return;
    }
    e->word=xstrdup(word); e->def=xstrdup(def); e->created=(int64_t)time(NULL);
    L->count++; L->dirty=true; L->rev++;
}
static LexEntry *lex_get(Lexicon *L,const char *word){
    LexEntry *e=lex_slot(L,word,false);
    return (e&&e->word&&e->word!=TOMB)?e:NULL;
}
static int lex_entry_cmp(const void *a,const void *b){
    return strcmp((*(LexEntry *const *)a)->word,(*(LexEntry *const *)b)->word);
}
static bool lex_del(Lexicon *L,const char *word){
    LexEntry *e=lex_get(L,word);
    if(!e) return false;
    free(e->word); free(e->def);
    e->word=TOMB; e->def=NULL; L->count--; L->dirty=true; L->rev++;
    return true;
}
static int lex_save(Lexicon *L,const char *path){
    ByteBuf payload={0};
    bb_u32(&payload,(uint32_t)L->count);
    for(size_t i=0;i<L->cap;i++){
        LexEntry *e=&L->slots[i];
        if(e->word&&e->word!=TOMB){
            bb_str(&payload,e->word); bb_str(&payload,e->def);
            bb_u64(&payload,(uint64_t)e->created);
        }
    }
    char tmp[600];
    int tl=snprintf(tmp,sizeof tmp,"%s.tmp",path);
    if(tl<0||(size_t)tl>=sizeof tmp){ free(payload.v); return -1; }
    FILE *f=fopen(tmp,"wb"); if(!f){ free(payload.v); return -1; }
    bool ok=true;
    wr_u32(f,LEX_MAGIC); wr_u32(f,LEX_VERSION);
    if(fwrite(payload.v,1,payload.n,f)!=payload.n) ok=false;
    if(ok) wr_u32(f,crc32(payload.v,payload.n));
    if(ferror(f)) ok=false;
    if(fclose(f)!=0) ok=false;
    if(!ok){ remove(tmp); free(payload.v); return -1; } /* preserve the original */
    if(rename(tmp,path)!=0){ remove(tmp); free(payload.v); return -1; }
    free(payload.v);
    L->dirty=false;
    return 0;
}
static long lex_load(Lexicon *L,const char *path){
    FILE *f=fopen(path,"rb"); if(!f) return -1;
    if(fseek(f,0,SEEK_END)!=0){ fclose(f); return -2; }
    long sz=ftell(f);
    if(sz<12||fseek(f,0,SEEK_SET)!=0){ fclose(f); return -2; }
    uint8_t *buf=xmalloc((size_t)sz);
    if(fread(buf,1,(size_t)sz,f)!=(size_t)sz){ free(buf); fclose(f); return -2; }
    fclose(f);
    uint32_t magic=(uint32_t)buf[0]|((uint32_t)buf[1]<<8)|((uint32_t)buf[2]<<16)|((uint32_t)buf[3]<<24);
    uint32_t ver  =(uint32_t)buf[4]|((uint32_t)buf[5]<<8)|((uint32_t)buf[6]<<16)|((uint32_t)buf[7]<<24);
    if(magic!=LEX_MAGIC||ver!=LEX_VERSION){ free(buf); return -3; }
    size_t pn=(size_t)sz-12;
    uint8_t *cb=buf+8+pn;
    uint32_t stored=(uint32_t)cb[0]|((uint32_t)cb[1]<<8)|((uint32_t)cb[2]<<16)|((uint32_t)cb[3]<<24);
    if(crc32(buf+8,pn)!=stored){ free(buf); return -4; }
    size_t p=8, end=8+pn;
    uint32_t n=(uint32_t)buf[p]|((uint32_t)buf[p+1]<<8)|((uint32_t)buf[p+2]<<16)|((uint32_t)buf[p+3]<<24);
    p+=4;
    /* transactional load: validate everything into T; then merge into L */
    bool had_entries=L->count>0, was_dirty=L->dirty;
    Lexicon T; lex_init(&T,64);
    char *word=NULL,*def=NULL;
    for(uint32_t k=0;k<n;k++){
        if(p+2>end) goto corrupt;
        size_t wl=(size_t)buf[p]|((size_t)buf[p+1]<<8); p+=2;
        if(p+wl+2>end) goto corrupt;
        word=xmalloc(wl+1); memcpy(word,buf+p,wl); word[wl]=0; p+=wl;
        size_t dl=(size_t)buf[p]|((size_t)buf[p+1]<<8); p+=2;
        if(p+dl+8>end){ free(word); goto corrupt; }
        def=xmalloc(dl+1); memcpy(def,buf+p,dl); def[dl]=0; p+=dl;
        lex_put(&T,word,def);
        LexEntry *e=lex_get(&T,word);
        if(e){ int64_t t=0; for(int i=0;i<8;i++) t|=(int64_t)buf[p+i]<<(8*i); e->created=t; }
        p+=8; free(word); free(def);
    }
    for(size_t i=0;i<T.cap;i++){
        LexEntry *e=&T.slots[i];
        if(e->word&&e->word!=TOMB){
            lex_put(L,e->word,e->def);
            LexEntry *d=lex_get(L,e->word);
            if(d) d->created=e->created;
        }
    }
    lex_free(&T);
    free(buf);
    /* loading into a populated lexicon is a merge: it must be persisted */
    L->dirty=had_entries||was_dirty;
    return (long)n;
corrupt:
    lex_free(&T);
    free(buf); return -5;
}

/* ------------------------------------------------------------------ */
/* 7. Analyzer: histogram, energy density, entropy                     */
/*    AzStats is shared by the CLI and the TUI (same math).            */
/* ------------------------------------------------------------------ */
typedef struct {
    size_t cnt[N_ELEM];
    size_t regs[5];
    size_t total;
    double energy;
    double entropy;
    double entropy_max;
} AzStats;

static void az_stats(const AzWord *w,AzStats *st){
    memset(st,0,sizeof *st);
    for(size_t i=0;i<w->n;i++){
        const AzGlyph *g=&w->v[i];
        if(g->el<0) continue;
        st->cnt[g->el]++; st->regs[g->reg]++; st->total++;
    }
    if(!st->total) return;
    for(int r=0;r<5;r++) st->energy+=(double)r*st->regs[r];
    st->energy/=4.0*st->total;
    for(int e=0;e<N_ELEM;e++)
        if(st->cnt[e]){ double p=(double)st->cnt[e]/st->total; st->entropy-=p*log2(p); }
    st->entropy_max=log2((double)N_ELEM);
}
static const char *energy_label(double energy){
    return energy<0.35?"physical predominance":
           energy>0.65?"energetic predominance":"balance";
}
static void analyze(const AzWord *w){
    AzStats st; az_stats(w,&st);
    if(!st.total){ printf("  (no glyphs to analyze)\n"); return; }
    printf("  glyphs: %zu · energy density: %.3f (%s)\n",st.total,st.energy,
           energy_label(st.energy));
    printf("  element entropy: %.3f bits (%.1f%% of maximum)\n",
           st.entropy,100*st.entropy/st.entropy_max);
    printf("  registers: ");
    for(int r=0;r<5;r++) printf("%s=%zu ",REG_SHORT[r],st.regs[r]);
    printf("\n  elements present:\n");
    for(int e=0;e<N_ELEM;e++) if(st.cnt[e]){
        printf("    %-3s ",ELEMENTS[e].name);
        for(size_t k=0;k<st.cnt[e]&&k<40;k++) putchar('#');
        printf(" %zu\n",st.cnt[e]);
    }
}

/* ------------------------------------------------------------------ */
/* 8. Game and discovery: deterministic quiz + element of the day     */
/*     The same generator feeds the CLI (`quiz`) and the TUI Game tab. */
/* ------------------------------------------------------------------ */
enum { QK_ELEM, QK_REG, QK_ESS, QK_IPA, QK_KINDS };
typedef struct {
    int kind;          /* QK_*                                */
    int el, reg;       /* target glyph                        */
    int opts[4];       /* candidate elements or registers     */
    int correct;       /* correct position in opts[0..3]       */
} QuizQ;

static uint32_t mix32(uint32_t x){
    x^=x>>16; x*=0x7feb352du; x^=x>>15; x*=0x846ca68bu; x^=x>>16;
    return x;
}
static uint32_t qrng(uint32_t *s){
    *s^=*s<<13; *s^=*s>>17; *s^=*s<<5;
    return *s;
}
static void quiz_make(QuizQ *q,uint32_t *seed){
    q->kind=(int)(qrng(seed)%QK_KINDS);
    q->el=(int)(qrng(seed)%N_ELEM);
    q->reg=(int)(qrng(seed)%5);
    if(q->kind==QK_REG){
        int pool[5]={0,1,2,3,4};
        for(int i=4;i>0;i--){ int j=(int)(qrng(seed)%(uint32_t)(i+1));
            int t=pool[i]; pool[i]=pool[j]; pool[j]=t; }
        int k=0; q->opts[k++]=q->reg;
        for(int i=0;i<5&&k<4;i++) if(pool[i]!=q->reg) q->opts[k++]=pool[i];
    } else {
        q->opts[0]=q->el;
        int k=1;
        while(k<4){
            int c=(int)(qrng(seed)%N_ELEM);
            bool dup=false;
            for(int j=0;j<k;j++) if(q->opts[j]==c) dup=true;
            if(!dup) q->opts[k++]=c;
        }
    }
    for(int i=3;i>0;i--){ int j=(int)(qrng(seed)%(uint32_t)(i+1));
        int t=q->opts[i]; q->opts[i]=q->opts[j]; q->opts[j]=t; }
    q->correct=0;
    int want=(q->kind==QK_REG)?q->reg:q->el;
    for(int i=0;i<4;i++) if(q->opts[i]==want) q->correct=i;
}
static const char *quiz_prompt(const QuizQ *q){
    switch(q->kind){
    case QK_ELEM: return "Which element is this glyph?";
    case QK_REG:  return "Which register (vowel) is this glyph?";
    case QK_ESS:  return "Which element has this essence?";
    case QK_IPA:  return "Which element sounds like this?";
    }
    return "?";
}
static const char *quiz_opt_name(const QuizQ *q,int i){
    return q->kind==QK_REG ? REG_NAME[q->opts[i]] : ELEMENTS[q->opts[i]].name;
}
static bool quiz_check(const QuizQ *q,int choice){ return choice==q->correct; }

/* Element of the day: deterministic from the date (YYYYMMDD). */
static int day_el, day_reg;
static void day_from_date(int y,int m,int d){
    uint32_t h=mix32((uint32_t)y*10000u+(uint32_t)m*100u+(uint32_t)d);
    day_el=(int)(h%N_ELEM);
    day_reg=(int)((h/N_ELEM)%5);
}
static void day_today(int *y,int *m,int *d){
    time_t t=time(NULL); struct tm *tm=localtime(&t);
    if(!tm){ *y=1970; *m=1; *d=1; return; }
    *y=tm->tm_year+1900; *m=tm->tm_mon+1; *d=tm->tm_mday;
}
static void day_refresh(void){ int y,m,d; day_today(&y,&m,&d); day_from_date(y,m,d); }

/* ------------------------------------------------------------------ */
/* 9. CLI / REPL: dispatch through a function-pointer table            */
/* ------------------------------------------------------------------ */
static const char *MANNER_NAME[6]={"vowel","plosive","fricative","affricate","nasal","approximant"};

static int cmd_help(int argc,char **argv);
static int tui_run(void);          /* section 11 */
static int repl_loop(void);        /* below */
static int cmd_day(int argc,char **argv); /* defined after the rasterizer */

static int cmd_tui(int argc,char **argv){ (void)argc;(void)argv; return tui_run(); }
static int cmd_repl(int argc,char **argv){ (void)argc;(void)argv; return repl_loop(); }

static void join_args(int argc,char **argv,int from,char *buf,size_t cap){
    buf[0]=0; size_t o=0;
    for(int i=from;i<argc;i++){
        size_t l=strlen(argv[i]);
        if(o&&o+1<cap){ buf[o++]=' '; }
        if(o+l>=cap) l=cap-o-1;
        memcpy(buf+o,argv[i],l); o+=l;
    }
    buf[o]=0;
}
static int cmd_version(int argc,char **argv){
    (void)argc;(void)argv;
    printf("ABAZITH ENGINE v%s\n",AZ_VERSION);
    printf("  C11 core · ncursesw interface · 24 elements x 5 registers = 120 glyphs\n");
    printf("  lexicon: %s (or $ABAZITH_LEX)\n",g_lex_path);
    printf("  default heuristic: %s (ABAZITH_LANG=pt|en)\n",g_lang?"EN":"PT");
    printf("  non-official local implementation for study · abazith.com\n");
    printf("  F E R M I ∞ H A R T · contact@fermihart.com\n");
    return 0;
}
static int cmd_about(int argc,char **argv){
    (void)argc;(void)argv;
    printf("  ABAZITH ENGINE v%s · C11 core + ncursesw\n",AZ_VERSION);
    printf("  ──────────────────────────────────────────────────────\n");
    printf("  authors (system) ..... Samuel Alderson and Matt Garrett\n");
    printf("  site ................. abazith.com\n");
    printf("  local implementation . F E R M I ∞ H A R T\n");
    printf("  contact .............. contact@fermihart.com\n");
    printf("  github ............... github.com/fermihart\n");
    printf("  license .............. BSD-3-Clause (LICENSE file)\n");
    printf("\n");
    printf("  NON-OFFICIAL implementation, for study and contemplation.\n");
    printf("  Essences and transliteration rules are local heuristics;\n");
    printf("  the official meanings are at abazith.com.\n");
    printf("  Full credits in the AUTHORS file.\n");
    return 0;
}
static int cmd_lang(int argc,char **argv){
    if(argc>1){
        if(!strcmp(argv[1],"pt")) g_lang=0;
        else if(!strcmp(argv[1],"en")) g_lang=1;
        else { printf("usage: lang pt|en\n"); return 1; }
    }
    printf("transliteration heuristic: %s\n",g_lang?"EN (English)":"PT (Portuguese)");
    return 0;
}
static int cmd_translate(int argc,char **argv){
    if(argc<2){ printf("usage: translate <text>\n"); return 1; }
    char text[2048]; join_args(argc,argv,1,text,sizeof text);
    AzWord w={0}; az_from_text(text,&w);
    if(!w.n){ printf("  (nothing to transliterate)\n"); aw_free(&w); return 1; }
    char strip[4096]; word_strip(&w,strip,sizeof strip);
    char rd[4096];    word_spell(&w,rd,sizeof rd);
    printf("  %s\n  reading: %s\n  %zu glyph(s)\n",strip,rd,w.n);
    aw_free(&w); return 0;
}
static int cmd_decode(int argc,char **argv){
    if(argc<2){ printf("usage: decode <word>\n"); return 1; }
    char text[2048]; join_args(argc,argv,1,text,sizeof text);
    AzWord w={0}; az_from_text(text,&w);
    if(!w.n){ printf("  (nothing to decode)\n"); aw_free(&w); return 1; }
    printf("  #  glyph  element   register                essence (local)\n");
    int k=0; char nm[8];
    for(size_t i=0;i<w.n;i++){
        const AzGlyph *g=&w.v[i];
        if(g->el<0){ printf("  -  | (word boundary)\n"); continue; }
        glyph_name(g,nm); k++;
        printf("  %02d %-6s %-9s %-23s %s\n",k,nm,ELEMENTS[g->el].name,
               REG_NAME[g->reg],ELEMENTS[g->el].essence);
    }
    aw_free(&w); return 0;
}
static int parse_glyph_arg(const char *arg,int *el,int *reg){
    char up[16]; size_t i=0;
    for(;arg[i]&&i<15;i++) up[i]=(char)toupper((unsigned char)arg[i]);
    up[i]=0;
    *el=-1; *reg=-1;
    if(!strcmp(up,"AA")){ *el=EL_AE; *reg=REG_A; return 1; }
    if(!strcmp(up,"UU")){ *el=EL_AE; *reg=REG_U; return 1; }
    if(!strcmp(up,"II")){ *el=EL_AE; *reg=REG_I; return 1; }
    if(!strcmp(up,"EE")){ *el=EL_AE; *reg=REG_E; return 1; }
    size_t nl=strlen(up), take=0;
    for(int e=0;e<N_ELEM;e++){
        size_t l=strlen(ELEMENTS[e].name);
        if(l<=nl&&!strncmp(up,ELEMENTS[e].name,l)&&l>take){ *el=e; take=l; }
    }
    if(*el<0) return 0;
    const char *suf=up+take;
    if(!*suf){ *reg=-1; return 1; }
    if(strlen(suf)!=1) return 0;
    for(int r=0;r<5;r++) if(REG_VOWEL[r]&&REG_VOWEL[r]==suf[0]){ *reg=r; return 1; }
    return 0;
}
static int cmd_info(int argc,char **argv){
    if(argc<2){ printf("usage: info <element|glyph>   e.g.: info R · info RE · info THU\n"); return 1; }
    int el,reg;
    if(!parse_glyph_arg(argv[1],&el,&reg)){ printf("  unknown element/glyph: %s\n",argv[1]); return 1; }
    const Element *e=&ELEMENTS[el];
    printf("  element %s · sound /%s/ · %s %s\n",e->name,e->ipa,
           MANNER_NAME[e->manner],e->voiced?"voiced":"voiceless");
    printf("  essence: %s\n",e->essence);
    printf("  the five registers (from physical to energetic):\n");
    for(int r=0;r<5;r++){
        AzGlyph g={el,r}; char nm[8]; glyph_name(&g,nm);
        printf("    %-4s %-23s%s\n",nm,REG_NAME[r],(r==reg)?"  <- requested":"");
    }
    if(el==EL_R||el==EL_O)
        printf("  note: closed consonant + O (e.g. RO) sits outside the spectrum:\n"
               "        it carries the physical AND the energetic at once (R lesson)\n");
    return 0;
}
static int cmd_analyze(int argc,char **argv){
    if(argc<2){ printf("usage: analyze <text>\n"); return 1; }
    char text[2048]; join_args(argc,argv,1,text,sizeof text);
    AzWord w={0}; az_from_text(text,&w);
    analyze(&w); aw_free(&w); return 0;
}
static int cmd_create(int argc,char **argv){
    if(argc<2){ printf("usage: create <word> [definition]\n"); return 1; }
    AzWord w={0}; az_from_text(argv[1],&w);
    if(!w.n){ printf("  word has no representable sounds\n"); aw_free(&w); return 1; }
    char def[1024]; join_args(argc,argv,2,def,sizeof def);
    if(!def[0]) snprintf(def,sizeof def,"(no definition)");
    lex_put(&g_lex,argv[1],def);
    char strip[4096]; word_strip(&w,strip,sizeof strip);
    printf("  %s\n  saved to lexicon: \"%s\" = %s\n",strip,argv[1],def);
    aw_free(&w); return 0;
}
static int cmd_words(int argc,char **argv){
    (void)argc;(void)argv;
    printf("  lexicon: %zu word(s)%s\n",g_lex.count,g_lex.dirty?" (unsaved changes)":"");
    LexEntry **v=xmalloc((g_lex.count?g_lex.count:1)*sizeof *v);
    size_t k=0;
    for(size_t i=0;i<g_lex.cap;i++){
        LexEntry *e=&g_lex.slots[i];
        if(e->word&&e->word!=TOMB) v[k++]=e;
    }
    if(k>1) qsort(v,k,sizeof *v,lex_entry_cmp);
    for(size_t i=0;i<k;i++){
        LexEntry *e=v[i];
        time_t t=(time_t)e->created; struct tm *tm=localtime(&t);
        char tb[32]="?";
        if(tm) strftime(tb,sizeof tb,"%Y-%m-%d %H:%M",tm);
        printf("    %-24s %-40s %s\n",e->word,e->def,tb);
    }
    free(v);
    return 0;
}
static int cmd_find(int argc,char **argv){
    if(argc<2){ printf("usage: find <word>\n"); return 1; }
    LexEntry *e=lex_get(&g_lex,argv[1]);
    if(!e){ printf("  not found: %s\n",argv[1]); return 1; }
    printf("  %s = %s\n",e->word,e->def);
    AzWord w={0}; az_from_text(e->word,&w);
    char strip[4096]; word_strip(&w,strip,sizeof strip);
    printf("  %s\n",strip); aw_free(&w); return 0;
}
static int cmd_forget(int argc,char **argv){
    if(argc<2){ printf("usage: forget <word>\n"); return 1; }
    printf(lex_del(&g_lex,argv[1])?"  removed\n":"  not found\n");
    return 0;
}
static int cmd_save(int argc,char **argv){
    const char *path=(argc>1)?argv[1]:g_lex_path;
    if(lex_save(&g_lex,path)){ printf("  failed to save %s\n",path); return 1; }
    printf("  lexicon saved (%zu words) to %s\n",g_lex.count,path); return 0;
}
static int cmd_load(int argc,char **argv){
    const char *path=(argc>1)?argv[1]:g_lex_path;
    long r=lex_load(&g_lex,path);
    if(r<0){ printf("  failed to load (code %ld: invalid/corrupted file?)\n",r); return 1; }
    printf("  %ld word(s) loaded from %s\n",r,path); return 0;
}
static int cmd_svg(int argc,char **argv){
    if(argc<3){ printf("usage: svg word <text> <file.svg> | svg grid <file> | svg wheel <file>\n"); return 1; }
    if(!strcmp(argv[1],"grid")){
        if(svg_grid_file(argv[2])){ printf("  failed to open file\n"); return 1; }
        printf("  120-glyph grid -> %s\n",argv[2]); return 0;
    }
    if(!strcmp(argv[1],"wheel")){
        if(svg_wheel_file(argv[2])){ printf("  failed to open file\n"); return 1; }
        printf("  wheel of 24 sounds -> %s\n",argv[2]); return 0;
    }
    if(!strcmp(argv[1],"word")){
        if(argc<4){ printf("usage: svg word <text> <file.svg>\n"); return 1; }
        AzWord w={0}; az_from_text(argv[2],&w);
        if(!w.n){ printf("  nothing to draw\n"); aw_free(&w); return 1; }
        char title[2200]; snprintf(title,sizeof title,"ABAZITH · %s",argv[2]);
        int r=svg_word_file(&w,argv[3],title);
        aw_free(&w);
        if(r){ printf("  failed to open file\n"); return 1; }
        printf("  word in glyphs -> %s\n",argv[3]); return 0;
    }
    printf("  unknown svg subcommand: %s\n",argv[1]); return 1;
}
static int cmd_wav(int argc,char **argv){
    if(argc<3){ printf("usage: wav <text> <file.wav>\n"); return 1; }
    AzWord w={0}; az_from_text(argv[1],&w);
    if(!w.n){ printf("  nothing to synthesize\n"); aw_free(&w); return 1; }
    FVec out={0};
    for(size_t i=0;i<w.n;i++){
        if(w.v[i].el<0){ for(int k=0;k<(int)(0.08*FS);k++) fv_push(&out,0); continue; }
        synth_glyph(&out,w.v[i].el,w.v[i].reg);
    }
    int r=wav_write(argv[2],&out);
    if(!r) printf("  audio: %.2f s · %zu samples -> %s\n",(double)out.n/FS,out.n,argv[2]);
    else printf("  failed to open file\n");
    free(out.v); aw_free(&w); return r?1:0;
}
static int cmd_spell(int argc,char **argv){
    if(argc<2){ printf("usage: spell <text>\n"); return 1; }
    char text[2048]; join_args(argc,argv,1,text,sizeof text);
    AzWord w={0}; az_from_text(text,&w);
    char rd[4096]; word_spell(&w,rd,sizeof rd);
    printf("  %s\n",rd);
    aw_free(&w); return 0;
}
static int cmd_quiz(int argc,char **argv){
    int rounds=8; uint32_t seed=(uint32_t)time(NULL)|1u;
    for(int i=1;i<argc;i++){
        if(!strcmp(argv[i],"--seed")&&i+1<argc) seed=(uint32_t)strtoul(argv[++i],NULL,10)|1u;
        else if(isdigit((unsigned char)argv[i][0])) rounds=atoi(argv[i]);
    }
    if(rounds<1) rounds=1;
    if(rounds>200) rounds=200;
    printf("  ABAZITH QUIZ · %d round(s) · answer 1..4 (q quits)\n",rounds);
    int score=0,streak=0,best=0,played=0;
    char line[128];
    for(int r=0;r<rounds;r++){
        QuizQ q; quiz_make(&q,&seed);
        printf("\n  [%d/%d] %s\n",r+1,rounds,quiz_prompt(&q));
        if(q.kind==QK_ELEM||q.kind==QK_REG){
            AzGlyph g={q.el,q.reg}; char nm[8]; glyph_name(&g,nm);
            printf("    glyph: %s\n",nm);
        } else if(q.kind==QK_ESS) printf("    \"%s\"\n",ELEMENTS[q.el].essence);
        else printf("    /%s/\n",ELEMENTS[q.el].ipa);
        for(int i=0;i<4;i++) printf("    %d) %s\n",i+1,quiz_opt_name(&q,i));
        for(;;){
            printf("  answer> "); fflush(stdout);
            if(!fgets(line,sizeof line,stdin)){ r=rounds; break; }
            if(line[0]=='q'||line[0]=='Q'){ r=rounds; break; }
            int a=atoi(line)-1;
            if(a<0||a>3){ printf("  invalid answer (1..4)\n"); continue; }
            played++;
            if(quiz_check(&q,a)){
                score++; streak++; if(streak>best) best=streak;
                if(q.kind==QK_REG) printf("  ✓ %s\n",REG_NAME[q.reg]);
                else printf("  ✓ %s\n",ELEMENTS[q.el].essence);
            } else {
                streak=0;
                printf("  ✗ it was %s",quiz_opt_name(&q,q.correct));
                if(q.kind==QK_REG) printf(" (%s)",REG_NAME[q.reg]);
                else printf(" (%s)",ELEMENTS[q.el].essence);
                printf("\n");
            }
            break;
        }
    }
    printf("\n  score: %d/%d · best streak: %d\n",score,played,best);
    return 0;
}
static int cmd_html(int argc,char **argv){
    const char *path=argc>1?argv[1]:"abazith.html";
    if(html_file(path)){ printf("  failed to write %s\n",path); return 1; }
    printf("  interactive playground -> %s (open it in a browser)\n",path);
    return 0;
}
static double now_sec(void){
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts);
    return (double)ts.tv_sec+(double)ts.tv_nsec/1e9;
}
static int cmd_bench(int argc,char **argv){
    (void)argc;(void)argv;
    printf("  ABAZITH ENGINE v%s · benchmark\n",AZ_VERSION);
    const char *corpus="ABAZITH IS A SYSTEM OF SOUNDS REALITY HEART KEY CHEESE WINDOW";
    double t0=now_sec(); size_t gl=0;
    for(int it=0;it<4000;it++){ AzWord w={0}; az_from_text(corpus,&w); gl+=w.n; aw_free(&w); }
    double t1=now_sec();
    printf("    G2P         : %zu glyphs in %.3f s = %.0f glyphs/s\n",
           gl,t1-t0,(double)gl/(t1-t0));
    Lexicon L; lex_init(&L,64); char key[32];
    t0=now_sec();
    for(int it=0;it<50000;it++){ snprintf(key,sizeof key,"B%05d",it); lex_put(&L,key,"x"); }
    for(int it=0;it<50000;it++){ snprintf(key,sizeof key,"B%05d",it); (void)lex_get(&L,key); }
    t1=now_sec();
    printf("    lexicon     : 100000 ops in %.3f s = %.0f ops/s (%zu keys)\n",
           t1-t0,100000.0/(t1-t0),L.count);
    lex_free(&L);
    t0=now_sec(); size_t smp=0;
    for(int it=0;it<400;it++){ FVec v={0};
        for(int e=0;e<N_ELEM;e++) synth_glyph(&v,e,e%5);
        smp+=v.n; free(v.v); }
    t1=now_sec();
    printf("    DSP         : %.1f M samples in %.3f s = %.2f M samples/s\n",
           (double)smp/1e6,t1-t0,(double)smp/1e6/(t1-t0));
    const char *td=getenv("TMPDIR"); if(!td||!*td) td="/tmp";
    char tmp[512]; snprintf(tmp,sizeof tmp,"%s/abazith_bench_%ld.svg",td,(long)getpid());
    t0=now_sec();
    for(int it=0;it<60;it++) svg_grid_file(tmp);
    t1=now_sec();
    printf("    SVG grid    : 60 files in %.3f s = %.1f files/s\n",t1-t0,60.0/(t1-t0));
    remove(tmp);
    return 0;
}
static int cmd_quit(int argc,char **argv){ (void)argc;(void)argv; return 99; }

/* ------------------------------------------------------------------ */
/* 10. Selftest                                                         */
/* ------------------------------------------------------------------ */
static int st_run=0,st_fail=0;
#define CHECK(c,msg) do{ st_run++; if(c){printf("  ok    %s\n",msg);} \
                         else {st_fail++;printf("  FAIL  %s\n",msg);} }while(0)
static bool strip_is(const char *text,const char *want){
    AzWord w={0}; az_from_text(text,&w);
    char buf[512]; word_strip(&w,buf,sizeof buf);
    bool ok=!strcmp(buf,want);
    if(!ok) printf("      got '%s', expected '%s'\n",buf,want);
    aw_free(&w); return ok;
}
static long file_size(const char *p){
    FILE *f=fopen(p,"rb"); if(!f) return -1;
    fseek(f,0,SEEK_END); long n=ftell(f); fclose(f); return n;
}
static int count_substr(const char *hay,const char *needle){
    int n=0; const char *p=hay;
    while((p=strstr(p,needle))){ n++; p+=strlen(needle); }
    return n;
}
static int cmd_selftest(int argc,char **argv){
    (void)argc;(void)argv;
    int saved_lang=g_lang;
    printf("== ABAZITH ENGINE v%s · selftest ==\n",AZ_VERSION);
    char fold[64]; fold_utf8("Coração — ção!",fold,sizeof fold);
    CHECK(!strcmp(fold,"CORASSAO SSAO"),"UTF-8/accent folding (ç -> SS)");
    g_lang=0;
    CHECK(strip_is("CASA","[KA] [ZA]"),"G2P PT: intervocalic S -> Z (CASA)");
    CHECK(strip_is("CAÇA","[KA] [SA]"),"G2P PT: ç -> S without becoming Z (CAÇA)");
    CHECK(strip_is("CORAÇÃO","[K] [O] [RA] [SA] [O]"),"G2P PT: Ç + ão (CORAÇÃO)");
    CHECK(strip_is("RITMO","[RI] [T] [M] [O]"),"G2P PT: RITMO (clusters + O rule)");
    CHECK(strip_is("CHAVE","[SHA] [VE]"),"G2P PT: CHAVE (CH->SH)");
    CHECK(strip_is("ABACAXI","[AA] [BA] [KA] [SHI]"),"G2P PT: ABACAXI");
    CHECK(strip_is("QUEIJO","[KE] [I] [J] [O]"),"G2P PT: QUEIJO (QU + O)");
    CHECK(strip_is("TEXTO","[TE] [S] [T] [O]"),"G2P PT: X before consonant -> S (TEXTO)");
    CHECK(strip_is("EXAME","[EE] [ZA] [ME]"),"G2P PT: X after initial E -> Z (EXAME)");
    CHECK(strip_is("XICARA","[SHI] [KA] [RA]"),"G2P PT: X inicial -> SH (XICARA)");
    CHECK(strip_is("TCHAU","[CHA] [WU]"),"G2P PT: TCH -> CH (TCHAU)");
    CHECK(strip_is("FILHO","[FI] [L] [Y] [O]"),"G2P PT: LH -> L + Y (FILHO)");
    AzWord sw={0}; char rd[256];
    az_from_text("CASA",&sw); word_spell(&sw,rd,sizeof rd);
    CHECK(!strcmp(rd,"ka za"),"phonetic reading: CASA -> ka za");
    aw_free(&sw);
    g_lang=1;
    CHECK(strip_is("THE","[THE]"),"G2P EN: THE (element TH)");
    CHECK(strip_is("CHURCH","[CHU] [R] [CH]"),"G2P EN: CHURCH");
    CHECK(strip_is("MAKE","[MA] [K]"),"G2P EN: silent magic E (MAKE)");
    CHECK(strip_is("NIGHT","[NI] [T]"),"G2P EN: GH silent after vowel (NIGHT)");
    CHECK(strip_is("BRIDGE","[B] [RI] [J]"),"G2P EN: DGE -> J (BRIDGE)");
    CHECK(strip_is("SEE","[S] [I]"),"G2P EN: EE -> I (SEE)");
    CHECK(strip_is("QUICK","[K] [WI] [K]"),"G2P EN: QU -> K + W (QUICK)");
    CHECK(strip_is("BOX","[B] [O] [K] [S]"),"G2P EN: X -> K + S (BOX)");
    az_from_text("THU",&sw); word_spell(&sw,rd,sizeof rd);
    CHECK(!strcmp(rd,"thu"),"phonetic reading: THU -> thu");
    aw_free(&sw);
    g_lang=saved_lang;
    AzGlyph g={EL_AE,REG_GERAL}; char nm[8]; glyph_name(&g,nm);
    CHECK(!strcmp(nm,"AE"),"AE general glyph name");
    g.reg=REG_A; glyph_name(&g,nm);
    CHECK(!strcmp(nm,"AA"),"AE physical glyph name = AA");
    g.reg=REG_I; glyph_name(&g,nm);
    int pel,preg;
    CHECK(!strcmp(nm,"II")&&parse_glyph_arg("II",&pel,&preg)&&pel==EL_AE&&preg==REG_I,
          "AE embodied glyph = II (name + parser)");
    bool rt=true;
    for(int el=0;el<N_ELEM;el++) for(int reg=0;reg<5;reg++){
        AzGlyph gg={el,reg}; char n[8]; glyph_name(&gg,n);
        int pe,pr;
        if(!parse_glyph_arg(n,&pe,&pr)){ rt=false; continue; }
        int want=(reg==REG_GERAL)?-1:reg;
        if(pe!=el||pr!=want){
            /* known collision: I+REG_I is also written II (= AE embodied) */
            if(!(el==EL_I&&reg==REG_I&&pe==EL_AE&&pr==REG_I)) rt=false;
        }
    }
    CHECK(rt,"the 120 glyph names round-trip through the parser");
    CHECK(crc32("123456789",9)==0xCBF43926u,"CRC32 reference vector");
    Lexicon T; lex_init(&T,16);
    char key[32]; bool ok=true;
    for(int i=0;i<2000;i++){ snprintf(key,sizeof key,"K%04d",i); lex_put(&T,key,"x"); }
    for(int i=0;i<2000;i++){ snprintf(key,sizeof key,"K%04d",i); if(!lex_get(&T,key)) ok=false; }
    CHECK(ok&&T.count==2000&&T.dirty,"hash: 2000 inserts + rehash + lookup");
    for(int i=0;i<2000;i+=2){ snprintf(key,sizeof key,"K%04d",i); lex_del(&T,key); }
    ok=T.count==1000;
    for(int i=1;i<2000;i+=2){ snprintf(key,sizeof key,"K%04d",i); if(!lex_get(&T,key)) ok=false; }
    CHECK(ok,"hash: 1000 deletions with tombstones");
    size_t rv=T.rev; lex_put(&T,"K0000","mudou");
    CHECK(T.rev>rv,"lexicon: revision invalidates the TUI snapshot");
    lex_free(&T);
    const char *td=getenv("TMPDIR");
    if(!td||!*td) td="/tmp";
    char f_lex[512],f_wav[512],f_svg[512],f_grid[512],f_wheel[512],f_esc[512],f_html[512],f_mut[512];
    snprintf(f_lex,sizeof f_lex,"%s/abazith_selftest_%ld.azlx",td,(long)getpid());
    snprintf(f_wav,sizeof f_wav,"%s/abazith_selftest_%ld.wav",td,(long)getpid());
    snprintf(f_svg,sizeof f_svg,"%s/abazith_selftest_%ld.svg",td,(long)getpid());
    snprintf(f_grid,sizeof f_grid,"%s/abazith_selftest_%ld_grid.svg",td,(long)getpid());
    snprintf(f_wheel,sizeof f_wheel,"%s/abazith_selftest_%ld_wheel.svg",td,(long)getpid());
    snprintf(f_esc,sizeof f_esc,"%s/abazith_selftest_%ld_esc.svg",td,(long)getpid());
    snprintf(f_html,sizeof f_html,"%s/abazith_selftest_%ld.html",td,(long)getpid());
    snprintf(f_mut,sizeof f_mut,"%s/abazith_selftest_%ld_mut.azlx",td,(long)getpid());
    Lexicon A,B; lex_init(&A,16); lex_init(&B,16);
    lex_put(&A,"LIGHT","radiation that reaches the surface");
    lex_put(&A,"SOUND","the field that spreads");
    CHECK(lex_save(&A,f_lex)==0&&!A.dirty,"lexicon: atomic save + dirty cleared");
    CHECK(lex_load(&B,f_lex)==2&&!B.dirty,"lexicon: load + CRC + dirty cleared");
    LexEntry *e=lex_get(&B,"LIGHT");
    CHECK(e&&!strcmp(e->def,"radiation that reaches the surface"),"lexicon: integrity after load");
    Lexicon C; lex_init(&C,16); lex_put(&C,"OLD","x");
    CHECK(lex_load(&C,f_lex)==2&&C.count==3&&C.dirty,
          "lexicon: merge into populated lexicon preserves dirty");
    lex_free(&A); lex_free(&B); lex_free(&C);
    AzWord w={0}; az_from_text("REALITY",&w);
    AzStats st; az_stats(&w,&st);
    size_t rsum=0; for(int r=0;r<5;r++) rsum+=st.regs[r];
    CHECK(st.total>0&&rsum==st.total&&st.entropy_max>0&&st.energy>=0&&st.energy<=1
          &&st.entropy<=st.entropy_max+1e-9,"analysis: shared statistics within range");
    FVec fv={0};
    for(size_t i=0;i<w.n;i++) if(w.v[i].el>=0) synth_glyph(&fv,w.v[i].el,w.v[i].reg);
    bool loud=false;
    for(size_t i=0;i<fv.n;i++) if(fabs(fv.v[i])>0.01) loud=true;
    CHECK(loud,"DSP: synthesized signal is not silent");
    CHECK(wav_write(f_wav,&fv)==0&&file_size(f_wav)==44+(long)fv.n*2,
          "DSP: WAV written with consistent size");
    FILE *f=fopen(f_wav,"rb");
    char magic[5]={0}; if(f){ if(fread(magic,1,4,f)!=4) magic[0]=0; fclose(f); }
    CHECK(!strcmp(magic,"RIFF"),"DSP: RIFF header");
    remove(f_wav);
    CHECK(svg_word_file(&w,f_svg,"test")==0&&file_size(f_svg)>500,"SVG: word");
    CHECK(svg_grid_file(f_grid)==0&&file_size(f_grid)>5000,"SVG: 120-glyph grid");
    CHECK(svg_wheel_file(f_wheel)==0&&file_size(f_wheel)>5000,"SVG: wheel of 24 sounds");
    FILE *xf=fopen(f_esc,"w");
    bool escok=false;
    if(xf){ svg_open(xf,100,50); svg_text(xf,50,25,10,COL_INK,"A&B<C>"); svg_close(xf); fclose(xf); }
    FILE *rf=fopen(f_esc,"rb");
    if(rf){ char eb[512]={0}; size_t en=fread(eb,1,sizeof eb-1,rf); eb[en]=0; fclose(rf);
            escok=strstr(eb,"&amp;")&&strstr(eb,"&lt;")&&strstr(eb,"&gt;"); }
    CHECK(escok,"SVG: XML escaping of titles");
    /* element of the day: deterministic and covers the whole wheel */
    day_from_date(2026,12,7);
    int de=day_el,dr=day_reg;
    day_from_date(2026,12,7);
    CHECK(de==day_el&&dr==day_reg&&de>=0&&de<N_ELEM&&dr>=0&&dr<5,
          "day: deterministic and within range");
    int seen[24]={0}, combos[24][5]={{0}}, nseen=0, ncomb=0;
    for(int n=0;n<1200;n++){
        day_from_date(2000+n/12,1+n%12,1+n%28);
        if(!seen[day_el]){ seen[day_el]=1; nseen++; }
        if(!combos[day_el][day_reg]){ combos[day_el][day_reg]=1; ncomb++; }
    }
    CHECK(nseen==N_ELEM&&ncomb==N_ELEM*5,"day: 1200 dates cover all 120 glyphs");
    /* quiz: deterministic, unique options and the correct answer always present */
    uint32_t sa=777,sb=777; QuizQ qa,qb;
    quiz_make(&qa,&sa); quiz_make(&qb,&sb);
    CHECK(qa.kind==qb.kind&&qa.el==qb.el&&qa.reg==qb.reg&&qa.correct==qb.correct
          &&!memcmp(qa.opts,qb.opts,sizeof qa.opts),"quiz: deterministic generation from a seed");
    uint32_t s=99; bool okq=true; int kk[4]={0};
    for(int k=0;k<500;k++){
        QuizQ q; quiz_make(&q,&s);
        kk[q.kind]++;
        if(q.correct<0||q.correct>3) okq=false;
        for(int i=0;i<4;i++) for(int j=i+1;j<4;j++) if(q.opts[i]==q.opts[j]) okq=false;
        int want=(q.kind==QK_REG)?q.reg:q.el;
        if(q.opts[q.correct]!=want) okq=false;
        for(int i=0;i<4;i++){
            int v=q.opts[i];
            if(q.kind==QK_REG){ if(v<0||v>4) okq=false; }
            else if(v<0||v>=N_ELEM) okq=false;
        }
    }
    CHECK(okq&&kk[0]&&kk[1]&&kk[2]&&kk[3],"quiz: 500 valid questions across the 4 modes");
    /* HTML playground: symbols, wheel, grid and embedded JS */
    CHECK(html_file(f_html)==0&&file_size(f_html)>50000,"HTML: playground generated");
    FILE *hf=fopen(f_html,"rb");
    bool hok=false;
    if(hf){
        fseek(hf,0,SEEK_END); long hn=ftell(hf); rewind(hf);
        char *hb=xmalloc((size_t)hn+1);
        if(fread(hb,1,(size_t)hn,hf)==(size_t)hn){
            hb[hn]=0;
            hok=count_substr(hb,"<symbol")==120
                &&count_substr(hb,"class='hit'")==120
                &&count_substr(hb,"class='cell'")==120
                &&strstr(hb,"const EL=[")&&strstr(hb,"synthGlyph")
                &&strstr(hb,"const PRESETS=[")&&strstr(hb,"</html>");
        }
        free(hb); fclose(hf);
    }
    CHECK(hok,"HTML: 120 symbols + wheel + grid + embedded JS");
    remove(f_html);
    /* lexicon corruption: never crashes and never leaves partial state */
    long fsz=file_size(f_lex);
    bool robust=(fsz>20);
    char *fdata=xmalloc((size_t)(fsz>0?fsz:1));
    FILE *ff=fopen(f_lex,"rb");
    if(ff){ if(fread(fdata,1,(size_t)fsz,ff)!=(size_t)fsz) robust=false; fclose(ff); }
    else robust=false;
    size_t pn=(size_t)(fsz>12?fsz-12:0);
    for(int it=0;it<60&&robust;it++){
        char *mut=xmalloc((size_t)fsz);
        memcpy(mut,fdata,(size_t)fsz);
        size_t off=8+(size_t)(mix32((uint32_t)it*7u+3u)%pn);
        mut[off]^=(char)(1+mix32((uint32_t)it*13u+5u)%255u);
        uint32_t crc=crc32(mut+8,pn);
        mut[8+pn]=(char)(crc&0xFF); mut[9+pn]=(char)((crc>>8)&0xFF);
        mut[10+pn]=(char)((crc>>16)&0xFF); mut[11+pn]=(char)((crc>>24)&0xFF);
        FILE *mf=fopen(f_mut,"wb");
        if(!mf||fwrite(mut,1,(size_t)fsz,mf)!=(size_t)fsz) robust=false;
        if(mf) fclose(mf);
        Lexicon M; lex_init(&M,8); lex_put(&M,"ANCHOR","x");
        long r=lex_load(&M,f_mut);
        if(r>=0){
            size_t cnt=0;
            for(size_t i=0;i<M.cap;i++){
                LexEntry *x=&M.slots[i];
                if(x->word&&x->word!=TOMB){ cnt++; if(!x->def) robust=false; }
            }
            if(cnt!=M.count) robust=false;
        } else if(M.count!=1||!lex_get(&M,"ANCHOR")) robust=false;
        lex_free(&M);
        free(mut);
    }
    remove(f_mut);
    CHECK(robust,"lexicon: 60 corrupted files (CRC recomputed) with no crash or partial state");
    char *zmut=xmalloc((size_t)fsz);
    memcpy(zmut,fdata,(size_t)fsz); zmut[8]^=1;
    FILE *zf=fopen(f_mut,"wb"); if(zf){ fwrite(zmut,1,(size_t)fsz,zf); fclose(zf); }
    Lexicon Z; lex_init(&Z,8); lex_put(&Z,"X","y");
    long zr=(fsz>0)?lex_load(&Z,f_mut):-99;
    CHECK(zr==-4&&Z.count==1&&lex_get(&Z,"X"),"lexicon: invalid CRC rejected without touching the lexicon");
    lex_free(&Z); free(zmut); free(fdata);
    remove(f_lex); remove(f_svg); remove(f_grid); remove(f_wheel); remove(f_esc);
    /* deterministic fuzz of the text pipeline */
    uint32_t fs=mix32(424242);
    bool fok=true;
    static const char *alphabet="ABCEGHIJKLMNOPQRSTUVWXYZ abcdefghijklmnopqrstuvwxyz 0123456789 .,!?-;:";
    size_t alen=strlen(alphabet);
    for(int it=0;it<1500&&fok;it++){
        char buf[80]; size_t len=(size_t)(qrng(&fs)%60), o=0;
        while(o+4<sizeof buf&&o<len){
            uint32_t r=qrng(&fs);
            if(r%7==0){ buf[o++]=(char)0xC3; buf[o++]=(char)(0x80+r%64); }
            else buf[o++]=alphabet[r%alen];
        }
        buf[o]=0;
        AzWord fw={0}; az_from_text(buf,&fw);
        char fstrip[2048], fspell[2048];
        word_strip(&fw,fstrip,sizeof fstrip);
        word_spell(&fw,fspell,sizeof fspell);
        AzStats fst; az_stats(&fw,&fst);
        size_t rs=0,cs=0;
        for(int r=0;r<5;r++) rs+=fst.regs[r];
        for(int el=0;el<N_ELEM;el++) cs+=fst.cnt[el];
        if(rs!=fst.total||cs!=fst.total||fst.total>fw.n) fok=false;
        if(fw.n&&(!fstrip[0]||!fspell[0])) fok=false;
        aw_free(&fw);
    }
    CHECK(fok,"fuzz: 1500 random inputs (UTF-8 included) with no broken invariants");
    free(fv.v); aw_free(&w);
    printf("== %d tests, %d failure(s) ==\n",st_run,st_fail);
    return st_fail?1:0;
}

/* --- command table --- */
typedef struct { const char *name; int (*fn)(int,char**); const char *usage; } Command;
static const Command COMMANDS[]={
 {"help",     cmd_help,     "help                              this help"},
 {"version",  cmd_version,  "version                           version and modes"},
 {"about",    cmd_about,    "about                             author, contact, license and credits"},
 {"tui",      cmd_tui,      "tui                               opens the ncurses interface"},
 {"repl",     cmd_repl,     "repl                              opens the text REPL"},
 {"lang",     cmd_lang,     "lang pt|en                        language heuristic"},
 {"translate",cmd_translate,"translate <text>                 text -> glyphs"},
 {"decode",   cmd_decode,   "decode <word>                    glyphs + registers + essences"},
 {"info",     cmd_info,     "info <element|glyph>              details (e.g.: R, RE, THU)"},
 {"analyze",  cmd_analyze,  "analyze <text>                   energy, entropy, histogram"},
 {"create",   cmd_create,   "create <word> [definition]        adds a word to the lexicon"},
 {"words",    cmd_words,    "words                             lists the lexicon"},
 {"find",     cmd_find,     "find <word>                       searches the lexicon"},
 {"forget",   cmd_forget,   "forget <word>                     removes from the lexicon"},
 {"save",     cmd_save,     "save [file.azlx]                  saves the lexicon (binary+CRC32)"},
 {"load",     cmd_load,     "load [file.azlx]                  loads/imports the lexicon"},
 {"svg",      cmd_svg,      "svg word <text> <file> | grid <file> | wheel <file>"},
 {"wav",      cmd_wav,      "wav <text> <file.wav>             synthesizes the word sound"},
 {"spell",    cmd_spell,    "spell <text>                      phonetic reading of the glyphs"},
 {"day",      cmd_day,      "day [YYYYMMDD]                    element of the day (art + essence)"},
 {"quiz",     cmd_quiz,     "quiz [rounds] [--seed N]          game: guess elements"},
 {"html",     cmd_html,     "html [file.html]                  interactive playground"},
 {"bench",    cmd_bench,    "bench                             engine micro-benchmarks"},
 {"selftest", cmd_selftest, "selftest                          internal test battery"},
 {"quit",     cmd_quit,     "quit | exit                       closes the REPL"},
};
static int cmd_help(int argc,char **argv){
    (void)argc;(void)argv;
    printf("  ABAZITH ENGINE v%s — modes: no arguments=TUI · tui · repl · <command>\n",AZ_VERSION);
    printf("  commands:\n");
    for(size_t i=0;i<sizeof COMMANDS/sizeof COMMANDS[0];i++)
        printf("    %s\n",COMMANDS[i].usage);
    return 0;
}
static int dispatch(int argc,char **argv){
    const char *cmd=argv[0];
    if(!strcmp(cmd,"exit")||!strcmp(cmd,"q")) return 99;
    if(!strcmp(cmd,"--help")||!strcmp(cmd,"-h")) cmd="help";
    else if(!strcmp(cmd,"--version")||!strcmp(cmd,"-v")) cmd="version";
    for(size_t i=0;i<sizeof COMMANDS/sizeof COMMANDS[0];i++)
        if(!strcmp(cmd,COMMANDS[i].name)) return COMMANDS[i].fn(argc,argv);
    printf("  unknown command: %s (use help)\n",argv[0]);
    return 1;
}
static int split_line(char *s,char **av,int max){
    int ac=0; char *p=s;
    while(*p&&ac<max){
        while(*p==' '||*p=='\t') p++;
        if(!*p) break;
        if(*p=='"'){ p++; av[ac++]=p; while(*p&&*p!='"') p++; if(*p) *p++=0; }
        else { av[ac++]=p; while(*p&&*p!=' '&&*p!='\t') p++; if(*p) *p++=0; }
    }
    return ac;
}
static void banner(void){
    printf("+----------------------------------------------+\n");
    printf("|    A B A Z I T H   E N G I N E   v%-3s        |\n",AZ_VERSION);
    printf("|    24 elements · 5 registers · 120 glyphs    |\n");
    printf("|    non-official local implementation of      |\n");
    printf("|    the abazith.com system                    |\n");
    printf("|    F E R M I ∞ H A R T · BSD-3-Clause        |\n");
    printf("+----------------------------------------------+\n");
    printf("type 'help' to see the commands · 'tui' opens the interface\n");
}
static int repl_loop(void){
    banner();
    char line[4096]; char *av[32];
    int rc=0;
    for(;;){
        fputs("abazith> ",stdout); fflush(stdout);
        if(!fgets(line,sizeof line,stdin)) break;
        line[strcspn(line,"\r\n")]=0;
        int ac=split_line(line,av,32);
        if(!ac) continue;
        rc=dispatch(ac,av);
        if(rc==99) break;
    }
    return 0;
}

/* ------------------------------------------------------------------ */
/* 11. ncurses TUI: the full interface                                 */
/*    Panels: Text, Grid, Wheel, Lexicon, Analysis, Game and Help.     */
/*    Mouse, color themes, UTF-8 editor with cursor, scrolling via     */
/*    PgUp/PgDn/Home/End and save only when dirty.                     */
/* ------------------------------------------------------------------ */
enum { TAB_TRANS=0, TAB_GRID, TAB_WHEEL, TAB_LEX, TAB_ANA, TAB_GAME, TAB_HELP, N_TABS };
enum { CP_INK=1, CP_ACC, CP_DIM, CP_SEL, CP_ERR, CP_BAR, CP_TAB, CP_OK };

typedef struct {
    int  tab;
    char text[512];
    AzWord word;
    int  strip_left, dec_top;          /* translate: scroll offsets      */
    int  grid_r, grid_c;               /* grid: cursor                  */
    int  grid_top, grid_left;
    int  wheel_el, wheel_reg;          /* wheel: selection              */
    int  lex_sel, lex_top;             /* lexicon: cursor/scroll         */
    int  ana_top, help_top;
    char msg[256];
    int  msg_kind;                     /* 0 info · 1 ok · 2 error        */
} State;
static State S;
static bool g_color=false;
static bool g_default_bg=false;
static volatile sig_atomic_t g_quit=0;
static void on_sig(int sig){ (void)sig; g_quit=1; }

/* --- color themes ----------------------------------------------------- */
typedef struct {
    const char *name;
    short ink, acc, dim, sel_fg, sel_bg, bar_fg, bar_bg, err, ok;
} Theme;
static const Theme THEMES[]={
 {"amber",  COLOR_WHITE, COLOR_YELLOW,  COLOR_CYAN,  COLOR_BLACK, COLOR_YELLOW,
            COLOR_BLACK, COLOR_CYAN,   COLOR_RED,  COLOR_GREEN},
 {"cyan",   COLOR_WHITE, COLOR_CYAN,    COLOR_BLUE,  COLOR_BLACK, COLOR_CYAN,
            COLOR_BLACK, COLOR_BLUE,   COLOR_RED,  COLOR_GREEN},
 {"green",  COLOR_WHITE, COLOR_GREEN,   COLOR_CYAN,  COLOR_BLACK, COLOR_GREEN,
            COLOR_BLACK, COLOR_BLUE,   COLOR_RED,  COLOR_GREEN},
 {"magenta",COLOR_WHITE, COLOR_MAGENTA, COLOR_CYAN,  COLOR_BLACK, COLOR_MAGENTA,
            COLOR_BLACK, COLOR_BLUE,   COLOR_RED,  COLOR_GREEN},
 {"blue",   COLOR_WHITE, COLOR_BLUE,    COLOR_CYAN,  COLOR_WHITE, COLOR_BLUE,
            COLOR_WHITE, COLOR_BLUE,   COLOR_RED,  COLOR_CYAN},
};
#define N_THEMES ((int)(sizeof THEMES/sizeof THEMES[0]))
static int g_theme=0;

static void apply_theme(int i){
    if(!g_color) return;
    const Theme *t=&THEMES[i];
    short bg=g_default_bg?-1:COLOR_BLACK;
    init_pair(CP_INK,t->ink,bg);
    init_pair(CP_ACC,t->acc,bg);
    init_pair(CP_DIM,t->dim,bg);
    init_pair(CP_SEL,t->sel_fg,t->sel_bg);
    init_pair(CP_ERR,t->err,bg);
    init_pair(CP_BAR,t->bar_fg,t->bar_bg);
    init_pair(CP_TAB,t->sel_fg,t->sel_bg);
    init_pair(CP_OK,t->ok,bg);
}
static attr_t CA(int pair){
    if(g_color) return COLOR_PAIR(pair);
    switch(pair){
    case CP_SEL: case CP_BAR: case CP_TAB: return A_REVERSE;
    case CP_ACC: case CP_ERR: return A_BOLD;
    case CP_DIM: return A_DIM;
    default: return A_NORMAL;
    }
}
static void msg(int kind,const char *fmt,...){
    va_list ap; va_start(ap,fmt);
    vsnprintf(S.msg,sizeof S.msg,fmt,ap);
    va_end(ap); S.msg_kind=kind;
}
static void reparse(void){
    aw_free(&S.word);
    az_from_text(S.text,&S.word);
    S.strip_left=0; S.dec_top=0;
}

/* --- game state (tab 6) ----------------------------------------------- */
typedef struct {
    QuizQ q; uint32_t seed;
    int score, streak, best;
    int chosen;            /* -1 = not answered yet */
    char fb[256];
} Game;
static Game G;
static void game_new(void){
    quiz_make(&G.q,&G.seed);
    G.chosen=-1; G.fb[0]=0;
}
static void game_init(void){
    if(!G.seed) G.seed=(uint32_t)time(NULL)|1u;
    game_new();
}
static void game_answer(int k){
    if(G.chosen>=0||k<0||k>3) return;
    G.chosen=k;
    if(quiz_check(&G.q,k)){
        G.score++; G.streak++; if(G.streak>G.best) G.best=G.streak;
        snprintf(G.fb,sizeof G.fb,"✓ %s",ELEMENTS[G.q.el].essence);
    } else {
        G.streak=0;
        if(G.q.kind==QK_REG)
            snprintf(G.fb,sizeof G.fb,"✗ it was %s",REG_NAME[G.q.reg]);
        else
            snprintf(G.fb,sizeof G.fb,"✗ it was %s (%s)",ELEMENTS[G.q.el].name,
                     ELEMENTS[G.q.el].essence);
    }
}

/* ------------------------------------------------------------------ */
/* Rasterizer: same official geometry as the SVG, in characters        */
/* values: 0 empty · 1 ink · 2 dimmed                                   */
/* ------------------------------------------------------------------ */
typedef struct { int w,h; unsigned char v[9][13]; } Art;   /* max 13x9 */
static void art_clear(Art *a,int w,int h){ a->w=w; a->h=h; memset(a->v,0,sizeof a->v); }
static void art_plot(Art *a,double x,double y,int val){
    int px=(int)lround((x+1.25)/2.5*(a->w-1));
    int py=(int)lround((1.25-y)/2.5*(a->h-1));
    if(px<0||px>=a->w||py<0||py>=a->h) return;
    if(val==1 || a->v[py][px]==0) a->v[py][px]=(unsigned char)val;
}
static void art_line(Art *a,double x0,double y0,double x1,double y1,int val){
    for(int k=0;k<=20;k++){ double t=k/20.0; art_plot(a,x0+(x1-x0)*t,y0+(y1-y0)*t,val); }
}
static void art_path_seg(void *va,double x0,double y0,double x1,double y1,
                         double x2,double y2,double x3,double y3,int kind){
    Art *a=va;
    /* 24x24 (center 12) -> the same [-1.25,1.25] space as art_plot */
    #define AX(px) (((px)-12.0)/12.0*1.25*1.15)
    #define AY(py) (-((py)-12.0)/12.0*1.25*1.15)
    if(kind==3){
        art_plot(a,AX(x1),AY(y1),1);
    } else if(kind==4){
        art_line(a,AX(x0),AY(y0),AX(x1),AY(y1),1);
    } else if(kind==0){
        art_line(a,AX(x0),AY(y0),AX(x1),AY(y1),1);
    } else if(kind==1){
        for(int k=0;k<=20;k++){
            double t=k/20.0,u=1-t;
            double bx=u*u*u*AX(x0)+3*u*u*t*AX(x1)+3*u*t*t*AX(x2)+t*t*t*AX(x3);
            double by=u*u*u*AY(y0)+3*u*u*t*AY(y1)+3*u*t*t*AY(y2)+t*t*t*AY(y3);
            art_plot(a,bx,by,1);
        }
    } else {
        for(int k=0;k<=20;k++){
            double t=k/20.0,u=1-t;
            double bx=u*u*AX(x0)+2*u*t*AX(x1)+t*t*AX(x2);
            double by=u*u*AY(y0)+2*u*t*AY(y1)+t*t*AY(y2);
            art_plot(a,bx,by,1);
        }
    }
    #undef AX
    #undef AY
}
static void art_circle_seg(void *va,double gx,double gy,double gr){
    Art *a=va;
    double x=(gx-12.0)/12.0*1.25*1.15, y=-(gy-12.0)/12.0*1.25*1.15;
    double rr=gr/12.0*1.25*1.15;
    if(rr<0.08){ art_plot(a,x,y,1); return; }
    for(int k=0;k<32;k++){
        double t=2*PI*k/32;
        art_plot(a,x+rr*cos(t),y+rr*sin(t),1);
    }
}
static void render_art(Art *a,int el,int reg){
    art_clear(a,a->w,a->h);
    /* Rasterizes the official outline (24x24) into the text grid: the
       same glyph as the playground wheel and grid, in characters.    */
    const char *g=GLYPH_PATH[el][reg];
    const char *p=g;
    while((p=strstr(p,"d=\""))){
        p+=3;
        const char *q=strchr(p,'"');
        if(!q) break;
        char *d=xmalloc((size_t)(q-p)+1);
        memcpy(d,p,(size_t)(q-p)); d[q-p]=0;
        path_walk(d,art_path_seg,a);
        free(d);
        p=q;
    }
    circles_walk(GLYPH_PATH[el][reg],art_circle_seg,a);
}
static void art_to_win(WINDOW *win,int y,int x,const Art *a,int reg){
    int mh,mw; getmaxyx(win,mh,mw);
    for(int r=0;r<a->h;r++) for(int c=0;c<a->w;c++){
        int v=a->v[r][c];
        if(!v || y+r<0 || y+r>=mh || x+c<0 || x+c>=mw) continue;
        wattrset(win,v==2?CA(CP_DIM):CA(reg==REG_E?CP_ACC:CP_INK));
        mvwaddstr(win,y+r,x+c,v==2?"░":"█");
    }
}

/* ------------------------------------------------------------------ */
/* UTF-8, line editor and dialogs                                      */
/* ------------------------------------------------------------------ */
static size_t utf8_char_len(unsigned char c){
    if(c<0x80) return 1;
    if((c&0xE0)==0xC0) return 2;
    if((c&0xF0)==0xE0) return 3;
    if((c&0xF8)==0xF0) return 4;
    return 1;
}
static size_t utf8_next(const char *s,size_t i){
    if(!s[i]) return i;
    size_t n=utf8_char_len((unsigned char)s[i]);
    size_t j=i+1;
    while(j<i+n && s[j] && ((unsigned char)s[j]&0xC0)==0x80) j++;
    return j;
}
static size_t utf8_prev(const char *s,size_t i){
    if(!i) return 0;
    size_t j=i-1;
    while(j>0 && ((unsigned char)s[j]&0xC0)==0x80) j--;
    return j;
}
static int utf8_cols(const char *s,size_t from,size_t to){
    int n=0; size_t i=from;
    while(i<to && s[i]){ i=utf8_next(s,i); n++; }
    return n;
}
static void utf8_clip_copy(const char *src,int width,char *out,size_t cap){
    size_t i=0,o=0; int cols=0;
    if(!cap) return;
    while(src[i] && cols<width){
        size_t n=utf8_next(src,i)-i;
        if(o+n>=cap) break;
        memcpy(out+o,src+i,n); o+=n; i+=n; cols++;
    }
    out[o]=0;
}
static int utf8_enc(unsigned int c,char *o){
    if(c<0x80){ o[0]=(char)c; return 1; }
    if(c<0x800){ o[0]=(char)(0xC0|(c>>6)); o[1]=(char)(0x80|(c&63)); return 2; }
    if(c<0x10000){ o[0]=(char)(0xE0|(c>>12)); o[1]=(char)(0x80|((c>>6)&63));
                   o[2]=(char)(0x80|(c&63)); return 3; }
    o[0]=(char)(0xF0|(c>>18)); o[1]=(char)(0x80|((c>>12)&63));
    o[2]=(char)(0x80|((c>>6)&63)); o[3]=(char)(0x80|(c&63)); return 4;
}
static bool edit_line(int y,int x,char *buf,size_t cap,int width){
    char orig[512]; snprintf(orig,sizeof orig,"%s",buf);
    size_t len=strlen(buf), cur=len;
    if(width<4) width=4;
    size_t vcap=(size_t)width*4+8;
    char *vis=xmalloc(vcap);
    curs_set(1);
    bool ok=true;
    for(;;){
        size_t start=0;
        while(utf8_cols(buf,start,cur)>=width) start=utf8_next(buf,start);
        utf8_clip_copy(buf+start,width,vis,vcap);
        int col=utf8_cols(buf,start,cur);
        attrset(CA(CP_INK));
        move(y,x); for(int i=0;i<width;i++) addch(' ');
        mvaddstr(y,x,vis);
        move(y,x+col);
        refresh();
        wint_t wc=0; int rc=get_wch(&wc);
        if(rc==ERR){ if(g_quit){ ok=false; break; } continue; }
        bool fkey=(rc==KEY_CODE_YES);
        if(fkey && wc==KEY_RESIZE) continue;
        if((!fkey && (wc=='\n'||wc=='\r')) || (fkey && wc==KEY_ENTER)) break;
        if(!fkey && wc==27){ snprintf(buf,cap,"%s",orig); ok=false; break; }
        if((fkey && wc==KEY_LEFT) || (!fkey && wc==2)){ cur=utf8_prev(buf,cur); continue; }
        if((fkey && wc==KEY_RIGHT)|| (!fkey && wc==6)){ cur=utf8_next(buf,cur); continue; }
        if((fkey && wc==KEY_HOME) || (!fkey && wc==1)){ cur=0; continue; }
        if((fkey && wc==KEY_END)  || (!fkey && wc==5)){ cur=len; continue; }
        if(!fkey && wc==21){ buf[0]=0; len=0; cur=0; continue; }
        if(wc==KEY_BACKSPACE || (!fkey&&(wc==127||wc==8))){
            if(cur){
                size_t p=utf8_prev(buf,cur);
                memmove(buf+p,buf+cur,len-cur+1);
                len-=(cur-p); cur=p;
            }
            continue;
        }
        if(fkey && wc==KEY_DC){
            if(cur<len){
                size_t n=utf8_next(buf,cur);
                memmove(buf+cur,buf+n,len-n+1);
                len-=(n-cur);
            }
            continue;
        }
        if(!fkey && wc>=32 && wc<0x110000){
            char enc[4]; int n=utf8_enc((unsigned int)wc,enc);
            if(len+(size_t)n<cap){
                memmove(buf+cur+n,buf+cur,len-cur+1);
                memcpy(buf+cur,enc,(size_t)n); len+=(size_t)n; cur+=(size_t)n;
            }
        }
    }
    free(vis); curs_set(0);
    return ok;
}
static bool prompt(const char *label,const char *def,char *out,size_t cap){
    char buf[512]; snprintf(buf,sizeof buf,"%s",def);
    attrset(CA(CP_BAR));
    move(LINES-2,0); for(int i=0;i<COLS;i++) addch(' ');
    mvaddstr(LINES-2,0,label);
    int x=(int)strlen(label)+1;
    bool ok=edit_line(LINES-2,x,buf,sizeof buf,COLS-x-1);
    if(ok) snprintf(out,cap,"%.*s",(int)(cap-1),buf);
    return ok;
}
static int wrap_text(const char *s,int width,char out[][160],int maxlines){
    int n=0; const char *p=s;
    if(width<1) width=1;
    if(width>159) width=159;
    while(*p&&n<maxlines){
        const char *q=p, *last_space=NULL;
        int cols=0;
        while(*q&&cols<width){
            if(*q==' ') last_space=q;
            q+=utf8_char_len((unsigned char)*q); cols++;
        }
        if(!*q){
            size_t l=strlen(p);
            if(l>159){ l=159; while(l>0&&((unsigned char)p[l]&0xC0)==0x80) l--; }
            memcpy(out[n],p,l); out[n][l]=0; n++; break;
        }
        const char *end=last_space&&last_space>p?last_space:q;
        size_t l=(size_t)(end-p);
        if(l>159){ l=159; while(l>0&&((unsigned char)p[l]&0xC0)==0x80) l--; }
        if(!l) break;
        memcpy(out[n],p,l); out[n][l]=0; n++;
        p=end+(last_space&&last_space>p?1:0);
        while(*p==' ') p++;
    }
    return n;
}

/* ------------------------------------------------------------------ */
/* Popups                                                              */
/* ------------------------------------------------------------------ */
static void popup_glyph(int el,int reg){
    const Element *e=&ELEMENTS[el];
    int H=16,W=56;
    if(H>LINES-2||W>COLS-2){ msg(2,"terminal too small for the popup"); return; }
    WINDOW *win=newwin(H,W,(LINES-H)/2,(COLS-W)/2);
    if(!win) return;
    keypad(win,TRUE);
    wattrset(win,CA(CP_INK)); wbkgd(win,CA(CP_INK));
    box(win,0,0);
    AzGlyph g={el,reg}; char nm[8]; glyph_name(&g,nm);
    char title[64]; snprintf(title,sizeof title," %s · glyph %s ",e->name,nm);
    int tw=utf8_cols(title,0,strlen(title));
    wattrset(win,CA(CP_ACC)|A_BOLD); mvwaddstr(win,0,(W-tw)/2,title);
    Art a; art_clear(&a,11,7); render_art(&a,el,reg);
    art_to_win(win,3,3,&a,reg);
    wattrset(win,CA(CP_INK));
    mvwprintw(win,2,17,"element %s · /%s/",e->name,e->ipa);
    mvwprintw(win,3,17,"%s %s",MANNER_NAME[e->manner],e->voiced?"voiced":"voiceless");
    wattrset(win,CA(CP_ACC));
    mvwprintw(win,4,17,"register: %s",REG_NAME[reg]);
    wattrset(win,CA(CP_INK));
    char lines[6][160];
    int n=wrap_text(e->essence,W-20,lines,6);
    for(int i=0;i<n&&6+i<H-4;i++) mvwaddstr(win,6+i,17,lines[i]);
    char forms[128]="forms:";
    for(int r=0;r<5;r++){
        AzGlyph gg={el,r}; char n2[8]; glyph_name(&gg,n2);
        size_t l=strlen(forms); snprintf(forms+l,sizeof forms-l," %s",n2);
    }
    wattrset(win,CA(CP_DIM)); mvwaddstr(win,H-4,3,forms);
    mvwaddstr(win,H-2,3,"press any key to close");
    wrefresh(win);
    wgetch(win);
    delwin(win);
}
static void popup_word(LexEntry *e){
    int H=15,W=60;
    if(H>LINES-2||W>COLS-2){ msg(2,"terminal too small for the popup"); return; }
    WINDOW *win=newwin(H,W,(LINES-H)/2,(COLS-W)/2);
    if(!win) return;
    keypad(win,TRUE);
    wattrset(win,CA(CP_INK)); wbkgd(win,CA(CP_INK));
    box(win,0,0);
    char wtxt[256]; utf8_clip_copy(e->word,W-6,wtxt,sizeof wtxt);
    char title[260]; snprintf(title,sizeof title," %s ",wtxt);
    int tw=utf8_cols(title,0,strlen(title));
    if(tw>W-2) tw=W-2;
    int tx=(W-tw)/2; if(tx<1) tx=1;
    wattrset(win,CA(CP_ACC)|A_BOLD); mvwaddstr(win,0,tx,title);
    wattrset(win,CA(CP_INK));
    char lines[6][160];
    int n=wrap_text(e->def,W-6,lines,4);
    for(int i=0;i<n;i++) mvwaddstr(win,2+i,3,lines[i]);
    AzWord w={0}; az_from_text(e->word,&w);
    char strip[1024]; word_strip(&w,strip,sizeof strip);
    aw_free(&w);
    int n2=wrap_text(strip,W-6,lines,5);
    wattrset(win,CA(CP_ACC));
    for(int i=0;i<n2&&6+i<H-2;i++) mvwaddstr(win,6+i,3,lines[i]);
    wattrset(win,CA(CP_DIM)); mvwaddstr(win,H-2,3,"press any key to close");
    wrefresh(win);
    wgetch(win);
    delwin(win);
}

/* ------------------------------------------------------------------ */
/* Panels                                                              */
/* ------------------------------------------------------------------ */
static void clip_utf8(const char *s,int maxcols,char *out,size_t cap){
    size_t i=0,o=0; int cols=0;
    if(!cap) return;
    if(maxcols<0) maxcols=0;
    while(s[i]&&cols<maxcols){
        size_t n=utf8_next(s,i)-i;
        if(o+n>=cap) break;
        memcpy(out+o,s+i,n); o+=n; i+=n; cols++;
    }
    out[o]=0;
}
static void bar(char *out,double frac,int width){
    if(frac<0) frac=0;
    if(frac>1) frac=1;
    int fill=(int)lround(frac*width), o=0;
    for(int i=0;i<width;i++) o+=sprintf(out+o,"%s",i<fill?"█":"░");
    out[o]=0;
}
static const int GRID_ORDER[5]={REG_E,REG_I,REG_GERAL,REG_U,REG_A};

static void panel_trans(int y0,int h,int w){
    attrset(CA(CP_DIM)); mvaddstr(y0,1,"text:");
    if(S.text[0]){
        char tmp[600]; clip_utf8(S.text,w-9,tmp,sizeof tmp);
        attrset(CA(CP_INK)|A_BOLD); mvaddstr(y0,8,tmp);
    } else {
        attrset(CA(CP_DIM)); mvaddstr(y0,8,"(empty — press i to edit)");
    }
    int cell=13, vis=w/cell; if(vis<1) vis=1;
    int maxleft=(int)S.word.n-vis; if(maxleft<0) maxleft=0;
    if(S.strip_left>maxleft) S.strip_left=maxleft;
    if(S.strip_left<0) S.strip_left=0;
    Art a; art_clear(&a,11,7);
    for(int i=0;i<vis && S.strip_left+i<(int)S.word.n;i++){
        const AzGlyph *g=&S.word.v[S.strip_left+i];
        int x=i*cell+1;
        if(g->el<0){ attrset(CA(CP_DIM)); mvaddstr(y0+5,x+5,"·"); continue; }
        render_art(&a,g->el,g->reg);
        art_to_win(stdscr,y0+2,x,&a,g->reg);
        char nm[8]; glyph_name(g,nm);
        attrset(CA(CP_INK)|A_BOLD);
        mvaddstr(y0+9,x+(11-(int)strlen(nm))/2,nm);
        attrset(CA(CP_DIM));
        mvaddstr(y0+10,x+5,REG_SHORT[g->reg]);
    }
    if(!S.word.n){ attrset(CA(CP_DIM)); mvaddstr(y0+5,2,"(no glyphs)"); }
    if(h<14) return;
    attrset(CA(CP_DIM));
    char div[256]; clip_utf8("── decoding ──────────────────────────────────────────────────────────",w-2,div,sizeof div);
    mvaddstr(y0+11,1,div);
    mvprintw(y0+12,1,"%2s  %-5s  %-2s  %-21s  %s","#","glyph","el","register","essence (local)");
    int rows=h-13; if(rows<0) rows=0;
    int maxtop=(int)S.word.n-rows; if(maxtop<0) maxtop=0;
    if(S.dec_top>maxtop) S.dec_top=maxtop;
    if(S.dec_top<0) S.dec_top=0;
    int k=0;
    for(size_t i=0;i<S.word.n;i++){
        const AzGlyph *g=&S.word.v[i];
        if(g->el>=0) k++;
        int r=k-1;
        if(g->el<0) continue;
        if(r<S.dec_top||r>=S.dec_top+rows) continue;
        char nm[8]; glyph_name(g,nm);
        char ess[600]; clip_utf8(ELEMENTS[g->el].essence,w-41,ess,sizeof ess);
        attrset(CA(CP_INK));
        mvprintw(y0+13+(r-S.dec_top),1,"%2d  %-5s  %-2s  %-21s  %s",
                 k,nm,ELEMENTS[g->el].name,REG_NAME[g->reg],ess);
    }
}
static void panel_grid(int y0,int h,int w){
    const int cw=11,ch=7,left=3;
    int cols_vis=(w-left)/cw; if(cols_vis<1) cols_vis=1;
    int rows_vis=(h-2)/ch;   if(rows_vis<1) rows_vis=1;
    if(S.grid_c<S.grid_left) S.grid_left=S.grid_c;
    if(S.grid_c>=S.grid_left+cols_vis) S.grid_left=S.grid_c-cols_vis+1;
    if(S.grid_r<S.grid_top) S.grid_top=S.grid_r;
    if(S.grid_r>=S.grid_top+rows_vis) S.grid_top=S.grid_r-rows_vis+1;
    if(S.grid_left<0) S.grid_left=0;
    if(S.grid_top<0) S.grid_top=0;
    Art a; art_clear(&a,9,5);
    for(int ci=0;ci<cols_vis&&S.grid_left+ci<N_ELEM;ci++){
        int el=S.grid_left+ci;
        attrset(CA(CP_ACC)|A_BOLD);
        mvaddstr(y0,left+ci*cw+(cw-(int)strlen(ELEMENTS[el].name))/2,ELEMENTS[el].name);
    }
    for(int ri=0;ri<rows_vis&&S.grid_top+ri<5;ri++){
        int reg=GRID_ORDER[S.grid_top+ri];
        attrset(CA(CP_DIM));
        mvaddstr(y0+1+ri*ch+2,0,REG_SHORT[reg]);
        for(int ci=0;ci<cols_vis&&S.grid_left+ci<N_ELEM;ci++){
            int el=S.grid_left+ci;
            render_art(&a,el,reg);
            art_to_win(stdscr,y0+1+ri*ch,left+ci*cw+1,&a,reg);
            AzGlyph g={el,reg}; char nm[8]; glyph_name(&g,nm);
            bool sel=(S.grid_top+ri==S.grid_r&&el==S.grid_c);
            attrset(sel?CA(CP_SEL)|A_BOLD:CA(CP_INK));
            mvaddstr(y0+1+ri*ch+5,left+ci*cw+(cw-(int)strlen(nm))/2,nm);
        }
    }
    int reg=GRID_ORDER[S.grid_r];
    AzGlyph g={S.grid_c,reg}; char nm[8]; glyph_name(&g,nm);
    char line[600];
    snprintf(line,sizeof line,"%s · %s — %s",nm,REG_NAME[reg],ELEMENTS[S.grid_c].essence);
    char tmp[600]; clip_utf8(line,w-2,tmp,sizeof tmp);
    attrset(CA(CP_DIM)); mvaddstr(y0+h-1,1,tmp);
}
/* Dynamic polar wheel: 24 elements (angle) x 5 registers (rings).
   Draws the rings and points straight to the screen instead of
   rasterizing a fixed canvas — so the whole wheel fits any terminal.  */
static int g_wcx=0, g_wcy=0;
static double g_wrx=10, g_wry=5;
static double reg_radius(int reg){ return 0.35+0.65*reg/4.0; }
static void wheel_geometry(int vw,int vh){
    if(vw<1) vw=1;
    if(vh<1) vh=1;
    double rx_max=vw/2.0-3.5;
    double ry_max=vh/2.0-1.5;
    if(rx_max<4) rx_max=4;
    if(ry_max<1) ry_max=1;
    double ry=rx_max*0.46;
    if(ry>ry_max) ry=ry_max;
    double rx=ry/0.46;
    if(rx>rx_max) rx=rx_max;
    g_wcx=vw/2; g_wcy=vh/2;
    g_wrx=rx; g_wry=ry;
}
static void wheel_screen(int el,int reg,int *x,int *y){
    double a=-PI/2+2*PI*el/N_ELEM, f=reg_radius(reg);
    *x=(int)lround(g_wcx+g_wrx*f*cos(a));
    *y=(int)lround(g_wcy+g_wry*f*sin(a));
}
static void wheel_plot(int y0,int vw,int vh,int x,int y,const char *s,attr_t at){
    if(x<0||x>=vw||y<0||y>=vh) return;
    attrset(at); mvaddstr(y0+y,x,s);
}
static void wheel_ring(int y0,int vw,int vh,int reg){
    double f=reg_radius(reg);
    int steps=(int)(140+80*f);
    attr_t at=(reg==S.wheel_reg)?CA(CP_ACC):CA(CP_DIM);
    for(int k=0;k<steps;k++){
        double t=2*PI*k/steps;
        int x=(int)lround(g_wcx+g_wrx*f*cos(t));
        int y=(int)lround(g_wcy+g_wry*f*sin(t));
        wheel_plot(y0,vw,vh,x,y,"·",at);
    }
}
static void panel_wheel(int y0,int h,int w){
    int iw=26, ix=w-iw;
    if(ix<20){ ix=20; iw=w-ix; }
    int vw=ix-1, vh=h;
    if(vw<1) vw=1;
    if(vh<1) vh=1;
    wheel_geometry(vw,vh);
    wheel_ring(y0,vw,vh,4);                 /* outer outline */
    if(S.wheel_reg!=4) wheel_ring(y0,vw,vh,S.wheel_reg);
    /* the 24 spokes of 5 points form the rings visually */
    for(int el=0;el<N_ELEM;el++){
        bool sel_el=(el==S.wheel_el);
        for(int r=0;r<5;r++){
            int x,y; wheel_screen(el,r,&x,&y);
            const char *ch="·";
            attr_t at=CA(CP_DIM);
            if(sel_el&&r==S.wheel_reg){ ch="◆"; at=CA(CP_SEL)|A_BOLD; }
            else if(sel_el){ ch="•"; at=CA(CP_ACC)|A_BOLD; }
            wheel_plot(y0,vw,vh,x,y,ch,at);
        }
    }
    /* radius of the selected element */
    double sa=-PI/2+2*PI*S.wheel_el/N_ELEM;
    for(int k=0;k<=64;k++){
        double f=0.20+0.80*k/64.0;
        int x=(int)lround(g_wcx+g_wrx*f*cos(sa));
        int y=(int)lround(g_wcy+g_wry*f*sin(sa));
        wheel_plot(y0,vw,vh,x,y,"·",CA(CP_ACC));
    }
    for(int r=0;r<5;r++){
        int x,y; wheel_screen(S.wheel_el,r,&x,&y);
        const char *ch=(r==S.wheel_reg)?"◆":"•";
        attr_t at=(r==S.wheel_reg)?CA(CP_SEL)|A_BOLD:CA(CP_ACC)|A_BOLD;
        wheel_plot(y0,vw,vh,x,y,ch,at);
    }
    /* register legend (from outer ring E to inner A) */
    for(int r=4;r>=0;r--){
        int ly=g_wcy+(4-r)-2;
        attr_t at=(r==S.wheel_reg)?CA(CP_ACC)|A_BOLD:CA(CP_DIM);
        wheel_plot(y0,vw,vh,1,ly,REG_SHORT[r],at);
    }
    /* names of the 24 elements around */
    for(int el=0;el<N_ELEM;el++){
        double a=-PI/2+2*PI*el/N_ELEM;
        int lx=(int)lround(g_wcx+(g_wrx+3)*cos(a));
        int ly=(int)lround(g_wcy+(g_wry+1)*sin(a));
        int tw=(int)strlen(ELEMENTS[el].name);
        lx-=tw/2;
        if(ly<0||ly>=vh) continue;
        if(lx<0) lx=0;
        if(lx+tw>vw) lx=vw-tw;
        if(lx<0) continue;
        attr_t at=(el==S.wheel_el)?CA(CP_ACC)|A_BOLD:CA(CP_DIM);
        wheel_plot(y0,vw,vh,lx,ly,ELEMENTS[el].name,at);
    }
    attrset(CA(CP_DIM));
    for(int y=0;y<h;y++) mvaddstr(y0+y,ix-1,"│");
    Art a; art_clear(&a,11,7);
    render_art(&a,S.wheel_el,S.wheel_reg);
    art_to_win(stdscr,y0+1,ix+2,&a,S.wheel_reg);
    AzGlyph g={S.wheel_el,S.wheel_reg}; char nm[8]; glyph_name(&g,nm);
    attrset(CA(CP_INK)|A_BOLD);
    mvprintw(y0+9,ix+1,"%s · %s",ELEMENTS[S.wheel_el].name,nm);
    attrset(CA(CP_ACC));
    mvaddnstr(y0+10,ix+1,REG_NAME[S.wheel_reg],iw-2);
    attrset(CA(CP_DIM));
    mvprintw(y0+11,ix+1,"/%s/ %s",ELEMENTS[S.wheel_el].ipa,
             ELEMENTS[S.wheel_el].voiced?"voiced":"voiceless");
    char lines[8][160];
    int n=wrap_text(ELEMENTS[S.wheel_el].essence,iw-2,lines,8);
    attrset(CA(CP_INK));
    for(int i=0;i<n&&13+i<h-1;i++) mvaddstr(y0+13+i,ix+1,lines[i]);
    attrset(CA(CP_DIM));
    if(h>2) mvaddnstr(y0+h-1,ix+1,"←→ sound · ↑↓ register",iw-2);
}
static LexEntry **lex_list=NULL;
static size_t lex_n=0, lex_cap=0, lex_cache_rev=(size_t)-1;
static void lex_snapshot(void){
    if(lex_cache_rev!=g_lex.rev){        /* only regroup/sort when changed */
        if(g_lex.count>lex_cap){
            size_t nc=lex_cap?lex_cap:64;
            while(nc<g_lex.count) nc*=2;
            lex_list=xrealloc(lex_list,nc*sizeof *lex_list);
            lex_cap=nc;
        }
        lex_n=0;
        for(size_t i=0;i<g_lex.cap;i++){
            LexEntry *e=&g_lex.slots[i];
            if(e->word&&e->word!=TOMB&&lex_n<lex_cap) lex_list[lex_n++]=e;
        }
        if(lex_n>1) qsort(lex_list,lex_n,sizeof(LexEntry *),lex_entry_cmp);
        lex_cache_rev=g_lex.rev;
    }
    if(S.lex_sel>=(int)lex_n) S.lex_sel=(int)lex_n-1;
    if(S.lex_sel<0) S.lex_sel=0;
}
static void panel_lex(int y0,int h,int w){
    lex_snapshot();
    char head[300];
    snprintf(head,sizeof head,"%zu word(s)%s · Enter view · a add · d delete · s save · l load",
             g_lex.count,g_lex.dirty?" *":"");
    char htmp[300]; clip_utf8(head,w-2,htmp,sizeof htmp);
    attrset(CA(CP_DIM));
    mvaddstr(y0,1,htmp);
    if(!lex_n){
        attrset(CA(CP_DIM));
        mvaddstr(y0+2,2,"(empty lexicon — press a to create the first word)");
        return;
    }
    int rows=h-2; if(rows<1) rows=1;
    if(S.lex_sel<S.lex_top) S.lex_top=S.lex_sel;
    if(S.lex_sel>=S.lex_top+rows) S.lex_top=S.lex_sel-rows+1;
    if(S.lex_top<0) S.lex_top=0;
    for(int i=0;i<rows&&S.lex_top+i<(int)lex_n;i++){
        LexEntry *e=lex_list[S.lex_top+i];
        bool sel=(S.lex_top+i==S.lex_sel);
        attrset(sel?CA(CP_SEL):CA(CP_INK));
        move(y0+2+i,1); for(int x=1;x<w-1;x++) addch(' ');
        char line[600];
        snprintf(line,sizeof line,"%-20s — %s",e->word,e->def);
        char tmp[600]; clip_utf8(line,w-4,tmp,sizeof tmp);
        mvaddstr(y0+2+i,2,tmp);
    }
}
static void panel_ana(int y0,int h,int w){
    (void)w;
    char lines[40][160]; int n=0;
    AzStats st; az_stats(&S.word,&st);
    if(!st.total){
        attrset(CA(CP_DIM));
        mvaddstr(y0+1,2,"(no glyphs — go to the Text tab and press i to type some text)");
        return;
    }
    char tt[600]; clip_utf8(S.text,140,tt,sizeof tt);
    snprintf(lines[n++],160,"text: %.140s",tt);
    snprintf(lines[n++],160,"glyphs: %zu · language: %s · theme: %s",st.total,
             g_lang?"EN":"PT",THEMES[g_theme].name);
    lines[n++][0]=0;
    char b[128];
    bar(b,st.energy,20);
    snprintf(lines[n++],160,"energy density: %.3f [%.70s] %s",st.energy,b,
             energy_label(st.energy));
    bar(b,st.entropy/st.entropy_max,20);
    snprintf(lines[n++],160,"entropy: %.3f bits (%.1f%% of maximum) [%.70s]",
             st.entropy,100*st.entropy/st.entropy_max,b);
    lines[n++][0]=0;
    snprintf(lines[n++],160,"registers:");
    for(int r=0;r<5;r++){
        bar(b,st.total?(double)st.regs[r]/st.total:0,20);
        snprintf(lines[n++],160,"  %s %-22s [%.70s] %zu",REG_SHORT[r],REG_NAME[r],b,st.regs[r]);
    }
    lines[n++][0]=0;
    snprintf(lines[n++],160,"elements:");
    size_t mx=1; for(int e=0;e<N_ELEM;e++) if(st.cnt[e]>mx) mx=st.cnt[e];
    for(int e=0;e<N_ELEM;e++){
        bar(b,(double)st.cnt[e]/mx,20);
        snprintf(lines[n++],160,"  %-3s [%.70s] %zu",ELEMENTS[e].name,b,st.cnt[e]);
    }
    int maxtop=n-h; if(maxtop<0)maxtop=0;
    if(S.ana_top>maxtop)S.ana_top=maxtop;
    if(S.ana_top<0)S.ana_top=0;
    for(int i=0;i<h&&S.ana_top+i<n;i++){
        attrset(S.ana_top+i<2?CA(CP_ACC):CA(CP_INK));
        char tmp[600]; clip_utf8(lines[S.ana_top+i],w-2,tmp,sizeof tmp);
        mvaddstr(y0+i,1,tmp);
    }
}
static void panel_game(int y0,int h,int w){
    (void)w;
    if(!G.seed) game_init();
    attrset(CA(CP_ACC)|A_BOLD);
    mvaddstr(y0,1,"GAME · guess the glyph");
    attrset(CA(CP_DIM));
    mvprintw(y0,28,"correct %d · streak %d · record %d",G.score,G.streak,G.best);
    Art a; art_clear(&a,11,7); render_art(&a,G.q.el,G.q.reg);
    art_to_win(stdscr,y0+2,3,&a,G.q.reg);
    AzGlyph g={G.q.el,G.q.reg}; char gname[8]; glyph_name(&g,gname);
    attrset(CA(CP_INK)|A_BOLD);
    mvprintw(y0+2,18,"%s",quiz_prompt(&G.q));
    if(G.q.kind==QK_REG){ attrset(CA(CP_ACC)); mvprintw(y0+3,18,"glyph: %s",gname); }
    else if(G.q.kind==QK_ESS){ attrset(CA(CP_ACC)); mvprintw(y0+3,18,"\"%s\"",ELEMENTS[G.q.el].essence); }
    else if(G.q.kind==QK_IPA){ attrset(CA(CP_ACC)); mvprintw(y0+3,18,"/%s/",ELEMENTS[G.q.el].ipa); }
    for(int i=0;i<4;i++){
        bool right=(i==G.q.correct), picked=(i==G.chosen);
        attr_t at=CA(CP_INK);
        if(G.chosen>=0){ if(right) at=CA(CP_OK)|A_BOLD; else if(picked) at=CA(CP_ERR)|A_BOLD; }
        attrset(at);
        mvprintw(y0+5+i,18,"%d) %s",i+1,quiz_opt_name(&G.q,i));
    }
    attrset(CA(CP_DIM));
    if(G.chosen>=0&&h>10) mvaddstr(y0+10,18,G.fb);
    if(h>12) mvaddstr(y0+h-1,1,"1-4 or click answers · n next · r restart");
}
static const char *HELP_LINES[]={
 "ABAZITH ENGINE · TUI v" AZ_VERSION " — ncurses frontend",
 "for the Abazith system (abazith.com)",
 "",
 "The system: 24 sound elements, each with 5 registers",
 "(from physical A to energetic E), forming 120 glyphs.",
 "Each glyph is a syllable: the element sound plus the",
 "register vowel. Essences and phonetic reading are local",
 "heuristics; the official meanings are at abazith.com.",
 "",
 "GLOBAL NAVIGATION",
 "  1..7 / Tab / Shift-Tab   switch panel",
 "                           (in the Game panel, 1..4 answers)",
 "  L                        toggles PT / EN heuristic",
 "  T                        cycle color theme",
 "                           (amber/cyan/green/magenta/blue)",
 "  ?                        open this help",
 "                          mouse: tabs, glyphs, wheel and lexicon",
 "  q                        quit (saves if there are changes)",
 "",
 "TEXT PANEL (TRANSLATE)",
 "  i          edit the text (UTF-8; ← → Home End Delete)",
 "  ← / →      scroll the glyph strip",
 "  ↑ / ↓      scroll the table (PgUp/PgDn too)",
 "  e / v      export word SVG / synthesize WAV",
 "",
 "GRID PANEL",
 "  arrows     move the cursor across the 120 glyphs",
 "  Home/End   go to the first/last element",
 "  Enter      open glyph details",
 "  e          export the full grid as SVG",
 "",
 "WHEEL PANEL",
 "  ← / →      choose the element (24 sounds)",
 "  ↑ / ↓      choose the register (5 rings)",
 "  Enter      details · e export the wheel as SVG",
 "",
 "LEXICON PANEL",
 "  a / d      add / delete word",
 "  Enter      view word in glyphs",
 "  s / l      save / load .azlx (binary + CRC32)",
 "  PgUp/PgDn  scroll the list · Home/End go to start/end",
 "",
 "ANALYSIS PANEL",
 "  ↑ / ↓      scroll · uses the text from the Text panel",
 "",
 "GAME PANEL",
 "  1..4       answer the option",
 "  mouse      click an option (after answering, advances)",
 "  n          next question (after answering)",
 "  r          restart the score",
 "",
 "RUN MODES",
 "  ./abazith       TUI        ./abazith repl   text REPL",
 "  ./abazith help  help       ./abazith selftest  tests",
 "  env: ABAZITH_LEX=<file> · ABAZITH_LANG=pt|en",
 "       NO_COLOR=1 disables colors; autosave to ABAZITH_LEX",
 "",
 "ABOUT",
 "  F E R M I ∞ H A R T · contact@fermihart.com",
 "  github.com/fermihart · BSD-3-Clause license",
 "  Abazith system: Samuel Alderson and Matt Garrett (abazith.com).",
 "  Full credits: AUTHORS · non-official local implementation.",
};
static void panel_help(int y0,int h,int w){
    static char disp[256][240];
    int n=0, wrapw=w-4;
    if(wrapw<20) wrapw=20;
    int src=(int)(sizeof HELP_LINES/sizeof HELP_LINES[0]);
    for(int i=0;i<src&&n<255;i++){
        const char *l=HELP_LINES[i];
        if(!*l){ disp[n++][0]=0; continue; }
        char parts[4][160];
        int np=wrap_text(l,wrapw,parts,4);
        for(int j=0;j<np&&n<255;j++)
            snprintf(disp[n++],sizeof disp[0],"%.*s",(int)sizeof disp[0]-1,parts[j]);
    }
    int maxtop=n-h; if(maxtop<0)maxtop=0;
    if(S.help_top>maxtop)S.help_top=maxtop;
    if(S.help_top<0)S.help_top=0;
    for(int i=0;i<h&&S.help_top+i<n;i++){
        const char *l=disp[S.help_top+i];
        attrset(l[0]>='A'&&l[0]<='Z'&&l[1]>='A'?CA(CP_ACC)|A_BOLD:CA(CP_INK));
        mvaddstr(y0+i,1,l);
    }
}
static int g_tab_x[N_TABS], g_tab_w[N_TABS];
static void draw(void){
    erase();
    attrset(CA(CP_BAR));
    move(0,0); for(int x=0;x<COLS;x++) addch(' ');
    mvaddstr(0,1,"ABAZITH ENGINE · TUI v" AZ_VERSION);
    char right[128];
    snprintf(right,sizeof right,"%s · %zu words%s · theme %s",
             g_lang?"EN":"PT",g_lex.count,g_lex.dirty?" *":"",THEMES[g_theme].name);
    if(27+(int)strlen(right)<=COLS) mvaddstr(0,COLS-(int)strlen(right),right);
    static const char *tabs[N_TABS]={"1 Text","2 Grid","3 Wheel","4 Lexicon","5 Analysis","6 Game","7 Help"};
    memset(g_tab_w,0,sizeof g_tab_w);
    int x=1;
    for(int i=0;i<N_TABS;i++){
        int l=(int)strlen(tabs[i]);
        if(x+l+2>COLS) break;
        attrset(i==S.tab?CA(CP_TAB)|A_BOLD:CA(CP_DIM));
        mvprintw(1,x," %s ",tabs[i]);
        g_tab_x[i]=x; g_tab_w[i]=l+2;
        x+=l+2;
        if(i<N_TABS-1){ attrset(CA(CP_DIM)); mvaddch(1,x++,'|'); }
    }
    int y0=2,h=LINES-4,w=COLS;
    switch(S.tab){
    case TAB_TRANS: panel_trans(y0,h,w); break;
    case TAB_GRID:  panel_grid(y0,h,w);  break;
    case TAB_WHEEL: panel_wheel(y0,h,w); break;
    case TAB_LEX:   panel_lex(y0,h,w);   break;
    case TAB_ANA:   panel_ana(y0,h,w);   break;
    case TAB_GAME:  panel_game(y0,h,w);  break;
    case TAB_HELP:  panel_help(y0,h,w);  break;
    }
    attrset(S.msg_kind==2?CA(CP_ERR):S.msg_kind==1?CA(CP_OK):CA(CP_DIM));
    move(LINES-2,0); for(int i=0;i<COLS;i++) addch(' ');
    char tmp[600]; clip_utf8(S.msg,COLS-2,tmp,sizeof tmp);
    mvaddstr(LINES-2,1,tmp);
    static const char *keys[N_TABS]={
     "i edit · ←→ strip · ↑↓ table · e SVG · v WAV · T theme · mouse · q quit",
     "arrows move · Enter details · e grid.svg · T theme · mouse · q quit",
     "←→ element · ↑↓ register · Enter details · e wheel.svg · T theme · q quit",
     "a add · d delete · Enter view · s save · l load · T theme · q quit",
     "↑↓ scroll · analysis of the Text tab text · T theme · q quit",
     "1-4 or click · n next · r restart · T theme · q quit",
     "↑↓ scroll · T theme · mouse · Tab panels · q quit"};
    attrset(CA(CP_DIM));
    move(LINES-1,0); for(int i=0;i<COLS;i++) addch(' ');
    clip_utf8(keys[S.tab],COLS-2,tmp,sizeof tmp);
    mvaddstr(LINES-1,1,tmp);
    refresh();
}

/* ------------------------------------------------------------------ */
/* Keys per panel                                                      */
/* ------------------------------------------------------------------ */
static void key_trans(int c){
    if(c=='i'){
        if(edit_line(2,8,S.text,sizeof S.text,COLS-9)){
            reparse();
            msg(1,"%zu glyph(s) generated",S.word.n);
        }
        redrawwin(stdscr);
    }
    else if(c==KEY_LEFT){ if(S.strip_left>0) S.strip_left--; }
    else if(c==KEY_RIGHT) S.strip_left++;
    else if(c==KEY_UP){ if(S.dec_top>0) S.dec_top--; }
    else if(c==KEY_DOWN) S.dec_top++;
    else if(c==KEY_PPAGE){ S.dec_top-=5; if(S.dec_top<0) S.dec_top=0; }
    else if(c==KEY_NPAGE) S.dec_top+=5;
    else if(c=='e'){
        if(!S.word.n){ msg(2,"nothing to export"); return; }
        char path[256];
        if(prompt("SVG file:","word.svg",path,sizeof path)){
            char title[600]; snprintf(title,sizeof title,"ABAZITH · %s",S.text);
            if(svg_word_file(&S.word,path,title)==0) msg(1,"SVG exported: %s",path);
            else msg(2,"failed to write %s",path);
        }
        redrawwin(stdscr);
    }
    else if(c=='v'){
        if(!S.word.n){ msg(2,"nothing to synthesize"); return; }
        char path[256];
        if(prompt("WAV file:","sound.wav",path,sizeof path)){
            FVec out={0};
            for(size_t i=0;i<S.word.n;i++){
                if(S.word.v[i].el<0){
                    for(int k=0;k<(int)(0.08*FS);k++) fv_push(&out,0);
                    continue;
                }
                synth_glyph(&out,S.word.v[i].el,S.word.v[i].reg);
            }
            if(wav_write(path,&out)==0) msg(1,"WAV: %.2f s -> %s",(double)out.n/FS,path);
            else msg(2,"failed to write %s",path);
            free(out.v);
        }
        redrawwin(stdscr);
    }
}
static void key_grid(int c){
    if(c==KEY_LEFT){ if(S.grid_c>0) S.grid_c--; }
    else if(c==KEY_RIGHT){ if(S.grid_c<N_ELEM-1) S.grid_c++; }
    else if(c==KEY_UP){ if(S.grid_r>0) S.grid_r--; }
    else if(c==KEY_DOWN){ if(S.grid_r<4) S.grid_r++; }
    else if(c==KEY_HOME) S.grid_c=0;
    else if(c==KEY_END) S.grid_c=N_ELEM-1;
    else if(c=='\n'||c=='\r'||c==KEY_ENTER){
        popup_glyph(S.grid_c,GRID_ORDER[S.grid_r]);
        redrawwin(stdscr);
    }
    else if(c=='e'){
        char path[256];
        if(prompt("grid SVG file:","grid.svg",path,sizeof path)){
            if(svg_grid_file(path)==0) msg(1,"120-glyph grid -> %s",path);
            else msg(2,"failed to write %s",path);
        }
        redrawwin(stdscr);
    }
}
static void key_wheel(int c){
    if(c==KEY_LEFT)  S.wheel_el=(S.wheel_el+N_ELEM-1)%N_ELEM;
    else if(c==KEY_RIGHT) S.wheel_el=(S.wheel_el+1)%N_ELEM;
    else if(c==KEY_UP){ if(S.wheel_reg<4) S.wheel_reg++; }
    else if(c==KEY_DOWN){ if(S.wheel_reg>0) S.wheel_reg--; }
    else if(c=='\n'||c=='\r'||c==KEY_ENTER){
        popup_glyph(S.wheel_el,S.wheel_reg);
        redrawwin(stdscr);
    }
    else if(c=='e'){
        char path[256];
        if(prompt("wheel SVG file:","wheel.svg",path,sizeof path)){
            if(svg_wheel_file(path)==0) msg(1,"wheel of 24 sounds -> %s",path);
            else msg(2,"failed to write %s",path);
        }
        redrawwin(stdscr);
    }
}
static void key_lex(int c){
    if(c==KEY_UP){ if(S.lex_sel>0) S.lex_sel--; }
    else if(c==KEY_DOWN) S.lex_sel++;
    else if(c==KEY_PPAGE){ S.lex_sel-=10; if(S.lex_sel<0) S.lex_sel=0; }
    else if(c==KEY_NPAGE) S.lex_sel+=10;
    else if(c==KEY_HOME) S.lex_sel=0;
    else if(c==KEY_END) S.lex_sel=(int)lex_n-1;
    else if(c=='a'){
        char word[128]={0},def[256]={0};
        if(prompt("new word:","",word,sizeof word)&&word[0]){
            if(prompt("definition:","",def,sizeof def)){
                if(!def[0]) snprintf(def,sizeof def,"(no definition)");
                lex_put(&g_lex,word,def);
                msg(1,"word created: %s",word);
                lex_snapshot();
                for(size_t i=0;i<lex_n;i++)
                    if(!strcmp(lex_list[i]->word,word)){ S.lex_sel=(int)i; break; }
            }
        }
        redrawwin(stdscr);
    }
    else if(c=='d'){
        lex_snapshot();
        if(!lex_n){ msg(2,"empty lexicon"); return; }
        LexEntry *e=lex_list[S.lex_sel];
        char w[128]; snprintf(w,sizeof w,"%s",e->word);
        msg(0,"delete '%s'? (y/n)",w);
        draw();
        timeout(-1);
        int k; do{ k=getch(); }while(k==ERR&&!g_quit);
        timeout(200);
        if(k=='y'||k=='Y'){ lex_del(&g_lex,w); msg(1,"removed: %s",w); }
        else msg(0,"deletion cancelled");
    }
    else if(c=='s'){
        char path[256];
        if(prompt("save to:",g_lex_path,path,sizeof path)){
            if(lex_save(&g_lex,path)==0){
                snprintf(g_lex_path,sizeof g_lex_path,"%s",path);
                msg(1,"lexicon saved (%zu words): %s",g_lex.count,path);
            }
            else msg(2,"failed to save");
        }
        redrawwin(stdscr);
    }
    else if(c=='l'){
        char path[256];
        if(prompt("load from:",g_lex_path,path,sizeof path)){
            long r=lex_load(&g_lex,path);
            if(r>=0){ msg(1,"%ld word(s) loaded",r); S.lex_sel=0; S.lex_top=0; }
            else msg(2,"failed to load (code %ld)",r);
        }
        redrawwin(stdscr);
    }
    else if(c=='\n'||c=='\r'||c==KEY_ENTER){
        lex_snapshot();
        if(lex_n){ popup_word(lex_list[S.lex_sel]); redrawwin(stdscr); }
    }
}
static void key_ana(int c){
    if(c==KEY_UP){ if(S.ana_top>0) S.ana_top--; }
    else if(c==KEY_DOWN) S.ana_top++;
    else if(c==KEY_PPAGE){ S.ana_top-=10; if(S.ana_top<0) S.ana_top=0; }
    else if(c==KEY_NPAGE) S.ana_top+=10;
    else if(c==KEY_HOME) S.ana_top=0;
}
static void key_game(int c){
    if(c>='1'&&c<='4'){ game_answer(c-'1'); return; }
    if(c=='n'||c=='\n'||c=='\r'||c==KEY_ENTER){ if(G.chosen>=0) game_new(); return; }
    if(c=='r'){ G.score=0; G.streak=0; G.best=0; game_new(); }
}
static void key_help(int c){
    if(c==KEY_UP){ if(S.help_top>0) S.help_top--; }
    else if(c==KEY_DOWN) S.help_top++;
    else if(c==KEY_PPAGE){ S.help_top-=10; if(S.help_top<0) S.help_top=0; }
    else if(c==KEY_NPAGE) S.help_top+=10;
    else if(c==KEY_HOME) S.help_top=0;
}

/* ------------------------------------------------------------------ */
/* Mouse                                                               */
/* ------------------------------------------------------------------ */
static void scroll_panel(int dir){
    switch(S.tab){
    case TAB_TRANS: S.dec_top+=dir*3; if(S.dec_top<0) S.dec_top=0; break;
    case TAB_GRID:  S.grid_r+=dir;     if(S.grid_r<0) S.grid_r=0; if(S.grid_r>4) S.grid_r=4; break;
    case TAB_WHEEL: S.wheel_reg+=dir;  if(S.wheel_reg<0) S.wheel_reg=0; if(S.wheel_reg>4) S.wheel_reg=4; break;
    case TAB_LEX:   S.lex_sel+=dir;    if(S.lex_sel<0) S.lex_sel=0; break;
    case TAB_ANA:   S.ana_top+=dir*3;  if(S.ana_top<0) S.ana_top=0; break;
    case TAB_HELP:  S.help_top+=dir*3; if(S.help_top<0) S.help_top=0; break;
    }
}
static void handle_mouse(void){
    MEVENT ev;
    if(getmouse(&ev)!=OK) return;
#ifdef BUTTON4_PRESSED
    if(ev.bstate&BUTTON4_PRESSED){ scroll_panel(-1); return; }
#endif
#ifdef BUTTON5_PRESSED
    if(ev.bstate&BUTTON5_PRESSED){ scroll_panel(1); return; }
#endif
    bool clicked=(ev.bstate&BUTTON1_CLICKED)!=0;
    bool dbl=(ev.bstate&BUTTON1_DOUBLE_CLICKED)!=0;
    if(!clicked&&!dbl) return;
    int my=ev.y,mx=ev.x;
    if(my==1){
        for(int i=0;i<N_TABS;i++)
            if(g_tab_w[i]>0&&mx>=g_tab_x[i]&&mx<g_tab_x[i]+g_tab_w[i]){
                S.tab=i; return;
            }
        return;
    }
    if(S.tab==TAB_TRANS){
        if(my>=4&&my<=12&&mx>=1){
            int cell=13, vis=COLS/cell; if(vis<1) vis=1;
            int i=(mx-1)/cell;
            size_t idx=(size_t)S.strip_left+i;
            if(i>=0&&i<vis&&idx<S.word.n&&S.word.v[idx].el>=0)
                popup_glyph(S.word.v[idx].el,S.word.v[idx].reg);
        }
        return;
    }
    if(S.tab==TAB_GRID){
        int y0=2,h=LINES-4,w=COLS;
        const int cw=9,ch=7,left=3;
        int cols_vis=(w-left)/cw; if(cols_vis<1) cols_vis=1;
        int rows_vis=(h-2)/ch;   if(rows_vis<1) rows_vis=1;
        int ci=(mx-left)/cw, ri=(my-(y0+1))/ch;
        if(mx<left||my<y0+1||ci<0||ci>=cols_vis||ri<0||ri>=rows_vis) return;
        int c=S.grid_left+ci, r=S.grid_top+ri;
        if(c<0||c>=N_ELEM||r<0||r>=5) return;
        bool same=(S.grid_c==c&&S.grid_r==r);
        S.grid_c=c; S.grid_r=r;
        if(dbl||same) popup_glyph(S.grid_c,GRID_ORDER[S.grid_r]);
        return;
    }
    if(S.tab==TAB_WHEEL){
        int y0=2,h=LINES-4,w=COLS;
        int ix=w-26;
        if(ix<20) ix=20;
        int vw=ix-1, vh=h;
        if(mx<0||mx>=vw||my<y0||my>=y0+vh) return;
        wheel_geometry(vw,vh);
        int lx=mx, ly=my-y0;
        double best=1e18; int be=-1,br=0;
        for(int i=0;i<N_ELEM;i++) for(int r=0;r<5;r++){
            int px,py; wheel_screen(i,r,&px,&py);
            double d=(double)(px-lx)*(px-lx)+(double)(py-ly)*(py-ly);
            if(d<best){ best=d; be=i; br=r; }
        }
        if(be>=0){
            bool same=(S.wheel_el==be&&S.wheel_reg==br);
            S.wheel_el=be; S.wheel_reg=br;
            msg(1,"wheel: %s · %s",ELEMENTS[be].name,REG_NAME[br]);
            if(dbl||same) popup_glyph(S.wheel_el,S.wheel_reg);
        }
        return;
    }
    if(S.tab==TAB_GAME){
        int y0=2;
        int row=my-(y0+5);
        if(mx>=17&&row>=0&&row<4){
            if(G.chosen>=0) game_new();   /* already answered: click advances */
            else game_answer(row);
        } else if(G.chosen>=0&&my>=y0+10&&my<=y0+11){
            game_new();
        }
        return;
    }
    if(S.tab==TAB_LEX){
        int y0=2,h=LINES-4;
        lex_snapshot();
        if(my>=y0+2&&my<y0+h){
            int idx=S.lex_top+(my-(y0+2));
            if(idx>=0&&idx<(int)lex_n){
                bool same=(S.lex_sel==idx);
                S.lex_sel=idx;
                if(dbl||same) popup_word(lex_list[idx]);
            }
        }
        return;
    }
}

/* ------------------------------------------------------------------ */
/* `day` command: uses the character rasterizer (defined above).       */
/* ------------------------------------------------------------------ */
static int cmd_day(int argc,char **argv){
    int y,m,d; day_today(&y,&m,&d);
    if(argc>1){
        const char *s=argv[1]; bool ok=strlen(s)==8;
        for(int i=0;i<8&&ok;i++) if(!isdigit((unsigned char)s[i])) ok=false;
        if(!ok){ printf("usage: day [YYYYMMDD]\n"); return 1; }
        y=(s[0]-'0')*1000+(s[1]-'0')*100+(s[2]-'0')*10+(s[3]-'0');
        m=(s[4]-'0')*10+(s[5]-'0');
        d=(s[6]-'0')*10+(s[7]-'0');
    }
    day_from_date(y,m,d);
    int el=day_el,reg=day_reg;
    const Element *e=&ELEMENTS[el];
    AzGlyph g={el,reg}; char nm[8]; glyph_name(&g,nm);
    printf("  ABAZITH · element of the day %04d-%02d-%02d\n",y,m,d);
    Art a; art_clear(&a,11,7); render_art(&a,el,reg);
    for(int r=0;r<a.h;r++){
        printf("  ");
        for(int c=0;c<a.w;c++)
            fputs(a.v[r][c]==1?"██":a.v[r][c]==2?"░░":"  ",stdout);
        putchar('\n');
    }
    printf("  %s · %s · glyph %s\n",e->name,REG_NAME[reg],nm);
    printf("  /%s/ · %s %s\n",e->ipa,MANNER_NAME[e->manner],e->voiced?"voiced":"voiceless");
    printf("  essence: %s\n",e->essence);
    printf("  forms:");
    for(int r=0;r<5;r++){ AzGlyph gg={el,r}; char n2[8]; glyph_name(&gg,n2); printf(" %s",n2); }
    printf("\n");
    return 0;
}

/* ------------------------------------------------------------------ */
/* TUI main loop                                                       */
/* ------------------------------------------------------------------ */
static int tui_run(void){
    if(!isatty(STDIN_FILENO)||!isatty(STDOUT_FILENO)){
        fprintf(stderr,"the TUI needs an interactive terminal (use ./abazith repl)\n");
        return 1;
    }
    g_quit=0;
    day_refresh();
    setlocale(LC_ALL,"");
    ESCDELAY=25;
    long lr=g_lex_load_rc;   /* load done in main; -1 if the file did not exist */
    snprintf(S.text,sizeof S.text,"abazith");
    reparse();
    S.wheel_el=EL_R; S.wheel_reg=REG_E;
    unsetenv("LINES"); unsetenv("COLUMNS");  /* use the real terminal size */
    initscr();
    cbreak(); noecho(); keypad(stdscr,TRUE); curs_set(0);
    g_color=has_colors()&&getenv("NO_COLOR")==NULL;
    if(g_color){
        if(start_color()==ERR) g_color=false;
        else {
            g_default_bg=(use_default_colors()==OK);
            apply_theme(g_theme);
        }
    }
    mmask_t mouse_mask=BUTTON1_CLICKED|BUTTON1_DOUBLE_CLICKED;
#ifdef BUTTON4_PRESSED
    mouse_mask|=BUTTON4_PRESSED;
#endif
#ifdef BUTTON5_PRESSED
    mouse_mask|=BUTTON5_PRESSED;
#endif
    mousemask(mouse_mask,NULL);
    mouseinterval(200);
    signal(SIGINT,on_sig);
    timeout(200);
    if(lr==-1) msg(0,"welcome · element of the day: %s %s · 1..7 navigates · i edits · T theme · mouse · q quits",
                   ELEMENTS[day_el].name,REG_SHORT[day_reg]);
    else if(lr>=0) msg(1,"lexicon loaded: %ld word(s) from %s",lr,g_lex_path);
    else msg(2,"warning: failed to load %s (code %ld) — file preserved",
             g_lex_path,lr);
    for(;;){
        if(g_quit) break;
        if(LINES<18||COLS<64){
            erase();
            attrset(CA(CP_ERR));
            mvprintw(LINES/2,2,"terminal too small (%dx%d) — minimum 64x18 · q quits",COLS,LINES);
            refresh();
            int c=getch();
            if(c=='q'||g_quit) break;
            if(c==KEY_RESIZE) clear();
            continue;
        }
        draw();
        int c;
        do{ c=getch(); }while(c==ERR&&!g_quit);
        if(g_quit) break;
        if(c==KEY_RESIZE){ clear(); continue; }
        if(c==KEY_MOUSE){ handle_mouse(); continue; }
        if(c=='q') break;
        if(S.tab==TAB_GAME&&c>='1'&&c<='4'){ key_game(c); continue; }
        if(c>='1'&&c<='7'){ S.tab=c-'1'; continue; }
        if(c=='?'){ S.tab=TAB_HELP; continue; }
        if(c=='\t'){ S.tab=(S.tab+1)%N_TABS; continue; }
        if(c==KEY_BTAB){ S.tab=(S.tab+N_TABS-1)%N_TABS; continue; }
        if(c=='L'){ g_lang^=1; reparse(); msg(1,"heuristic: %s",g_lang?"EN (English)":"PT (Portuguese)"); continue; }
        if(c=='T'){
            if(!g_color) msg(2,"terminal without colors");
            else { g_theme=(g_theme+1)%N_THEMES; apply_theme(g_theme); msg(1,"theme: %s",THEMES[g_theme].name); }
            continue;
        }
        switch(S.tab){
        case TAB_TRANS: key_trans(c); break;
        case TAB_GRID:  key_grid(c);  break;
        case TAB_WHEEL: key_wheel(c); break;
        case TAB_LEX:   key_lex(c);   break;
        case TAB_ANA:   key_ana(c);   break;
        case TAB_GAME:  key_game(c);  break;
        case TAB_HELP:  key_help(c);  break;
        }
    }
    endwin();
    int rc=0;
    if(g_lex.dirty){
        if(lex_save(&g_lex,g_lex_path)==0)
            printf("lexicon saved to %s (%zu words)\n",g_lex_path,g_lex.count);
        else { fprintf(stderr,"failed to save %s\n",g_lex_path); rc=1; }
    }
    free(lex_list); lex_list=NULL; lex_n=lex_cap=0;
    aw_free(&S.word);
    printf("until the next radiation.\n");
    return rc;
}

/* ------------------------------------------------------------------ */
/* 12. Entry: TUI by default; REPL/CLI depending on arguments          */
/* ------------------------------------------------------------------ */
int main(int argc,char **argv){
    const char *env=getenv("ABAZITH_LEX");
    if(env&&*env) snprintf(g_lex_path,sizeof g_lex_path,"%s",env);
    const char *lang=getenv("ABAZITH_LANG");
    if(lang&&*lang){
        if(!strcmp(lang,"en")||!strcmp(lang,"EN")) g_lang=1;
        else if(!strcmp(lang,"pt")||!strcmp(lang,"PT")) g_lang=0;
    }
    crc_init(); lex_init(&g_lex,64);

    bool tui_mode=(argc==1)
        ? (isatty(STDIN_FILENO)&&isatty(STDOUT_FILENO))
        : !strcmp(argv[1],"tui");
    bool repl_mode=(argc==1)? !tui_mode : !strcmp(argv[1],"repl");
    /* an explicit 'load' controls its own loading: it makes no sense to
       import the default lexicon and then merge the requested file into it. */
    bool skip_autoload=(argc>1&&!strcmp(argv[1],"load"));

    g_lex_load_rc=skip_autoload ? -1 : lex_load(&g_lex,g_lex_path);
    if(!skip_autoload&&g_lex_load_rc<-1&&!tui_mode)
        fprintf(stderr,"warning: failed to load %s (code %ld) — file preserved\n",
                g_lex_path,g_lex_load_rc);

    int rc=0;
    if(argc==1){
        if(tui_mode) rc=tui_run();
        else rc=repl_loop();       /* piped input: text mode */
    } else {
        rc=dispatch(argc-1,argv+1);
        if(rc==99) rc=0;
    }

    /* CLI and REPL persist here; the TUI saves inside tui_run(),
       after endwin(), so it can show messages in the terminal. */
    if(!tui_mode&&g_lex.dirty){
        if(lex_save(&g_lex,g_lex_path)==0)
            printf("lexicon saved to %s (%zu words)\n",g_lex_path,g_lex.count);
        else {
            fprintf(stderr,"failed to save %s\n",g_lex_path);
            if(!rc) rc=1;
        }
    }
    if(repl_mode) printf("until the next radiation.\n");

    lex_free(&g_lex);
    return rc;
}
