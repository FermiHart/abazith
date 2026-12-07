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
   ABAZITH ENGINE  ·  abazith.c  ·  v3.0 (CLI + TUI unificados)
   ---------------------------------------------------------------------
   Implementação NÃO OFICIAL, em C11 puro (sem dependências externas
   além de ncurses para a interface), do sistema Abazith
   (https://abazith.com/), criado por Samuel Alderson e Matt Garrett:
   24 elementos sonoros x 5 registros = 120 glifos.

   Este arquivo único contém TODOS os subsistemas:
     · Modelo do sistema  : elementos, registros, glifos, sílabas
     · Motor G2P          : texto latino -> sequência de glifos (PT/EN)
     · Renderizador SVG   : glifos procedurais, palavra, grade e roda
     · Playground HTML    : roda/grade clicáveis, áudio WebAudio e quiz
     · Sintetizador DSP   : síntese por formantes/biquad -> arquivo WAV
     · Léxico persistente : hash table aberta + FNV-1a + CRC32 + arquivo
     · Analisador         : histograma, densidade energética, entropia
     · Jogo e descoberta  : quiz determinístico + elemento do dia
     · CLI / REPL         : despacho por tabela de ponteiros de função
     · Autoteste          : bateria de verificações internas
     · TUI ncurses        : sete painéis, arte de terminal, editor UTF-8,
                            popups, roda polar, mouse, exportação e léxico

   Modos de uso:
     ./abazith                 abre a TUI (interface ncurses)
     ./abazith tui             abre a TUI explicitamente
     ./abazith repl            abre o REPL de texto
     ./abazith <comando> ...   executa um comando e sai
     ./abazith help            lista os comandos

   Compilar (requer ncursesw):
     make                      (ou o comando abaixo)
     gcc -O2 -std=c11 -Wall -Wextra -o abazith abazith.c -lncursesw -lm
   Debian/Ubuntu: sudo apt install libncurses-dev
   Fedora:        sudo dnf install ncurses-devel
   A TUI usa UTF-8; rode num terminal com locale UTF-8.

   AVISO: as regras de transliteração, os desenhos dos glifos e as
   "essências" dos elementos são HEURÍSTICAS LOCAIS de demonstração.
   Os significados e glifos oficiais estão no Grid/Roda de abazith.com.

   Implementação local: F E R M I ∞ H A R T · contact@fermihart.com
   github.com/fermihart · Licença BSD-3-Clause (texto completo acima e
   no arquivo LICENSE).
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
/* 0. Utilidades básicas                                               */
/* ------------------------------------------------------------------ */
static void die(const char *msg){ fprintf(stderr,"erro fatal: %s\n",msg); exit(1); }
static void *xmalloc(size_t n){ void *p=malloc(n?n:1); if(!p) die("sem memoria"); return p; }
static void *xcalloc(size_t n,size_t s){ void *p=calloc(n?n:1,s?s:1); if(!p) die("sem memoria"); return p; }
static void *xrealloc(void *p,size_t n){ void *q=realloc(p,n?n:1); if(!q) die("sem memoria"); return q; }
static char *xstrdup(const char *s){ size_t n=strlen(s)+1; char *p=xmalloc(n); memcpy(p,s,n); return p; }

/* Vetor dinâmico de bytes (serialização / montagem de buffers) */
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

/* CRC32 (polinômio refletido 0xEDB88320) */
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

/* Dobramento UTF-8 -> ASCII maiúsculo (acentos latinos comuns).
   Nota: ç/Ç viram "SS" (e não "S") para que o pipeline distinga
   "CAÇA" de "CASA" antes da regra S intervocálico -> Z.            */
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
        } else if(*s>=0x80){ s++; }        /* outro UTF-8: ignora */
        else { s++; }                       /* pontuação: ignora */
    }
    dst[o]=0;
    /* compacta espaços */
    size_t r=0,w=0; bool sp=false;
    while(dst[r]){ if(dst[r]==' '){ if(!sp&&w) dst[w++]=' '; sp=true; }
                   else { dst[w++]=dst[r]; sp=false; } r++; }
    if(w&&dst[w-1]==' ') w--;
    dst[w]=0;
}

/* ------------------------------------------------------------------ */
/* 1. Modelo do sistema Abazith                                        */
/* ------------------------------------------------------------------ */
enum { M_VOGAL, M_PLOSIVA, M_FRICATIVA, M_AFRIC, M_NASAL, M_APROX };
enum { FAM_VOGAL, FAM_PLOSIVA, FAM_FRICATIVA, FAM_SONORANTE };
enum { REG_A=0, REG_U=1, REG_GERAL=2, REG_I=3, REG_E=4 };
enum { EL_AE=0,EL_B,EL_G,EL_D,EL_I,EL_Z,EL_V,EL_L,EL_R,EL_H,EL_T,EL_J,
       EL_Y,EL_K,EL_W,EL_M,EL_N,EL_S,EL_O,EL_F,EL_P,EL_CH,EL_SH,EL_TH,
       N_ELEM=24 };

typedef struct {
    const char *name;    /* nome do elemento na roda        */
    const char *ipa;     /* valor fonético aproximado       */
    int manner;          /* modo de articulação             */
    int family;          /* família geométrica do glifo     */
    int voiced;          /* sonoro?                         */
    int sides;           /* lados/pontas/ciclos/aneis       */
    double hp;           /* coef. passa-alta p/ fricativas  */
    const char *essence; /* resumo interpretativo LOCAL     */
} Element;

/* Ordem da roda (abazith.com): AE B G D I Z V L R H T J Y K W M N S O F P CH SH TH */
static const Element ELEMENTS[N_ELEM]={
 {"AE","ae",M_VOGAL,FAM_VOGAL,1,2,0.0,"abertura primordial, o sopro que inicia"},
 {"B","b",M_PLOSIVA,FAM_PLOSIVA,1,4,0.0,"fechamento e liberação, corpo que nasce"},
 {"G","g",M_PLOSIVA,FAM_PLOSIVA,1,5,0.0,"impacto gutural, massa que se move"},
 {"D","d",M_PLOSIVA,FAM_PLOSIVA,1,4,0.0,"delimitação, o corte que dá forma"},
 {"I","i",M_VOGAL,FAM_VOGAL,1,1,0.0,"intensidade, o ponto que se afirma"},
 {"Z","z",M_FRICATIVA,FAM_FRICATIVA,1,5,0.93,"vibração contínua, zumbido que permeia"},
 {"V","v",M_FRICATIVA,FAM_FRICATIVA,1,4,0.86,"veiculação, fluxo que atravessa"},
 {"L","l",M_APROX,FAM_SONORANTE,1,3,0.0,"superfície onde a radiação chega (lição R)"},
 {"R","r",M_APROX,FAM_SONORANTE,1,4,0.0,"fonte e radiação: sair, circular, voltar (oficial)"},
 {"H","h",M_FRICATIVA,FAM_FRICATIVA,0,3,0.55,"sopro livre, espaço entre as coisas"},
 {"T","t",M_PLOSIVA,FAM_PLOSIVA,0,3,0.0,"tensão, o toque que separa"},
 {"J","j",M_AFRIC,FAM_FRICATIVA,1,4,0.82,"junção, salto entre estados"},
 {"Y","y",M_APROX,FAM_SONORANTE,1,3,0.0,"passagem, ponte que liga"},
 {"K","k",M_PLOSIVA,FAM_PLOSIVA,0,4,0.0,"corte seco, estrutura que sustenta"},
 {"W","w",M_APROX,FAM_SONORANTE,1,6,0.0,"onda, envolvimento que abraça"},
 {"M","m",M_NASAL,FAM_SONORANTE,1,5,0.0,"massa interna, o que nutre por dentro"},
 {"N","n",M_NASAL,FAM_SONORANTE,1,6,0.0,"continuidade interna, fio que segue"},
 {"S","s",M_FRICATIVA,FAM_FRICATIVA,0,6,0.96,"espraiamento sutil, o que se difunde"},
 {"O","o",M_VOGAL,FAM_VOGAL,1,3,0.0,"totalidade: físico e energético juntos (lição R)"},
 {"F","f",M_FRICATIVA,FAM_FRICATIVA,0,4,0.88,"fricção suave, difusão na borda"},
 {"P","p",M_PLOSIVA,FAM_PLOSIVA,0,5,0.0,"pulso, projeção que parte"},
 {"CH","tsh",M_AFRIC,FAM_FRICATIVA,0,3,0.82,"ruptura cheia, eclosão"},
 {"SH","sh",M_FRICATIVA,FAM_FRICATIVA,0,5,0.82,"espraiamento sereno, campo que acalma"},
 {"TH","th",M_FRICATIVA,FAM_FRICATIVA,0,4,0.92,"limiar, travessia entre dentro e fora"},
};

static const char *REG_NAME[5]={
 "Físico","Físico velado","Geral","Energético encarnado","Energético"};
static const char REG_VOWEL[5]={'A','U',0,'I','E'};
static const char *REG_SHORT[5]={"A","U","·","I","E"};

typedef struct { int el; int reg; } AzGlyph;      /* el=-1: separador */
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
/* Leitura fonética aproximada: IPA do elemento + vogal do registro.
   Ex.: [KA] [SA] -> "ka sa"; [THU] -> "thu"; [II] -> "i".          */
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
/* 2. Motor G2P (grafema -> glifo). Heurística local, PT e EN.         */
/*    Regra central: vogal após consoante vira o REGISTRO da consoante */
/*    (cada glifo = uma sílaba). Consoante + O = consoante fechada +   */
/*    glifo O, como no RO oficial. Sem vogal -> registro Geral.        */
/*    v3: mais regras contextuais (ver az_parse) para PT e EN.         */
/* ------------------------------------------------------------------ */
static int g_lang=0; /* 0=PT, 1=EN */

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
        /* --- dígrafos / trígrafos --- */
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
        /* --- vogais --- */
        if(is_vowel(c)){
            /* E final mudo (magic E) no inglês: MAKE -> [MA][K];
               mas THE/BE/HE mantêm o E (nenhuma vogal antes).          */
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
                case 'U': aw_push(w,EL_W,REG_U); break; /* aproximação local */
                }
            }
            i++; continue;
        }
        /* --- consoantes simples --- */
        {
            char prev=i?s[i-1]:' ';
            char next=(i+1<L)?s[i+1]:' ';
            int el=single_cons(c,next);
            if(el<0){ i++; continue; }
            if(!g_lang&&c=='S'&&is_vowel(prev)&&is_vowel(next)) el=EL_Z; /* CASA */
            if(c=='X'){
                if(g_lang){ /* inglês: X = /ks/ */
                    if(pend>=0){ aw_push(w,pend,REG_GERAL); pend=-1; }
                    aw_push(w,EL_K,REG_GERAL); pend=EL_S;
                    i++; continue;
                }
                if(!is_vowel(next)) el=EL_S;                       /* texto  */
                else if(prev=='E'&&(i==1||s[i-2]==' ')) el=EL_Z;  /* exame  */
                /* senão SH: xícara, abacaxi */
            }
            if(pend>=0){ aw_push(w,pend,REG_GERAL); pend=-1; }
            pend=el;
            i++;
        }
    }
    if(pend>=0) aw_push(w,pend,REG_GERAL);
    while(w->n&&w->v[w->n-1].el<0) w->n--; /* apara separador final */
}
static void az_from_text(const char *text,AzWord *w){
    char *fold=xmalloc(strlen(text)*3+8);
    fold_utf8(text,fold,strlen(text)*3+8);
    az_parse(fold,w);
    free(fold);
}

/* ------------------------------------------------------------------ */
/* 3. Renderizador SVG procedural                                      */
/*    Geometria do elemento R (lição oficial) como cânone da família   */
/*    sonorante: A=losango sólido, U=estrela côncava, Geral=inscrito   */
/*    no círculo, I=estrela+ponto central, E=estrela longa e fina.     */
/*    As demais famílias recebem transformações análogas.              */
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
static void svg_polygon(FILE *f,double cx,double cy,double r,int n,double sw,const char *col){
    fprintf(f,"<path d='");
    for(int k=0;k<n;k++){
        double a=-PI/2+2*PI*k/n;
        fprintf(f,"%c%.2f %.2f",k?'L':'M',cx+r*cos(a),cy+r*sin(a));
    }
    fprintf(f,"Z' fill='none' stroke='%s' stroke-width='%.2f' stroke-linejoin='round'/>\n",col,sw);
}
static void svg_star(FILE *f,double cx,double cy,double r,int n,double inner,double sw,const char *col){
    fprintf(f,"<path d='");
    for(int k=0;k<n;k++){
        double a0=-PI/2+2*PI*k/n, am=a0+PI/n, a1=-PI/2+2*PI*(k+1)/n;
        if(!k) fprintf(f,"M%.2f %.2f",cx+r*cos(a0),cy+r*sin(a0));
        fprintf(f,"Q%.2f %.2f %.2f %.2f",cx+r*inner*cos(am),cy+r*inner*sin(am),
                cx+r*cos(a1),cy+r*sin(a1));
    }
    fprintf(f,"' fill='none' stroke='%s' stroke-width='%.2f' stroke-linejoin='round'/>\n",col,sw);
}
static void svg_wave(FILE *f,double cx,double cy,double r,int cycles,int square,double amp,double sw,const char *col){
    fprintf(f,"<path d='");
    const int N=72;
    for(int k=0;k<=N;k++){
        double t=(double)k/N, x=cx-r+2*r*t;
        double s=sin(2*PI*cycles*t);
        double y=cy+amp*(square?(s>=0?-1.0:1.0):s);
        fprintf(f,"%c%.2f %.2f",k?'L':'M',x,y);
    }
    fprintf(f,"' fill='none' stroke='%s' stroke-width='%.2f' stroke-linecap='round'/>\n",col,sw);
}
static void draw_glyph(FILE *f,int el,int reg,double cx,double cy,double r){
    const Element *e=&ELEMENTS[el];
    double sw=r/11.0;
    if(reg==REG_E) sw*=0.55;
    if(reg==REG_A) sw*=1.25;
    const char *ink=(reg==REG_E)?COL_ACC:COL_INK;
    switch(e->family){
    case FAM_PLOSIVA:
    case FAM_SONORANTE:
        switch(reg){
        case REG_A:     svg_polygon(f,cx,cy,r,e->sides,sw,ink); break;
        case REG_U:     svg_star(f,cx,cy,r,e->sides,0.45,sw,ink); break;
        case REG_GERAL: svg_circle(f,cx,cy,r*1.06,sw*0.8,COL_DIM,NULL);
                        svg_polygon(f,cx,cy,r,e->sides,sw,ink); break;
        case REG_I:     svg_star(f,cx,cy,r,e->sides,0.35,sw,ink);
                        svg_dot(f,cx,cy,r*0.13,ink); break;
        case REG_E:     svg_star(f,cx,cy,r*1.12,e->sides,0.22,sw,ink); break;
        }
        break;
    case FAM_FRICATIVA:
        switch(reg){
        case REG_A:     svg_wave(f,cx,cy,r,e->sides,1,r*0.45,sw,ink); break;
        case REG_U:     svg_wave(f,cx,cy,r,e->sides,0,r*0.62,sw,ink); break;
        case REG_GERAL: svg_circle(f,cx,cy,r*1.12,sw*0.8,COL_DIM,NULL);
                        svg_wave(f,cx,cy,r*0.85,e->sides,0,r*0.5,sw,ink); break;
        case REG_I:     svg_wave(f,cx,cy,r,e->sides,0,r*0.62,sw,ink);
                        svg_dot(f,cx,cy,r*0.13,ink); break;
        case REG_E:     svg_wave(f,cx,cy,r*1.1,e->sides,0,r*0.95,sw,ink); break;
        }
        break;
    case FAM_VOGAL:
        for(int k=1;k<=e->sides;k++)
            svg_circle(f,cx,cy,r*k/e->sides,sw,ink,reg==REG_U?"4 3":NULL);
        if(reg==REG_GERAL) svg_circle(f,cx,cy,r*1.15,sw*0.8,COL_DIM,NULL);
        if(reg==REG_I)     svg_dot(f,cx,cy,r*0.13,ink);
        if(reg==REG_A)     svg_dot(f,cx,cy,r*0.22,ink);
        if(reg==REG_E)
            for(int k=0;k<8;k++){
                double a=2*PI*k/8;
                fprintf(f,"<line x1='%.2f' y1='%.2f' x2='%.2f' y2='%.2f' "
                          "stroke='%s' stroke-width='%.2f'/>\n",
                        cx+r*1.05*cos(a),cy+r*1.05*sin(a),
                        cx+r*1.30*cos(a),cy+r*1.30*sin(a),ink,sw);
            }
        break;
    }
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
    svg_text(f,W/2.0,22,14,COL_DIM,"ABAZITH · 24 elementos x 5 registros = 120 glifos (glifos procedurais locais)");
    for(int c=0;c<N_ELEM;c++)
        svg_text(f,left+c*cell+cell/2.0,top-10,12,COL_ACC,ELEMENTS[c].name);
    for(int r=0;r<5;r++){
        int reg=order[r];
        svg_text(f,left/2.0,top+r*cell+cell/2.0+4,13,COL_DIM,REG_SHORT[reg]);
        for(int c=0;c<N_ELEM;c++)
            draw_glyph(f,c,reg,left+c*cell+cell/2.0,top+r*cell+cell/2.0,23);
    }
    svg_text(f,W/2.0,H-14,11,COL_DIM,"E = energético (topo) · A = físico (base) · · = geral");
    svg_close(f); fclose(f); return 0;
}
static int svg_wheel_file(const char *path){
    FILE *f=fopen(path,"w"); if(!f) return -1;
    const int S=960; const double C=S/2.0;
    const double ring[5]={150,205,260,315,372}; /* A U Geral I E */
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
    svg_text(f,C,C+16,10,COL_DIM,"a roda dos 24 sons");
    svg_close(f); fclose(f); return 0;
}

/* ------------------------------------------------------------------ */
/* 4. Playground HTML autocontido                                     */
/*     Gera um único .html sem dependências externas: a roda e a grade */
/*     são os mesmos glifos procedurais do motor C (via <symbol>), e a */
/*     interação (áudio, montar palavras, quiz) roda em JS embutido.   */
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
    fprintf(f,"<text class='ctrs' x='%.1f' y='%.1f'>24 sons · 5 registros</text>\n",C,C+12);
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
    static const char *names[]={"ABAZITH","LUZ","SOM","RADIACAO","REALIDADE"};
    fputs("const PRESETS=[",f);
    for(size_t k=0;k<sizeof names/sizeof names[0];k++){
        AzWord w={0}; az_from_text(names[k],&w);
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
    fputs("const MANNER=['vogal','plosiva','fricativa','africada','nasal','aproximante'];\n",f);
    fprintf(f,"const RING=[");
    for(int r=0;r<5;r++) fprintf(f,"%s%.0f",r?",":"",WHEEL_RING[r]);
    fprintf(f,"],WC=%.0f;\n",WHEEL_SIZE/2.0);
}

/* CSS do playground (uma regra por linha, sem dependências) */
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

/* JS do playground: porta compacta do sintetizador DSP + interação.
   Sem template strings que quebrem C: usa crases, que são literais.   */
static const char *HTML_JS[]={
"const $ = id => document.getElementById(id);\n",
"const nm = (el,reg) => { if(el===0){ if(reg===2) return 'AE'; return REGV[reg]+REGV[reg]; } let s=EL[el][0]; if(reg!==2) s+=REGV[reg]; return s; };\n",
"/* ---- áudio: sintetizador formântico + compressor + reverb ---- */\n",
"let AC=null, MASTER=null, ANALYSER=null, VERB=null, VERBGAIN=null;\n",
"let FS=44100; /* vira a taxa nativa do contexto no primeiro clique */\n",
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
"/* ---- seleção e informação ---- */\n",
"let sel=[8,4];\n",
"const setSel = (el,reg,play) => { sel=[el,reg];\n",
"  $('iname').textContent=EL[el][0]+' · '+nm(el,reg);\n",
"  $('ireg').textContent='registro '+REGS[reg]+' · '+REGN[reg];\n",
"  $('iipa').textContent='/'+EL[el][1]+'/ · '+MANNER[EL[el][2]]+' · '+(EL[el][4]?'sonora':'surda');\n",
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
"/* ---- montar palavra ---- */\n",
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
"/* ---- visualizador ao vivo + teclado ---- */\n",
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
"  $('qprompt').textContent='Que elemento é este glifo?';\n",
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
"  else { qstreak=0; $('qfb').textContent='✗ era '+EL[Q.el][0]+' — '+EL[Q.el][7]; }\n",
"  playSeq([[Q.el,Q.reg]]);\n",
"  $('qscore').textContent=qscore; $('qstreak').textContent=qstreak; $('qbest').textContent=qbest; };\n",
"$('qnext').onclick=newQuiz;\n",
"setSel(8,4,false); renderStrip(); renderPresets(); newQuiz();\n",
NULL};

static int html_file(const char *path){
    FILE *f=fopen(path,"w"); if(!f) return -1;
    fputs("<!doctype html>\n"
          "<!-- ABAZITH · playground · implementação local NÃO OFICIAL do sistema Abazith\n"
          "     Autor: F E R M I ∞ H A R T · contact@fermihart.com · github.com/fermihart\n"
          "     Licença: BSD-3-Clause (texto em LICENSE / abazith.c)\n"
          "     Sistema Abazith: Samuel Alderson e Matt Garrett · abazith.com -->\n"
          "<html lang='pt-BR'><head><meta charset='utf-8'>\n"
          "<meta name='viewport' content='width=device-width,initial-scale=1'>\n"
          "<title>ABAZITH · playground</title>\n<style>\n",f);
    for(size_t i=0;HTML_CSS[i];i++) fputs(HTML_CSS[i],f);
    fputs("</style></head><body>\n"
          "<header><h1>ABAZITH <small>playground v" AZ_VERSION "</small></h1>\n"
          "<p>clique na roda ou na grade para ouvir e ver um glifo · monte palavras · jogue o quiz</p></header>\n"
          "<main>\n",f);
    fputs("<section class='card wheelcard'><h2>A roda · 24 sons × 5 registros</h2>\n",f);
    html_wheel(f);
    fputs("<p class='hint'>clique num ponto · <kbd>←</kbd><kbd>→</kbd> som · <kbd>↑</kbd><kbd>↓</kbd> registro · <kbd>espaço</kbd> toca</p>\n</section>\n",f);
    fputs("<section class='card infocard'><h2 id='iname'>…</h2>\n"
          "<div class='big'><svg id='ibig' viewBox='0 0 100 100'><use id='iuse' href='#g8_4'/></svg></div>\n"
          "<p id='ireg' class='acc'></p><p id='iipa' class='dim'></p><p id='iess'></p>\n"
          "<canvas id='viz' width='520' height='64'></canvas>\n"
          "<div id='iforms' class='forms'></div><div class='row'><button id='iplay'>▶ ouvir</button>"
          "<button id='irandom'>✦ surpreenda-me</button></div></section>\n",f);
    fputs("<section class='card wordcard'><h2>Monte uma palavra</h2>\n"
          "<div id='strip'></div><div class='row'><button id='wplay'>▶ ouvir</button>"
          "<button id='wclear'>limpar</button><button id='wback'>⌫ remover</button>"
          "<button id='wadd'>+ glifo selecionado</button></div>"
          "<div id='presets' class='row'></div></section>\n",f);
    fputs("<section class='card quizcard'><h2>Quiz</h2>\n"
          "<div class='qwrap'><svg id='qbig' viewBox='0 0 100 100'><use id='quse' href='#g8_4'/></svg>\n"
          "<div><p id='qprompt'></p><div id='qopts'></div><p id='qfb'></p>\n"
          "<p class='dim'>acertos: <b id='qscore'>0</b> · sequência: <b id='qstreak'>0</b> · recorde: <b id='qbest'>0</b></p>\n"
          "<button id='qnext'>próxima →</button></div></div></section>\n",f);
    fputs("<section class='card gridcard'><h2>Os 120 glifos · do energético (E) ao físico (A)</h2>\n",f);
    html_grid(f);
    fputs("</section>\n</main>\n"
          "<footer>implementação local não oficial · sistema de Samuel Alderson e Matt Garrett (abazith.com)<br>"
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
/* 5. Sintetizador DSP -> WAV (44.1 kHz, mono, 16 bits)                */
/*    Vogais/registros: trem de fonte glotal + 2 filtros biquad        */
/*    passa-banda (RBJ) em paralelo = síntese por formantes.           */
/*    Fricativas: ruído xorshift passa-alta de 1 polo.                 */
/*    Plosivas: fechamento + explosão + aspiração.                     */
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
        if(el==EL_R) /* trilo leve */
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
    wr_u32(f,FS);           /* taxa           */
    wr_u32(f,FS*2);         /* bytes/segundo  */
    wr_u16(f,2);            /* alinhamento    */
    wr_u16(f,16);           /* bits/amostra   */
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
/* 6. Léxico persistente: hash table de endereçamento aberto           */
/*    FNV-1a, sondagem linear, lápides, rehash automático (fator 0.7)  */
/*    Arquivo binário: magic AZLX + versão + entradas + CRC32          */
/* ------------------------------------------------------------------ */
#define LEX_MAGIC 0x415A4C58u   /* "AZLX" */
#define LEX_VERSION 1u
typedef struct { char *word; char *def; int64_t created; } LexEntry;
typedef struct { LexEntry *slots; size_t cap,count; bool dirty; size_t rev; } Lexicon;
static char *const TOMB=(char *)(uintptr_t)1;
static Lexicon g_lex;
static char g_lex_path[512]="lexico.azlx"; /* auto-load/save (ou $ABAZITH_LEX) */
static long g_lex_load_rc=-1;              /* resultado da carga inicial -1=ausente */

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
    if(!e) die("léxico cheio");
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
    if(!ok){ remove(tmp); free(payload.v); return -1; } /* preserva o original */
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
    /* carga transacional: valida tudo em T; só então mescla em L */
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
    /* carga em léxico já povoado é uma fusão: precisa ser persistida */
    L->dirty=had_entries||was_dirty;
    return (long)n;
corrupt:
    lex_free(&T);
    free(buf); return -5;
}

/* ------------------------------------------------------------------ */
/* 7. Analisador: histograma, densidade energética, entropia           */
/*    AzStats é compartilhado pela CLI e pela TUI (mesma matemática).  */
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
    return energy<0.35?"predominância física":
           energy>0.65?"predominância energética":"equilíbrio";
}
static void analyze(const AzWord *w){
    AzStats st; az_stats(w,&st);
    if(!st.total){ printf("  (sem glifos para analisar)\n"); return; }
    printf("  glifos: %zu · densidade energética: %.3f (%s)\n",st.total,st.energy,
           energy_label(st.energy));
    printf("  entropia dos elementos: %.3f bits (%.1f%% do máximo)\n",
           st.entropy,100*st.entropy/st.entropy_max);
    printf("  registros: ");
    for(int r=0;r<5;r++) printf("%s=%zu ",REG_SHORT[r],st.regs[r]);
    printf("\n  elementos presentes:\n");
    for(int e=0;e<N_ELEM;e++) if(st.cnt[e]){
        printf("    %-3s ",ELEMENTS[e].name);
        for(size_t k=0;k<st.cnt[e]&&k<40;k++) putchar('#');
        printf(" %zu\n",st.cnt[e]);
    }
}

/* ------------------------------------------------------------------ */
/* 8. Jogo e descoberta: quiz determinístico + elemento do dia        */
/*     A mesma geração alimenta a CLI (`quiz`) e a aba Jogo da TUI.    */
/* ------------------------------------------------------------------ */
enum { QK_ELEM, QK_REG, QK_ESS, QK_IPA, QK_KINDS };
typedef struct {
    int kind;          /* QK_*                                */
    int el, reg;       /* glifo-alvo                          */
    int opts[4];       /* elementos ou registros candidatos   */
    int correct;       /* posição correta em opts[0..3]        */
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
    case QK_ELEM: return "Que elemento é este glifo?";
    case QK_REG:  return "Que registro (vogal) é este glifo?";
    case QK_ESS:  return "Qual elemento tem esta essência?";
    case QK_IPA:  return "Qual elemento soa assim?";
    }
    return "?";
}
static const char *quiz_opt_name(const QuizQ *q,int i){
    return q->kind==QK_REG ? REG_NAME[q->opts[i]] : ELEMENTS[q->opts[i]].name;
}
static bool quiz_check(const QuizQ *q,int choice){ return choice==q->correct; }

/* Elemento do dia: determinístico a partir da data (AAAAMMDD). */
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
/* 9. CLI / REPL: despacho por tabela de ponteiros de função           */
/* ------------------------------------------------------------------ */
static const char *MANNER_NAME[6]={"vogal","plosiva","fricativa","africada","nasal","aproximante"};

static int cmd_help(int argc,char **argv);
static int tui_run(void);          /* seção 11 */
static int repl_loop(void);        /* abaixo */
static int cmd_day(int argc,char **argv); /* definido após o rasterizador */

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
    printf("  núcleo C11 · interface ncursesw · 24 elementos x 5 registros = 120 glifos\n");
    printf("  léxico: %s (ou $ABAZITH_LEX)\n",g_lex_path);
    printf("  heurística padrão: %s (ABAZITH_LANG=pt|en)\n",g_lang?"EN":"PT");
    printf("  implementação local não oficial para estudo · abazith.com\n");
    printf("  F E R M I ∞ H A R T · contact@fermihart.com\n");
    return 0;
}
static int cmd_about(int argc,char **argv){
    (void)argc;(void)argv;
    printf("  ABAZITH ENGINE v%s · núcleo C11 + ncursesw\n",AZ_VERSION);
    printf("  ──────────────────────────────────────────────────────\n");
    printf("  autores (sistema) .... Samuel Alderson e Matt Garrett\n");
    printf("  site ................. abazith.com\n");
    printf("  implementação local .. F E R M I ∞ H A R T\n");
    printf("  contato .............. contact@fermihart.com\n");
    printf("  github ............... github.com/fermihart\n");
    printf("  licença .............. BSD-3-Clause (arquivo LICENSE)\n");
    printf("\n");
    printf("  Implementação NÃO OFICIAL, para estudo e contemplação.\n");
    printf("  Glifos, essências e regras de transliteração são heurísticas\n");
    printf("  locais; os significados oficiais estão em abazith.com.\n");
    printf("  Créditos completos no arquivo AUTHORS.\n");
    return 0;
}
static int cmd_lang(int argc,char **argv){
    if(argc>1){
        if(!strcmp(argv[1],"pt")) g_lang=0;
        else if(!strcmp(argv[1],"en")) g_lang=1;
        else { printf("uso: lang pt|en\n"); return 1; }
    }
    printf("heurística de transliteração: %s\n",g_lang?"EN (inglês)":"PT (português)");
    return 0;
}
static int cmd_translate(int argc,char **argv){
    if(argc<2){ printf("uso: translate <texto>\n"); return 1; }
    char text[2048]; join_args(argc,argv,1,text,sizeof text);
    AzWord w={0}; az_from_text(text,&w);
    if(!w.n){ printf("  (nada para transliterar)\n"); aw_free(&w); return 1; }
    char strip[4096]; word_strip(&w,strip,sizeof strip);
    char rd[4096];    word_spell(&w,rd,sizeof rd);
    printf("  %s\n  leitura: %s\n  %zu glifo(s)\n",strip,rd,w.n);
    aw_free(&w); return 0;
}
static int cmd_decode(int argc,char **argv){
    if(argc<2){ printf("uso: decode <palavra>\n"); return 1; }
    char text[2048]; join_args(argc,argv,1,text,sizeof text);
    AzWord w={0}; az_from_text(text,&w);
    if(!w.n){ printf("  (nada para decodificar)\n"); aw_free(&w); return 1; }
    printf("  #  glifo  elemento  registro                essência (local)\n");
    int k=0; char nm[8];
    for(size_t i=0;i<w.n;i++){
        const AzGlyph *g=&w.v[i];
        if(g->el<0){ printf("  -  | (fronteira de palavra)\n"); continue; }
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
    if(argc<2){ printf("uso: info <elemento|glifo>   ex.: info R · info RE · info THU\n"); return 1; }
    int el,reg;
    if(!parse_glyph_arg(argv[1],&el,&reg)){ printf("  elemento/glifo desconhecido: %s\n",argv[1]); return 1; }
    const Element *e=&ELEMENTS[el];
    printf("  elemento %s · som /%s/ · %s %s\n",e->name,e->ipa,
           MANNER_NAME[e->manner],e->voiced?"sonora":"surda");
    printf("  essência: %s\n",e->essence);
    printf("  os cinco registros (do físico ao energético):\n");
    for(int r=0;r<5;r++){
        AzGlyph g={el,r}; char nm[8]; glyph_name(&g,nm);
        printf("    %-4s %-23s%s\n",nm,REG_NAME[r],(r==reg)?"  <- pedido":"");
    }
    if(el==EL_R||el==EL_O)
        printf("  nota: consoante fechada + O (ex.: RO) fica fora do espectro:\n"
               "        carrega o físico E o energético ao mesmo tempo (lição R)\n");
    return 0;
}
static int cmd_analyze(int argc,char **argv){
    if(argc<2){ printf("uso: analyze <texto>\n"); return 1; }
    char text[2048]; join_args(argc,argv,1,text,sizeof text);
    AzWord w={0}; az_from_text(text,&w);
    analyze(&w); aw_free(&w); return 0;
}
static int cmd_create(int argc,char **argv){
    if(argc<2){ printf("uso: create <palavra> [definição]\n"); return 1; }
    AzWord w={0}; az_from_text(argv[1],&w);
    if(!w.n){ printf("  palavra sem sons representáveis\n"); aw_free(&w); return 1; }
    char def[1024]; join_args(argc,argv,2,def,sizeof def);
    if(!def[0]) snprintf(def,sizeof def,"(sem definição)");
    lex_put(&g_lex,argv[1],def);
    char strip[4096]; word_strip(&w,strip,sizeof strip);
    printf("  %s\n  salva no léxico: \"%s\" = %s\n",strip,argv[1],def);
    aw_free(&w); return 0;
}
static int cmd_words(int argc,char **argv){
    (void)argc;(void)argv;
    printf("  léxico: %zu palavra(s)%s\n",g_lex.count,g_lex.dirty?" (alterações não salvas)":"");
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
    if(argc<2){ printf("uso: find <palavra>\n"); return 1; }
    LexEntry *e=lex_get(&g_lex,argv[1]);
    if(!e){ printf("  não encontrada: %s\n",argv[1]); return 1; }
    printf("  %s = %s\n",e->word,e->def);
    AzWord w={0}; az_from_text(e->word,&w);
    char strip[4096]; word_strip(&w,strip,sizeof strip);
    printf("  %s\n",strip); aw_free(&w); return 0;
}
static int cmd_forget(int argc,char **argv){
    if(argc<2){ printf("uso: forget <palavra>\n"); return 1; }
    printf(lex_del(&g_lex,argv[1])?"  removida\n":"  não encontrada\n");
    return 0;
}
static int cmd_save(int argc,char **argv){
    const char *path=(argc>1)?argv[1]:g_lex_path;
    if(lex_save(&g_lex,path)){ printf("  falha ao salvar %s\n",path); return 1; }
    printf("  léxico salvo (%zu palavras) em %s\n",g_lex.count,path); return 0;
}
static int cmd_load(int argc,char **argv){
    const char *path=(argc>1)?argv[1]:g_lex_path;
    long r=lex_load(&g_lex,path);
    if(r<0){ printf("  falha ao carregar (código %ld: arquivo inválido/corrompido?)\n",r); return 1; }
    printf("  %ld palavra(s) carregadas de %s\n",r,path); return 0;
}
static int cmd_svg(int argc,char **argv){
    if(argc<3){ printf("uso: svg word <texto> <arquivo.svg> | svg grid <arquivo> | svg wheel <arquivo>\n"); return 1; }
    if(!strcmp(argv[1],"grid")){
        if(svg_grid_file(argv[2])){ printf("  falha ao abrir arquivo\n"); return 1; }
        printf("  grade dos 120 glifos -> %s\n",argv[2]); return 0;
    }
    if(!strcmp(argv[1],"wheel")){
        if(svg_wheel_file(argv[2])){ printf("  falha ao abrir arquivo\n"); return 1; }
        printf("  roda dos 24 sons -> %s\n",argv[2]); return 0;
    }
    if(!strcmp(argv[1],"word")){
        if(argc<4){ printf("uso: svg word <texto> <arquivo.svg>\n"); return 1; }
        AzWord w={0}; az_from_text(argv[2],&w);
        if(!w.n){ printf("  nada para desenhar\n"); aw_free(&w); return 1; }
        char title[2200]; snprintf(title,sizeof title,"ABAZITH · %s",argv[2]);
        int r=svg_word_file(&w,argv[3],title);
        aw_free(&w);
        if(r){ printf("  falha ao abrir arquivo\n"); return 1; }
        printf("  palavra em glifos -> %s\n",argv[3]); return 0;
    }
    printf("  subcomando svg desconhecido: %s\n",argv[1]); return 1;
}
static int cmd_wav(int argc,char **argv){
    if(argc<3){ printf("uso: wav <texto> <arquivo.wav>\n"); return 1; }
    AzWord w={0}; az_from_text(argv[1],&w);
    if(!w.n){ printf("  nada para sintetizar\n"); aw_free(&w); return 1; }
    FVec out={0};
    for(size_t i=0;i<w.n;i++){
        if(w.v[i].el<0){ for(int k=0;k<(int)(0.08*FS);k++) fv_push(&out,0); continue; }
        synth_glyph(&out,w.v[i].el,w.v[i].reg);
    }
    int r=wav_write(argv[2],&out);
    if(!r) printf("  áudio: %.2f s · %zu amostras -> %s\n",(double)out.n/FS,out.n,argv[2]);
    else printf("  falha ao abrir arquivo\n");
    free(out.v); aw_free(&w); return r?1:0;
}
static int cmd_spell(int argc,char **argv){
    if(argc<2){ printf("uso: spell <texto>\n"); return 1; }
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
    printf("  QUIZ ABAZITH · %d rodada(s) · responda 1..4 (q sai)\n",rounds);
    int score=0,streak=0,best=0,played=0;
    char line[128];
    for(int r=0;r<rounds;r++){
        QuizQ q; quiz_make(&q,&seed);
        printf("\n  [%d/%d] %s\n",r+1,rounds,quiz_prompt(&q));
        if(q.kind==QK_ELEM||q.kind==QK_REG){
            AzGlyph g={q.el,q.reg}; char nm[8]; glyph_name(&g,nm);
            printf("    glifo: %s\n",nm);
        } else if(q.kind==QK_ESS) printf("    \"%s\"\n",ELEMENTS[q.el].essence);
        else printf("    /%s/\n",ELEMENTS[q.el].ipa);
        for(int i=0;i<4;i++) printf("    %d) %s\n",i+1,quiz_opt_name(&q,i));
        for(;;){
            printf("  resposta> "); fflush(stdout);
            if(!fgets(line,sizeof line,stdin)){ r=rounds; break; }
            if(line[0]=='q'||line[0]=='Q'){ r=rounds; break; }
            int a=atoi(line)-1;
            if(a<0||a>3){ printf("  resposta inválida (1..4)\n"); continue; }
            played++;
            if(quiz_check(&q,a)){
                score++; streak++; if(streak>best) best=streak;
                if(q.kind==QK_REG) printf("  ✓ %s\n",REG_NAME[q.reg]);
                else printf("  ✓ %s\n",ELEMENTS[q.el].essence);
            } else {
                streak=0;
                printf("  ✗ era %s",quiz_opt_name(&q,q.correct));
                if(q.kind==QK_REG) printf(" (%s)",REG_NAME[q.reg]);
                else printf(" (%s)",ELEMENTS[q.el].essence);
                printf("\n");
            }
            break;
        }
    }
    printf("\n  pontuação: %d/%d · melhor sequência: %d\n",score,played,best);
    return 0;
}
static int cmd_html(int argc,char **argv){
    const char *path=argc>1?argv[1]:"abazith.html";
    if(html_file(path)){ printf("  falha ao escrever %s\n",path); return 1; }
    printf("  playground interativo -> %s (abra no navegador)\n",path);
    return 0;
}
static double now_sec(void){
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts);
    return (double)ts.tv_sec+(double)ts.tv_nsec/1e9;
}
static int cmd_bench(int argc,char **argv){
    (void)argc;(void)argv;
    printf("  ABAZITH ENGINE v%s · benchmark\n",AZ_VERSION);
    const char *corpus="ABAZITH E UM SISTEMA DE SONS REALIDADE CORACAO CHAVE QUEIJO";
    double t0=now_sec(); size_t gl=0;
    for(int it=0;it<4000;it++){ AzWord w={0}; az_from_text(corpus,&w); gl+=w.n; aw_free(&w); }
    double t1=now_sec();
    printf("    G2P         : %zu glifos em %.3f s = %.0f glifos/s\n",
           gl,t1-t0,(double)gl/(t1-t0));
    Lexicon L; lex_init(&L,64); char key[32];
    t0=now_sec();
    for(int it=0;it<50000;it++){ snprintf(key,sizeof key,"B%05d",it); lex_put(&L,key,"x"); }
    for(int it=0;it<50000;it++){ snprintf(key,sizeof key,"B%05d",it); (void)lex_get(&L,key); }
    t1=now_sec();
    printf("    léxico      : 100000 ops em %.3f s = %.0f ops/s (%zu chaves)\n",
           t1-t0,100000.0/(t1-t0),L.count);
    lex_free(&L);
    t0=now_sec(); size_t smp=0;
    for(int it=0;it<400;it++){ FVec v={0};
        for(int e=0;e<N_ELEM;e++) synth_glyph(&v,e,e%5);
        smp+=v.n; free(v.v); }
    t1=now_sec();
    printf("    DSP         : %.1f M amostras em %.3f s = %.2f M amostras/s\n",
           (double)smp/1e6,t1-t0,(double)smp/1e6/(t1-t0));
    const char *td=getenv("TMPDIR"); if(!td||!*td) td="/tmp";
    char tmp[512]; snprintf(tmp,sizeof tmp,"%s/abazith_bench_%ld.svg",td,(long)getpid());
    t0=now_sec();
    for(int it=0;it<60;it++) svg_grid_file(tmp);
    t1=now_sec();
    printf("    SVG grade   : 60 arquivos em %.3f s = %.1f arquivos/s\n",t1-t0,60.0/(t1-t0));
    remove(tmp);
    return 0;
}
static int cmd_quit(int argc,char **argv){ (void)argc;(void)argv; return 99; }

/* ------------------------------------------------------------------ */
/* 10. Autoteste                                                        */
/* ------------------------------------------------------------------ */
static int st_run=0,st_fail=0;
#define CHECK(c,msg) do{ st_run++; if(c){printf("  ok    %s\n",msg);} \
                         else {st_fail++;printf("  FALHA %s\n",msg);} }while(0)
static bool strip_is(const char *text,const char *want){
    AzWord w={0}; az_from_text(text,&w);
    char buf[512]; word_strip(&w,buf,sizeof buf);
    bool ok=!strcmp(buf,want);
    if(!ok) printf("      obtido '%s', esperado '%s'\n",buf,want);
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
    printf("== ABAZITH ENGINE v%s · autoteste ==\n",AZ_VERSION);
    char fold[64]; fold_utf8("Coração — ção!",fold,sizeof fold);
    CHECK(!strcmp(fold,"CORASSAO SSAO"),"dobramento UTF-8/acentos (ç -> SS)");
    g_lang=0;
    CHECK(strip_is("CASA","[KA] [ZA]"),"G2P PT: S intervocálico -> Z (CASA)");
    CHECK(strip_is("CAÇA","[KA] [SA]"),"G2P PT: ç -> S sem virar Z (CAÇA)");
    CHECK(strip_is("CORAÇÃO","[K] [O] [RA] [SA] [O]"),"G2P PT: Ç + ão (CORAÇÃO)");
    CHECK(strip_is("RITMO","[RI] [T] [M] [O]"),"G2P PT: RITMO (clusters + regra O)");
    CHECK(strip_is("CHAVE","[SHA] [VE]"),"G2P PT: CHAVE (CH->SH)");
    CHECK(strip_is("ABACAXI","[AA] [BA] [KA] [SHI]"),"G2P PT: ABACAXI");
    CHECK(strip_is("QUEIJO","[KE] [I] [J] [O]"),"G2P PT: QUEIJO (QU + O)");
    CHECK(strip_is("TEXTO","[TE] [S] [T] [O]"),"G2P PT: X antes de consoante -> S (TEXTO)");
    CHECK(strip_is("EXAME","[EE] [ZA] [ME]"),"G2P PT: X após E inicial -> Z (EXAME)");
    CHECK(strip_is("XICARA","[SHI] [KA] [RA]"),"G2P PT: X inicial -> SH (XICARA)");
    CHECK(strip_is("TCHAU","[CHA] [WU]"),"G2P PT: TCH -> CH (TCHAU)");
    CHECK(strip_is("FILHO","[FI] [L] [Y] [O]"),"G2P PT: LH -> L + Y (FILHO)");
    AzWord sw={0}; char rd[256];
    az_from_text("CASA",&sw); word_spell(&sw,rd,sizeof rd);
    CHECK(!strcmp(rd,"ka za"),"leitura fonética: CASA -> ka za");
    aw_free(&sw);
    g_lang=1;
    CHECK(strip_is("THE","[THE]"),"G2P EN: THE (elemento TH)");
    CHECK(strip_is("CHURCH","[CHU] [R] [CH]"),"G2P EN: CHURCH");
    CHECK(strip_is("MAKE","[MA] [K]"),"G2P EN: magic E mudo (MAKE)");
    CHECK(strip_is("NIGHT","[NI] [T]"),"G2P EN: GH mudo após vogal (NIGHT)");
    CHECK(strip_is("BRIDGE","[B] [RI] [J]"),"G2P EN: DGE -> J (BRIDGE)");
    CHECK(strip_is("SEE","[S] [I]"),"G2P EN: EE -> I (SEE)");
    CHECK(strip_is("QUICK","[K] [WI] [K]"),"G2P EN: QU -> K + W (QUICK)");
    CHECK(strip_is("BOX","[B] [O] [K] [S]"),"G2P EN: X -> K + S (BOX)");
    az_from_text("THU",&sw); word_spell(&sw,rd,sizeof rd);
    CHECK(!strcmp(rd,"thu"),"leitura fonética: THU -> thu");
    aw_free(&sw);
    g_lang=saved_lang;
    AzGlyph g={EL_AE,REG_GERAL}; char nm[8]; glyph_name(&g,nm);
    CHECK(!strcmp(nm,"AE"),"nome do glifo AE geral");
    g.reg=REG_A; glyph_name(&g,nm);
    CHECK(!strcmp(nm,"AA"),"nome do glifo AE físico = AA");
    g.reg=REG_I; glyph_name(&g,nm);
    int pel,preg;
    CHECK(!strcmp(nm,"II")&&parse_glyph_arg("II",&pel,&preg)&&pel==EL_AE&&preg==REG_I,
          "glifo AE encarnado = II (nome + parser)");
    bool rt=true;
    for(int el=0;el<N_ELEM;el++) for(int reg=0;reg<5;reg++){
        AzGlyph gg={el,reg}; char n[8]; glyph_name(&gg,n);
        int pe,pr;
        if(!parse_glyph_arg(n,&pe,&pr)){ rt=false; continue; }
        int want=(reg==REG_GERAL)?-1:reg;
        if(pe!=el||pr!=want){
            /* colisão conhecida: I+REG_I também se escreve II (= AE encarnado) */
            if(!(el==EL_I&&reg==REG_I&&pe==EL_AE&&pr==REG_I)) rt=false;
        }
    }
    CHECK(rt,"nomes dos 120 glifos fazem round-trip pelo parser");
    CHECK(crc32("123456789",9)==0xCBF43926u,"CRC32 vetor de referência");
    Lexicon T; lex_init(&T,16);
    char key[32]; bool ok=true;
    for(int i=0;i<2000;i++){ snprintf(key,sizeof key,"K%04d",i); lex_put(&T,key,"x"); }
    for(int i=0;i<2000;i++){ snprintf(key,sizeof key,"K%04d",i); if(!lex_get(&T,key)) ok=false; }
    CHECK(ok&&T.count==2000&&T.dirty,"hash: 2000 inserções + rehash + busca");
    for(int i=0;i<2000;i+=2){ snprintf(key,sizeof key,"K%04d",i); lex_del(&T,key); }
    ok=T.count==1000;
    for(int i=1;i<2000;i+=2){ snprintf(key,sizeof key,"K%04d",i); if(!lex_get(&T,key)) ok=false; }
    CHECK(ok,"hash: 1000 remoções com lápides");
    size_t rv=T.rev; lex_put(&T,"K0000","mudou");
    CHECK(T.rev>rv,"léxico: revisão invalida o retrato da TUI");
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
    lex_put(&A,"LUZ","radiação que chega à superfície");
    lex_put(&A,"SOM","o campo que se espraia");
    CHECK(lex_save(&A,f_lex)==0&&!A.dirty,"léxico: salvar atômico + dirty limpo");
    CHECK(lex_load(&B,f_lex)==2&&!B.dirty,"léxico: carregar + CRC + dirty limpo");
    LexEntry *e=lex_get(&B,"LUZ");
    CHECK(e&&!strcmp(e->def,"radiação que chega à superfície"),"léxico: integridade pós-carga");
    Lexicon C; lex_init(&C,16); lex_put(&C,"VELHO","x");
    CHECK(lex_load(&C,f_lex)==2&&C.count==3&&C.dirty,
          "léxico: fusão em léxico povoado preserva dirty");
    lex_free(&A); lex_free(&B); lex_free(&C);
    AzWord w={0}; az_from_text("REALIDADE",&w);
    AzStats st; az_stats(&w,&st);
    size_t rsum=0; for(int r=0;r<5;r++) rsum+=st.regs[r];
    CHECK(st.total>0&&rsum==st.total&&st.entropy_max>0&&st.energy>=0&&st.energy<=1
          &&st.entropy<=st.entropy_max+1e-9,"análise: estatísticas compartilhadas e no intervalo");
    FVec fv={0};
    for(size_t i=0;i<w.n;i++) if(w.v[i].el>=0) synth_glyph(&fv,w.v[i].el,w.v[i].reg);
    bool loud=false;
    for(size_t i=0;i<fv.n;i++) if(fabs(fv.v[i])>0.01) loud=true;
    CHECK(loud,"DSP: sinal sintetizado não silencioso");
    CHECK(wav_write(f_wav,&fv)==0&&file_size(f_wav)==44+(long)fv.n*2,
          "DSP: WAV gerado com tamanho coerente");
    FILE *f=fopen(f_wav,"rb");
    char magic[5]={0}; if(f){ if(fread(magic,1,4,f)!=4) magic[0]=0; fclose(f); }
    CHECK(!strcmp(magic,"RIFF"),"DSP: cabeçalho RIFF");
    remove(f_wav);
    CHECK(svg_word_file(&w,f_svg,"teste")==0&&file_size(f_svg)>500,"SVG: palavra");
    CHECK(svg_grid_file(f_grid)==0&&file_size(f_grid)>5000,"SVG: grade 120 glifos");
    CHECK(svg_wheel_file(f_wheel)==0&&file_size(f_wheel)>5000,"SVG: roda 24 sons");
    FILE *xf=fopen(f_esc,"w");
    bool escok=false;
    if(xf){ svg_open(xf,100,50); svg_text(xf,50,25,10,COL_INK,"A&B<C>"); svg_close(xf); fclose(xf); }
    FILE *rf=fopen(f_esc,"rb");
    if(rf){ char eb[512]={0}; size_t en=fread(eb,1,sizeof eb-1,rf); eb[en]=0; fclose(rf);
            escok=strstr(eb,"&amp;")&&strstr(eb,"&lt;")&&strstr(eb,"&gt;"); }
    CHECK(escok,"SVG: escape XML de títulos");
    /* elemento do dia: determinístico e cobre toda a roda */
    day_from_date(2026,12,7);
    int de=day_el,dr=day_reg;
    day_from_date(2026,12,7);
    CHECK(de==day_el&&dr==day_reg&&de>=0&&de<N_ELEM&&dr>=0&&dr<5,
          "dia: determinístico e dentro do intervalo");
    int seen[24]={0}, combos[24][5]={{0}}, nseen=0, ncomb=0;
    for(int n=0;n<1200;n++){
        day_from_date(2000+n/12,1+n%12,1+n%28);
        if(!seen[day_el]){ seen[day_el]=1; nseen++; }
        if(!combos[day_el][day_reg]){ combos[day_el][day_reg]=1; ncomb++; }
    }
    CHECK(nseen==N_ELEM&&ncomb==N_ELEM*5,"dia: 1200 datas cobrem os 120 glifos");
    /* quiz: determinístico, opções únicas e resposta correta sempre presente */
    uint32_t sa=777,sb=777; QuizQ qa,qb;
    quiz_make(&qa,&sa); quiz_make(&qb,&sb);
    CHECK(qa.kind==qb.kind&&qa.el==qb.el&&qa.reg==qb.reg&&qa.correct==qb.correct
          &&!memcmp(qa.opts,qb.opts,sizeof qa.opts),"quiz: geração determinística por semente");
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
    CHECK(okq&&kk[0]&&kk[1]&&kk[2]&&kk[3],"quiz: 500 perguntas válidas nos 4 modos");
    /* playground HTML: símbolos, roda, grade e JS embutidos */
    CHECK(html_file(f_html)==0&&file_size(f_html)>50000,"HTML: playground gerado");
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
    CHECK(hok,"HTML: 120 símbolos + roda + grade + JS embutido");
    remove(f_html);
    /* corrupção do léxico: nunca derruba e nunca deixa estado parcial */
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
        Lexicon M; lex_init(&M,8); lex_put(&M,"ANCORA","x");
        long r=lex_load(&M,f_mut);
        if(r>=0){
            size_t cnt=0;
            for(size_t i=0;i<M.cap;i++){
                LexEntry *x=&M.slots[i];
                if(x->word&&x->word!=TOMB){ cnt++; if(!x->def) robust=false; }
            }
            if(cnt!=M.count) robust=false;
        } else if(M.count!=1||!lex_get(&M,"ANCORA")) robust=false;
        lex_free(&M);
        free(mut);
    }
    remove(f_mut);
    CHECK(robust,"léxico: 60 arquivos corrompidos (CRC refeito) sem queda nem estado parcial");
    char *zmut=xmalloc((size_t)fsz);
    memcpy(zmut,fdata,(size_t)fsz); zmut[8]^=1;
    FILE *zf=fopen(f_mut,"wb"); if(zf){ fwrite(zmut,1,(size_t)fsz,zf); fclose(zf); }
    Lexicon Z; lex_init(&Z,8); lex_put(&Z,"X","y");
    long zr=(fsz>0)?lex_load(&Z,f_mut):-99;
    CHECK(zr==-4&&Z.count==1&&lex_get(&Z,"X"),"léxico: CRC inválido rejeitado sem tocar no léxico");
    lex_free(&Z); free(zmut); free(fdata);
    remove(f_lex); remove(f_svg); remove(f_grid); remove(f_wheel); remove(f_esc);
    /* fuzz determinístico do pipeline de texto */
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
    CHECK(fok,"fuzz: 1500 entradas aleatórias (UTF-8 incluso) sem invariantes quebradas");
    free(fv.v); aw_free(&w);
    printf("== %d testes, %d falha(s) ==\n",st_run,st_fail);
    return st_fail?1:0;
}

/* --- tabela de comandos --- */
typedef struct { const char *name; int (*fn)(int,char**); const char *usage; } Command;
static const Command COMMANDS[]={
 {"help",     cmd_help,     "help                              esta ajuda"},
 {"version",  cmd_version,  "version                           versão e modos"},
 {"about",    cmd_about,    "about                             autor, contato, licença e créditos"},
 {"tui",      cmd_tui,      "tui                               abre a interface ncurses"},
 {"repl",     cmd_repl,     "repl                              abre o REPL de texto"},
 {"lang",     cmd_lang,     "lang pt|en                        heurística de idioma"},
 {"translate",cmd_translate,"translate <texto>                 texto -> glifos"},
 {"decode",   cmd_decode,   "decode <palavra>                  glifos + registros + essências"},
 {"info",     cmd_info,     "info <elemento|glifo>             detalhes (ex.: R, RE, THU)"},
 {"analyze",  cmd_analyze,  "analyze <texto>                   energia, entropia, histograma"},
 {"create",   cmd_create,   "create <palavra> [definição]       cria palavra no léxico"},
 {"words",    cmd_words,    "words                             lista o léxico"},
 {"find",     cmd_find,     "find <palavra>                    busca no léxico"},
 {"forget",   cmd_forget,   "forget <palavra>                  remove do léxico"},
 {"save",     cmd_save,     "save [arquivo.azlx]               salva léxico (binário+CRC32)"},
 {"load",     cmd_load,     "load [arquivo.azlx]               carrega/importa léxico"},
 {"svg",      cmd_svg,      "svg word <texto> <arq> | grid <arq> | wheel <arq>"},
 {"wav",      cmd_wav,      "wav <texto> <arquivo.wav>          sintetiza o som da palavra"},
 {"spell",    cmd_spell,    "spell <texto>                     leitura fonética dos glifos"},
 {"day",      cmd_day,      "day [AAAAMMDD]                    elemento do dia (arte + essência)"},
 {"quiz",     cmd_quiz,     "quiz [rodadas] [--seed N]          jogo: adivinhe elementos"},
 {"html",     cmd_html,     "html [arquivo.html]               playground interativo"},
 {"bench",    cmd_bench,    "bench                             micro-benchmarks do motor"},
 {"selftest", cmd_selftest, "selftest                          bateria de testes internos"},
 {"quit",     cmd_quit,     "quit | sair | exit                encerra o REPL"},
};
static int cmd_help(int argc,char **argv){
    (void)argc;(void)argv;
    printf("  ABAZITH ENGINE v%s — modos: sem argumentos=TUI · tui · repl · <comando>\n",AZ_VERSION);
    printf("  comandos:\n");
    for(size_t i=0;i<sizeof COMMANDS/sizeof COMMANDS[0];i++)
        printf("    %s\n",COMMANDS[i].usage);
    return 0;
}
static int dispatch(int argc,char **argv){
    const char *cmd=argv[0];
    if(!strcmp(cmd,"sair")||!strcmp(cmd,"exit")||!strcmp(cmd,"q")) return 99;
    if(!strcmp(cmd,"--help")||!strcmp(cmd,"-h")) cmd="help";
    else if(!strcmp(cmd,"--version")||!strcmp(cmd,"-v")) cmd="version";
    for(size_t i=0;i<sizeof COMMANDS/sizeof COMMANDS[0];i++)
        if(!strcmp(cmd,COMMANDS[i].name)) return COMMANDS[i].fn(argc,argv);
    printf("  comando desconhecido: %s (use help)\n",argv[0]);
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
    printf("|    24 elementos · 5 registros · 120 glifos   |\n");
    printf("|    implementação local não oficial do        |\n");
    printf("|    sistema de abazith.com                    |\n");
    printf("|    F E R M I ∞ H A R T · BSD-3-Clause        |\n");
    printf("+----------------------------------------------+\n");
    printf("digite 'help' para ver os comandos · 'tui' abre a interface\n");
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
/* 11. TUI ncurses: interface completa                                  */
/*    Painéis: Texto, Grade, Roda, Léxico, Análise, Jogo e Ajuda.     */
/*    Mouse, temas de cor, editor UTF-8 com cursor, rolagem por       */
/*    PgUp/PgDn/Home/End e salvamento só quando sujo.                  */
/* ------------------------------------------------------------------ */
enum { TAB_TRANS=0, TAB_GRID, TAB_WHEEL, TAB_LEX, TAB_ANA, TAB_GAME, TAB_HELP, N_TABS };
enum { CP_INK=1, CP_ACC, CP_DIM, CP_SEL, CP_ERR, CP_BAR, CP_TAB, CP_OK };

typedef struct {
    int  tab;
    char text[512];
    AzWord word;
    int  strip_left, dec_top;          /* traduzir: rolagens            */
    int  grid_r, grid_c;               /* grade: cursor                 */
    int  grid_top, grid_left;
    int  wheel_el, wheel_reg;          /* roda: seleção                 */
    int  lex_sel, lex_top;             /* léxico: cursor/rolagem        */
    int  ana_top, help_top;
    char msg[256];
    int  msg_kind;                     /* 0 info · 1 ok · 2 erro        */
} State;
static State S;
static bool g_color=false;
static bool g_default_bg=false;
static volatile sig_atomic_t g_quit=0;
static void on_sig(int sig){ (void)sig; g_quit=1; }

/* --- temas de cor ---------------------------------------------------- */
typedef struct {
    const char *name;
    short ink, acc, dim, sel_fg, sel_bg, bar_fg, bar_bg, err, ok;
} Theme;
static const Theme THEMES[]={
 {"âmbar",  COLOR_WHITE, COLOR_YELLOW,  COLOR_CYAN,  COLOR_BLACK, COLOR_YELLOW,
            COLOR_BLACK, COLOR_CYAN,   COLOR_RED,  COLOR_GREEN},
 {"ciano",  COLOR_WHITE, COLOR_CYAN,    COLOR_BLUE,  COLOR_BLACK, COLOR_CYAN,
            COLOR_BLACK, COLOR_BLUE,   COLOR_RED,  COLOR_GREEN},
 {"verde",  COLOR_WHITE, COLOR_GREEN,   COLOR_CYAN,  COLOR_BLACK, COLOR_GREEN,
            COLOR_BLACK, COLOR_BLUE,   COLOR_RED,  COLOR_GREEN},
 {"magenta",COLOR_WHITE, COLOR_MAGENTA, COLOR_CYAN,  COLOR_BLACK, COLOR_MAGENTA,
            COLOR_BLACK, COLOR_BLUE,   COLOR_RED,  COLOR_GREEN},
 {"azul",   COLOR_WHITE, COLOR_BLUE,    COLOR_CYAN,  COLOR_WHITE, COLOR_BLUE,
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

/* --- estado do jogo (aba 6) ------------------------------------------ */
typedef struct {
    QuizQ q; uint32_t seed;
    int score, streak, best;
    int chosen;            /* -1 = ainda sem resposta */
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
            snprintf(G.fb,sizeof G.fb,"✗ era %s",REG_NAME[G.q.reg]);
        else
            snprintf(G.fb,sizeof G.fb,"✗ era %s (%s)",ELEMENTS[G.q.el].name,
                     ELEMENTS[G.q.el].essence);
    }
}

/* ------------------------------------------------------------------ */
/* Rasterizador: mesma geometria procedural do SVG, em caracteres      */
/* valores: 0 vazio · 1 tinta · 2 esmaecido                            */
/* ------------------------------------------------------------------ */
typedef struct { int w,h; unsigned char v[9][13]; } Art;   /* máx 13x9 */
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
static void art_poly(Art *a,double r,int n,int val){
    for(int k=0;k<n;k++){
        double a0=-PI/2+2*PI*k/n, a1=-PI/2+2*PI*(k+1)/n;
        art_line(a,r*cos(a0),r*sin(a0),r*cos(a1),r*sin(a1),val);
    }
}
static void art_star(Art *a,double r,int n,double inner,int val){
    for(int k=0;k<n;k++){
        double a0=-PI/2+2*PI*k/n, am=a0+PI/n, a1=-PI/2+2*PI*(k+1)/n;
        double x0=r*cos(a0),y0=r*sin(a0),cx=r*inner*cos(am),cy=r*inner*sin(am);
        double x1=r*cos(a1),y1=r*sin(a1);
        for(int s=0;s<=20;s++){
            double t=s/20.0,u=1-t;
            art_plot(a,u*u*x0+2*u*t*cx+t*t*x1,u*u*y0+2*u*t*cy+t*t*y1,val);
        }
    }
}
static void art_circle(Art *a,double r,int val){
    for(int k=0;k<64;k++){ double t=2*PI*k/64; art_plot(a,r*cos(t),r*sin(t),val); }
}
static void art_disc(Art *a,double r,int val){
    for(int py=0;py<a->h;py++) for(int px=0;px<a->w;px++){
        double x=(double)px/(a->w-1)*2.5-1.25, y=1.25-(double)py/(a->h-1)*2.5;
        if(x*x+y*y<=r*r) a->v[py][px]=(unsigned char)val;
    }
}
static void art_wave(Art *a,int cycles,int square,double amp,int val){
    for(int k=0;k<=60;k++){
        double t=k/60.0, x=-1+2*t, s=sin(2*PI*cycles*t);
        art_plot(a,x,amp*(square?(s>=0?1.0:-1.0):s),val);
    }
}
static void render_art(Art *a,int el,int reg){
    const Element *e=&ELEMENTS[el];
    art_clear(a,a->w,a->h);
    switch(e->family){
    case FAM_PLOSIVA: case FAM_SONORANTE:
        if(reg==REG_A)          art_poly(a,1.0,e->sides,1);
        else if(reg==REG_U)     art_star(a,1.0,e->sides,0.45,1);
        else if(reg==REG_GERAL){art_circle(a,1.06,2); art_poly(a,1.0,e->sides,1);}
        else if(reg==REG_I)    {art_star(a,1.0,e->sides,0.35,1); art_disc(a,0.13,1);}
        else                    art_star(a,1.12,e->sides,0.22,1);
        break;
    case FAM_FRICATIVA:
        if(reg==REG_A)          art_wave(a,e->sides,1,0.45,1);
        else if(reg==REG_U)     art_wave(a,e->sides,0,0.62,1);
        else if(reg==REG_GERAL){art_circle(a,1.12,2); art_wave(a,e->sides,0,0.5,1);}
        else if(reg==REG_I)    {art_wave(a,e->sides,0,0.62,1); art_disc(a,0.13,1);}
        else                    art_wave(a,e->sides,0,0.95,1);
        break;
    case FAM_VOGAL:
        for(int k=1;k<=e->sides;k++) art_circle(a,(double)k/e->sides,1);
        if(reg==REG_GERAL) art_circle(a,1.15,2);
        if(reg==REG_I)     art_disc(a,0.13,1);
        if(reg==REG_A)     art_disc(a,0.22,1);
        if(reg==REG_E)
            for(int k=0;k<8;k++){
                double t=2*PI*k/8;
                art_line(a,1.05*cos(t),1.05*sin(t),1.24*cos(t),1.24*sin(t),1);
            }
        break;
    }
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
/* UTF-8, editor de linha e diálogos                                   */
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
    if(H>LINES-2||W>COLS-2){ msg(2,"terminal pequeno demais para o popup"); return; }
    WINDOW *win=newwin(H,W,(LINES-H)/2,(COLS-W)/2);
    if(!win) return;
    keypad(win,TRUE);
    wattrset(win,CA(CP_INK)); wbkgd(win,CA(CP_INK));
    box(win,0,0);
    AzGlyph g={el,reg}; char nm[8]; glyph_name(&g,nm);
    char title[64]; snprintf(title,sizeof title," %s · glifo %s ",e->name,nm);
    int tw=utf8_cols(title,0,strlen(title));
    wattrset(win,CA(CP_ACC)|A_BOLD); mvwaddstr(win,0,(W-tw)/2,title);
    Art a; art_clear(&a,11,7); render_art(&a,el,reg);
    art_to_win(win,3,3,&a,reg);
    wattrset(win,CA(CP_INK));
    mvwprintw(win,2,17,"elemento %s · /%s/",e->name,e->ipa);
    mvwprintw(win,3,17,"%s %s",MANNER_NAME[e->manner],e->voiced?"sonora":"surda");
    wattrset(win,CA(CP_ACC));
    mvwprintw(win,4,17,"registro: %s",REG_NAME[reg]);
    wattrset(win,CA(CP_INK));
    char lines[6][160];
    int n=wrap_text(e->essence,W-20,lines,6);
    for(int i=0;i<n&&6+i<H-4;i++) mvwaddstr(win,6+i,17,lines[i]);
    char forms[128]="formas:";
    for(int r=0;r<5;r++){
        AzGlyph gg={el,r}; char n2[8]; glyph_name(&gg,n2);
        size_t l=strlen(forms); snprintf(forms+l,sizeof forms-l," %s",n2);
    }
    wattrset(win,CA(CP_DIM)); mvwaddstr(win,H-4,3,forms);
    mvwaddstr(win,H-2,3,"qualquer tecla fecha");
    wrefresh(win);
    wgetch(win);
    delwin(win);
}
static void popup_word(LexEntry *e){
    int H=15,W=60;
    if(H>LINES-2||W>COLS-2){ msg(2,"terminal pequeno demais para o popup"); return; }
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
    wattrset(win,CA(CP_DIM)); mvwaddstr(win,H-2,3,"qualquer tecla fecha");
    wrefresh(win);
    wgetch(win);
    delwin(win);
}

/* ------------------------------------------------------------------ */
/* Painéis                                                             */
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
    attrset(CA(CP_DIM)); mvaddstr(y0,1,"texto:");
    if(S.text[0]){
        char tmp[600]; clip_utf8(S.text,w-9,tmp,sizeof tmp);
        attrset(CA(CP_INK)|A_BOLD); mvaddstr(y0,8,tmp);
    } else {
        attrset(CA(CP_DIM)); mvaddstr(y0,8,"(vazio — pressione i para editar)");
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
    if(!S.word.n){ attrset(CA(CP_DIM)); mvaddstr(y0+5,2,"(sem glifos)"); }
    if(h<14) return;
    attrset(CA(CP_DIM));
    char div[256]; clip_utf8("── decodificação ─────────────────────────────────────────────────────",w-2,div,sizeof div);
    mvaddstr(y0+11,1,div);
    mvprintw(y0+12,1,"%2s  %-5s  %-2s  %-21s  %s","#","glifo","el","registro","essência (local)");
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
    const int cw=9,ch=7,left=3;
    int cols_vis=(w-left)/cw; if(cols_vis<1) cols_vis=1;
    int rows_vis=(h-2)/ch;   if(rows_vis<1) rows_vis=1;
    if(S.grid_c<S.grid_left) S.grid_left=S.grid_c;
    if(S.grid_c>=S.grid_left+cols_vis) S.grid_left=S.grid_c-cols_vis+1;
    if(S.grid_r<S.grid_top) S.grid_top=S.grid_r;
    if(S.grid_r>=S.grid_top+rows_vis) S.grid_top=S.grid_r-rows_vis+1;
    if(S.grid_left<0) S.grid_left=0;
    if(S.grid_top<0) S.grid_top=0;
    Art a; art_clear(&a,7,5);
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
/* Roda polar dinâmica: 24 elementos (ângulo) x 5 registros (anéis).
   Desenha os anéis e os pontos diretamente na tela, em vez de rasterizar
   um canvas fixo — assim a roda inteira cabe em qualquer terminal.     */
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
    wheel_ring(y0,vw,vh,4);                 /* contorno externo */
    if(S.wheel_reg!=4) wheel_ring(y0,vw,vh,S.wheel_reg);
    /* os 24 raios de 5 pontos formam os anéis visualmente */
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
    /* raio do elemento selecionado */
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
    /* legenda dos registros (do anel externo E ao interno A) */
    for(int r=4;r>=0;r--){
        int ly=g_wcy+(4-r)-2;
        attr_t at=(r==S.wheel_reg)?CA(CP_ACC)|A_BOLD:CA(CP_DIM);
        wheel_plot(y0,vw,vh,1,ly,REG_SHORT[r],at);
    }
    /* nomes dos 24 elementos em volta */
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
             ELEMENTS[S.wheel_el].voiced?"sonora":"surda");
    char lines[8][160];
    int n=wrap_text(ELEMENTS[S.wheel_el].essence,iw-2,lines,8);
    attrset(CA(CP_INK));
    for(int i=0;i<n&&13+i<h-1;i++) mvaddstr(y0+13+i,ix+1,lines[i]);
    attrset(CA(CP_DIM));
    if(h>2) mvaddnstr(y0+h-1,ix+1,"←→ som · ↑↓ registro",iw-2);
}
static LexEntry **lex_list=NULL;
static size_t lex_n=0, lex_cap=0, lex_cache_rev=(size_t)-1;
static void lex_snapshot(void){
    if(lex_cache_rev!=g_lex.rev){        /* só reagrupa/ordena quando mudou */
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
    snprintf(head,sizeof head,"%zu palavra(s)%s · Enter ver · a adicionar · d apagar · s salvar · l carregar",
             g_lex.count,g_lex.dirty?" *":"");
    char htmp[300]; clip_utf8(head,w-2,htmp,sizeof htmp);
    attrset(CA(CP_DIM));
    mvaddstr(y0,1,htmp);
    if(!lex_n){
        attrset(CA(CP_DIM));
        mvaddstr(y0+2,2,"(léxico vazio — pressione a para criar a primeira palavra)");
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
        mvaddstr(y0+1,2,"(sem glifos — vá à aba Texto e pressione i para digitar um texto)");
        return;
    }
    char tt[600]; clip_utf8(S.text,140,tt,sizeof tt);
    snprintf(lines[n++],160,"texto: %.140s",tt);
    snprintf(lines[n++],160,"glifos: %zu · idioma: %s · tema: %s",st.total,
             g_lang?"EN":"PT",THEMES[g_theme].name);
    lines[n++][0]=0;
    char b[128];
    bar(b,st.energy,20);
    snprintf(lines[n++],160,"densidade energética: %.3f [%.70s] %s",st.energy,b,
             energy_label(st.energy));
    bar(b,st.entropy/st.entropy_max,20);
    snprintf(lines[n++],160,"entropia: %.3f bits (%.1f%% do máximo) [%.70s]",
             st.entropy,100*st.entropy/st.entropy_max,b);
    lines[n++][0]=0;
    snprintf(lines[n++],160,"registros:");
    for(int r=0;r<5;r++){
        bar(b,st.total?(double)st.regs[r]/st.total:0,20);
        snprintf(lines[n++],160,"  %s %-22s [%.70s] %zu",REG_SHORT[r],REG_NAME[r],b,st.regs[r]);
    }
    lines[n++][0]=0;
    snprintf(lines[n++],160,"elementos:");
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
    mvaddstr(y0,1,"JOGO · adivinhe o glifo");
    attrset(CA(CP_DIM));
    mvprintw(y0,28,"acertos %d · sequência %d · recorde %d",G.score,G.streak,G.best);
    Art a; art_clear(&a,11,7); render_art(&a,G.q.el,G.q.reg);
    art_to_win(stdscr,y0+2,3,&a,G.q.reg);
    AzGlyph g={G.q.el,G.q.reg}; char gname[8]; glyph_name(&g,gname);
    attrset(CA(CP_INK)|A_BOLD);
    mvprintw(y0+2,18,"%s",quiz_prompt(&G.q));
    if(G.q.kind==QK_REG){ attrset(CA(CP_ACC)); mvprintw(y0+3,18,"glifo: %s",gname); }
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
    if(h>12) mvaddstr(y0+h-1,1,"1-4 ou clique responde · n próxima · r reinicia");
}
static const char *HELP_LINES[]={
 "ABAZITH ENGINE · TUI v" AZ_VERSION " — frontend ncurses",
 "do sistema Abazith (abazith.com)",
 "",
 "O sistema: 24 elementos sonoros, cada um com 5 registros",
 "(do físico A ao energético E), formando 120 glifos.",
 "Cada glifo é uma sílaba: o som do elemento mais a vogal",
 "do registro. Glifos procedurais e essências são heurísticas",
 "locais; os significados oficiais estão em abazith.com.",
 "",
 "NAVEGAÇÃO GLOBAL",
 "  1..7 / Tab / Shift-Tab   troca de painel",
 "                           (no painel Jogo, 1..4 responde)",
 "  L                        alterna heurística PT / EN",
 "  T                        alterna tema de cor",
 "                           (âmbar/ciano/verde/magenta/azul)",
 "  ?                        abre esta ajuda",
 "                          mouse: abas, glifos, roda e léxico",
 "  q                        sair (salva se houver alterações)",
 "",
 "PAINEL TEXTO (TRADUZIR)",
 "  i          editar o texto (UTF-8; ← → Home End Delete)",
 "  ← / →      rolar a faixa de glifos",
 "  ↑ / ↓      rolar a tabela (PgUp/PgDn também)",
 "  e / v      exportar SVG da palavra / sintetizar WAV",
 "",
 "PAINEL GRADE",
 "  setas      mover o cursor pelos 120 glifos",
 "  Home/End   ir ao primeiro/último elemento",
 "  Enter      abrir detalhes do glifo",
 "  e          exportar a grade completa em SVG",
 "",
 "PAINEL RODA",
 "  ← / →      escolher o elemento (24 sons)",
 "  ↑ / ↓      escolher o registro (5 anéis)",
 "  Enter      detalhes · e exportar a roda em SVG",
 "",
 "PAINEL LÉXICO",
 "  a / d      adicionar / apagar palavra",
 "  Enter      ver palavra em glifos",
 "  s / l      salvar / carregar .azlx (binário + CRC32)",
 "  PgUp/PgDn  rolar a lista · Home/End ir ao início/fim",
 "",
 "PAINEL ANÁLISE",
 "  ↑ / ↓      rolar · usa o texto do painel Texto",
 "",
 "PAINEL JOGO",
 "  1..4       responder a alternativa",
 "  mouse      clicar numa alternativa (após responder, avança)",
 "  n          próxima pergunta (após responder)",
 "  r          reiniciar placar",
 "",
 "MODOS DE EXECUÇÃO",
 "  ./abazith       TUI        ./abazith repl   REPL de texto",
 "  ./abazith help  ajuda      ./abazith selftest  testes",
 "  amb.: ABAZITH_LEX=<arquivo> · ABAZITH_LANG=pt|en",
 "        NO_COLOR=1 desliga as cores; autosave em ABAZITH_LEX",
 "",
 "SOBRE",
 "  F E R M I ∞ H A R T · contact@fermihart.com",
 "  github.com/fermihart · Licença BSD-3-Clause",
 "  Sistema Abazith: Samuel Alderson e Matt Garrett (abazith.com).",
 "  Créditos completos: AUTHORS · implementação local não oficial.",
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
    snprintf(right,sizeof right,"%s · %zu palavras%s · tema %s",
             g_lang?"EN":"PT",g_lex.count,g_lex.dirty?" *":"",THEMES[g_theme].name);
    if(27+(int)strlen(right)<=COLS) mvaddstr(0,COLS-(int)strlen(right),right);
    static const char *tabs[N_TABS]={"1 Texto","2 Grade","3 Roda","4 Léxico","5 Análise","6 Jogo","7 Ajuda"};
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
     "i editar · ←→ faixa · ↑↓ tabela · e SVG · v WAV · T tema · mouse · q sair",
     "setas mover · Enter detalhe · e grade.svg · T tema · mouse · q sair",
     "←→ elemento · ↑↓ registro · Enter detalhe · e roda.svg · T tema · q sair",
     "a adicionar · d apagar · Enter ver · s salvar · l carregar · T tema · q sair",
     "↑↓ rolar · análise do texto da aba Texto · T tema · q sair",
     "1-4 ou clique · n próxima · r reinicia · T tema · q sair",
     "↑↓ rolar · T tema · mouse · Tab painéis · q sair"};
    attrset(CA(CP_DIM));
    move(LINES-1,0); for(int i=0;i<COLS;i++) addch(' ');
    clip_utf8(keys[S.tab],COLS-2,tmp,sizeof tmp);
    mvaddstr(LINES-1,1,tmp);
    refresh();
}

/* ------------------------------------------------------------------ */
/* Teclas por painel                                                   */
/* ------------------------------------------------------------------ */
static void key_trans(int c){
    if(c=='i'){
        if(edit_line(2,8,S.text,sizeof S.text,COLS-9)){
            reparse();
            msg(1,"%zu glifo(s) gerados",S.word.n);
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
        if(!S.word.n){ msg(2,"nada para exportar"); return; }
        char path[256];
        if(prompt("arquivo SVG:","palavra.svg",path,sizeof path)){
            char title[600]; snprintf(title,sizeof title,"ABAZITH · %s",S.text);
            if(svg_word_file(&S.word,path,title)==0) msg(1,"SVG exportado: %s",path);
            else msg(2,"falha ao escrever %s",path);
        }
        redrawwin(stdscr);
    }
    else if(c=='v'){
        if(!S.word.n){ msg(2,"nada para sintetizar"); return; }
        char path[256];
        if(prompt("arquivo WAV:","som.wav",path,sizeof path)){
            FVec out={0};
            for(size_t i=0;i<S.word.n;i++){
                if(S.word.v[i].el<0){
                    for(int k=0;k<(int)(0.08*FS);k++) fv_push(&out,0);
                    continue;
                }
                synth_glyph(&out,S.word.v[i].el,S.word.v[i].reg);
            }
            if(wav_write(path,&out)==0) msg(1,"WAV: %.2f s -> %s",(double)out.n/FS,path);
            else msg(2,"falha ao escrever %s",path);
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
        if(prompt("arquivo SVG da grade:","grade.svg",path,sizeof path)){
            if(svg_grid_file(path)==0) msg(1,"grade dos 120 glifos -> %s",path);
            else msg(2,"falha ao escrever %s",path);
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
        if(prompt("arquivo SVG da roda:","roda.svg",path,sizeof path)){
            if(svg_wheel_file(path)==0) msg(1,"roda dos 24 sons -> %s",path);
            else msg(2,"falha ao escrever %s",path);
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
        if(prompt("nova palavra:","",word,sizeof word)&&word[0]){
            if(prompt("definição:","",def,sizeof def)){
                if(!def[0]) snprintf(def,sizeof def,"(sem definição)");
                lex_put(&g_lex,word,def);
                msg(1,"palavra criada: %s",word);
                lex_snapshot();
                for(size_t i=0;i<lex_n;i++)
                    if(!strcmp(lex_list[i]->word,word)){ S.lex_sel=(int)i; break; }
            }
        }
        redrawwin(stdscr);
    }
    else if(c=='d'){
        lex_snapshot();
        if(!lex_n){ msg(2,"léxico vazio"); return; }
        LexEntry *e=lex_list[S.lex_sel];
        char w[128]; snprintf(w,sizeof w,"%s",e->word);
        msg(0,"apagar '%s'? (s/n)",w);
        draw();
        timeout(-1);
        int k; do{ k=getch(); }while(k==ERR&&!g_quit);
        timeout(200);
        if(k=='s'||k=='S'){ lex_del(&g_lex,w); msg(1,"removida: %s",w); }
        else msg(0,"remoção cancelada");
    }
    else if(c=='s'){
        char path[256];
        if(prompt("salvar em:",g_lex_path,path,sizeof path)){
            if(lex_save(&g_lex,path)==0){
                snprintf(g_lex_path,sizeof g_lex_path,"%s",path);
                msg(1,"léxico salvo (%zu palavras): %s",g_lex.count,path);
            }
            else msg(2,"falha ao salvar");
        }
        redrawwin(stdscr);
    }
    else if(c=='l'){
        char path[256];
        if(prompt("carregar de:",g_lex_path,path,sizeof path)){
            long r=lex_load(&g_lex,path);
            if(r>=0){ msg(1,"%ld palavra(s) carregadas",r); S.lex_sel=0; S.lex_top=0; }
            else msg(2,"falha ao carregar (código %ld)",r);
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
            msg(1,"roda: %s · %s",ELEMENTS[be].name,REG_NAME[br]);
            if(dbl||same) popup_glyph(S.wheel_el,S.wheel_reg);
        }
        return;
    }
    if(S.tab==TAB_GAME){
        int y0=2;
        int row=my-(y0+5);
        if(mx>=17&&row>=0&&row<4){
            if(G.chosen>=0) game_new();   /* já respondeu: clique avança */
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
/* Comando `day`: usa o rasterizador de caracteres (definido acima).   */
/* ------------------------------------------------------------------ */
static int cmd_day(int argc,char **argv){
    int y,m,d; day_today(&y,&m,&d);
    if(argc>1){
        const char *s=argv[1]; bool ok=strlen(s)==8;
        for(int i=0;i<8&&ok;i++) if(!isdigit((unsigned char)s[i])) ok=false;
        if(!ok){ printf("uso: day [AAAAMMDD]\n"); return 1; }
        y=(s[0]-'0')*1000+(s[1]-'0')*100+(s[2]-'0')*10+(s[3]-'0');
        m=(s[4]-'0')*10+(s[5]-'0');
        d=(s[6]-'0')*10+(s[7]-'0');
    }
    day_from_date(y,m,d);
    int el=day_el,reg=day_reg;
    const Element *e=&ELEMENTS[el];
    AzGlyph g={el,reg}; char nm[8]; glyph_name(&g,nm);
    printf("  ABAZITH · elemento do dia %04d-%02d-%02d\n",y,m,d);
    Art a; art_clear(&a,11,7); render_art(&a,el,reg);
    for(int r=0;r<a.h;r++){
        printf("  ");
        for(int c=0;c<a.w;c++)
            fputs(a.v[r][c]==1?"██":a.v[r][c]==2?"░░":"  ",stdout);
        putchar('\n');
    }
    printf("  %s · %s · glifo %s\n",e->name,REG_NAME[reg],nm);
    printf("  /%s/ · %s %s\n",e->ipa,MANNER_NAME[e->manner],e->voiced?"sonora":"surda");
    printf("  essência: %s\n",e->essence);
    printf("  formas:");
    for(int r=0;r<5;r++){ AzGlyph gg={el,r}; char n2[8]; glyph_name(&gg,n2); printf(" %s",n2); }
    printf("\n");
    return 0;
}

/* ------------------------------------------------------------------ */
/* Loop principal da TUI                                               */
/* ------------------------------------------------------------------ */
static int tui_run(void){
    if(!isatty(STDIN_FILENO)||!isatty(STDOUT_FILENO)){
        fprintf(stderr,"a TUI precisa de um terminal interativo (use ./abazith repl)\n");
        return 1;
    }
    g_quit=0;
    day_refresh();
    setlocale(LC_ALL,"");
    ESCDELAY=25;
    long lr=g_lex_load_rc;   /* carga feita no main; -1 se o arquivo não existia */
    snprintf(S.text,sizeof S.text,"abazith");
    reparse();
    S.wheel_el=EL_R; S.wheel_reg=REG_E;
    unsetenv("LINES"); unsetenv("COLUMNS");  /* usa o tamanho real do terminal */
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
    if(lr==-1) msg(0,"bem-vindo · elemento do dia: %s %s · 1..7 navega · i edita · T tema · mouse · q sai",
                   ELEMENTS[day_el].name,REG_SHORT[day_reg]);
    else if(lr>=0) msg(1,"léxico carregado: %ld palavra(s) de %s",lr,g_lex_path);
    else msg(2,"aviso: falha ao carregar %s (código %ld) — arquivo preservado",
             g_lex_path,lr);
    for(;;){
        if(g_quit) break;
        if(LINES<18||COLS<64){
            erase();
            attrset(CA(CP_ERR));
            mvprintw(LINES/2,2,"terminal muito pequeno (%dx%d) — mínimo 64x18 · q sai",COLS,LINES);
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
        if(c=='L'){ g_lang^=1; reparse(); msg(1,"heurística: %s",g_lang?"EN (inglês)":"PT (português)"); continue; }
        if(c=='T'){
            if(!g_color) msg(2,"terminal sem cores");
            else { g_theme=(g_theme+1)%N_THEMES; apply_theme(g_theme); msg(1,"tema: %s",THEMES[g_theme].name); }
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
            printf("léxico salvo em %s (%zu palavras)\n",g_lex_path,g_lex.count);
        else { fprintf(stderr,"falha ao salvar %s\n",g_lex_path); rc=1; }
    }
    free(lex_list); lex_list=NULL; lex_n=lex_cap=0;
    aw_free(&S.word);
    printf("até a próxima radiação.\n");
    return rc;
}

/* ------------------------------------------------------------------ */
/* 12. Entrada: TUI por padrão; REPL/CLI conforme argumentos           */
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
    /* 'load' explícito controla a própria carga: não faz sentido importar
       o léxico padrão e depois mesclar o arquivo pedido nele. */
    bool skip_autoload=(argc>1&&!strcmp(argv[1],"load"));

    g_lex_load_rc=skip_autoload ? -1 : lex_load(&g_lex,g_lex_path);
    if(!skip_autoload&&g_lex_load_rc<-1&&!tui_mode)
        fprintf(stderr,"aviso: falha ao carregar %s (código %ld) — arquivo preservado\n",
                g_lex_path,g_lex_load_rc);

    int rc=0;
    if(argc==1){
        if(tui_mode) rc=tui_run();
        else rc=repl_loop();       /* entrada canalizada: modo texto */
    } else {
        rc=dispatch(argc-1,argv+1);
        if(rc==99) rc=0;
    }

    /* CLI e REPL persistem aqui; a TUI salva dentro de tui_run(),
       depois de endwin(), para poder mostrar mensagens no terminal. */
    if(!tui_mode&&g_lex.dirty){
        if(lex_save(&g_lex,g_lex_path)==0)
            printf("léxico salvo em %s (%zu palavras)\n",g_lex_path,g_lex.count);
        else {
            fprintf(stderr,"falha ao salvar %s\n",g_lex_path);
            if(!rc) rc=1;
        }
    }
    if(repl_mode) printf("até a próxima radiação.\n");

    lex_free(&g_lex);
    return rc;
}
