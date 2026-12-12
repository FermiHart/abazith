<div align="center">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
  <img src="assets/hero-dark.svg" alt="ABAZITH ENGINE" width="100%">
</picture>
</div>

<div align="center">
  <img src="assets/badge-c11.svg" alt="C11 · ncursesw">
  <img src="assets/badge-tests.svg" alt="52 tests · ASan/UBSan">
  <img src="assets/badge-glyphs.svg" alt="120 glyphs · 24 × 5">
  <img src="assets/badge-license.svg" alt="BSD-3-Clause">
</div>

<br>

<div align="center">
  <sub><b>NON-OFFICIAL</b> · local implementation of the <a href="https://abazith.com/">Abazith</a> system, created by Samuel Alderson and Matt Garrett</sub>
</div>

<div align="center">
  <a href="https://fermihart.github.io/abazith/"><b>▶ live playground</b></a>
</div>

---

> **The wheel is not an alphabet: it is an instrument.**
> The angle is the sound — 24 elements. The radius is the register — 5 layers, from physical to
> energetic. Each glyph is a syllable. 24 × 5 = 120. The glyph outlines follow the
> official chart of [abazith.com](https://abazith.com/) — the same drawing on the wheel, the grid, the
> playground and the TUI.

## The wheel

<div align="center">
  <img src="assets/wheel.svg" width="620" alt="the wheel of the 24 elements in 5 registers">
</div>

## One glyph, five registers

<div align="center">
  <img src="assets/registers.svg" width="760" alt="the element R in the five registers">
</div>

The same sound in five moods. `A` is the physical, `U` the veiled physical, `·` the general,
`I` the embodied energetic and `E` the energetic. The glyph `RO` sits outside the
spectrum: it carries the physical **and** the energetic at the same time.

## The 120 glyphs

<img src="assets/grid.svg" width="100%" alt="grid of the 120 glyphs: 24 elements by 5 registers">

## Play now

<img src="assets/terminal.svg" width="100%" alt="terminal: translate and day">

```bash
make                            # build
./abazith                       # TUI (7 tabs, mouse, themes)
./abazith quiz 5                # terminal game
./abazith html abazith.html      # interactive playground in the browser
```

## The living TUI

Real captures of the interface (ncurses), frame by frame:

<div align="center">
<table>
<tr>
<td align="center"><img src="assets/tui-tabs.gif" width="440" alt="tab navigation"><br><sub><b>navigation</b> · 1..7 switches tab · T switches theme</sub></td>
<td align="center"><img src="assets/tui-wheel.gif" width="440" alt="polar wheel"><br><sub><b>the wheel</b> · ←→ sound · ↑↓ register · Enter details</sub></td>
</tr>
<tr>
<td align="center"><img src="assets/tui-game.gif" width="440" alt="game tab"><br><sub><b>the game</b> · 1..4 answers · n next</sub></td>
<td align="center"><img src="assets/tui-text.gif" width="440" alt="text and analysis"><br><sub><b>text → analysis</b> · i edits · 5 analyzes</sub></td>
</tr>
</table>
</div>

<details>
<summary><b>All commands</b></summary>

```text
help                              this help
version                           version and modes
about                             author, contact, license and credits
tui                               opens the ncurses interface
repl                              opens the text REPL
lang pt|en                        language heuristic
translate <text>                  text -> glyphs
decode <word>                     glyphs + registers + essences
info <element|glyph>              details (e.g.: R, RE, THU)
analyze <text>                    energy, entropy, histogram
create <word> [definition]        adds a word to the lexicon
words                             lists the lexicon
find <word>                       searches the lexicon
forget <word>                     removes from the lexicon
save [file.azlx]                  saves the lexicon (binary+CRC32)
load [file.azlx]                  loads/imports the lexicon
svg word <text> <file> | grid <file> | wheel <file>
wav <text> <file.wav>              synthesizes the word sound
spell <text>                      phonetic reading of the glyphs
day [YYYYMMDD]                    element of the day (art + essence)
quiz [rounds] [--seed N]           game: guess elements
html [file.html]                  interactive playground
bench                             engine micro-benchmarks
selftest                          internal test battery
quit | exit                       closes the REPL
```

</details>

## Build

Requires `ncursesw`:

```bash
make          # builds ./abazith
make test     # runs the selftest (52 checks)
make asan     # AddressSanitizer + UBSan
make playground
```

Debian/Ubuntu: `sudo apt install libncurses-dev` · Fedora: `sudo dnf install ncurses-devel`

Environment variables: `ABAZITH_LEX=<file>` (lexicon), `ABAZITH_LANG=pt|en`,
`NO_COLOR=1` (disables colors).

## Layout

| path | role |
|---|---|
| `abazith.c` | complete engine in a single file (G2P, SVG, DSP, lexicon, quiz, TUI) |
| `abazith_glyphs.h` | the 120 official glyph outlines (abazith.com chart) |
| `assets/` | README art, generated by the engine itself |
| `Makefile` | build, tests, sanitizers and playground |
| `AUTHORS` | credits for the original system and the local implementation |
| `LICENSE` | BSD-3-Clause |

## Authors

- **Abazith system (original concept):** Samuel Alderson and Matt Garrett · <https://abazith.com/>
- **Local implementation (ABAZITH ENGINE):** F E R M I ∞ H A R T · contact@fermihart.com · <https://github.com/fermihart>

Full credits in [`AUTHORS`](AUTHORS).

## License

The code of this implementation is distributed under **BSD-3-Clause** (full
text in [`LICENSE`](LICENSE)). The license covers the code of this
implementation, not the Abazith system or its intellectual property, which
remains with its creators.

<div align="center"><sub>made for study and contemplation · ∞</sub></div>
