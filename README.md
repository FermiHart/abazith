<div align="center">
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
  <img src="assets/hero-dark.svg" alt="ABAZITH ENGINE" width="100%">
</picture>
</div>

<div align="center">
  <img src="assets/badge-c11.svg" alt="C11 · ncursesw">
  <img src="assets/badge-tests.svg" alt="52 testes · ASan/UBSan">
  <img src="assets/badge-glyphs.svg" alt="120 glifos · 24 × 5">
  <img src="assets/badge-license.svg" alt="BSD-3-Clause">
</div>

<br>

<div align="center">
  <sub><b>NÃO OFICIAL</b> · implementação local do sistema <a href="https://abazith.com/">Abazith</a>, criado por Samuel Alderson e Matt Garrett</sub>
</div>

<div align="center">
  <a href="https://fermihart.github.io/abazith/"><b>▶ playground ao vivo</b></a>
</div>

---

> **A roda não é um alfabeto: é um instrumento.**
> O ângulo é o som — 24 elementos. O raio é o registro — 5 camadas, do físico ao
> energético. Cada glifo é uma sílaba. 24 × 5 = 120.

## A roda

<div align="center">
  <img src="assets/wheel.svg" width="620" alt="a roda dos 24 elementos em 5 registros">
</div>

## Um glifo, cinco registros

<div align="center">
  <img src="assets/registers.svg" width="760" alt="o elemento R nos cinco registros">
</div>

O mesmo som em cinco humores. `A` é o físico, `U` o físico velado, `·` o geral,
`I` o energético encarnado e `E` o energético. O glifo `RO` fica fora do
espectro: carrega o físico **e** o energético ao mesmo tempo.

## Os 120 glifos

<img src="assets/grid.svg" width="100%" alt="grade dos 120 glifos: 24 elementos por 5 registros">

## Jogue agora

<img src="assets/terminal.svg" width="100%" alt="terminal: translate e day">

```bash
make                            # compila
./abazith                       # TUI (7 abas, mouse, temas)
./abazith quiz 5                # jogo no terminal
./abazith html abazith.html      # playground interativo no navegador
```

## A TUI viva

Capturas reais da interface (ncurses), quadro a quadro:

<div align="center">
<table>
<tr>
<td align="center"><img src="assets/tui-tabs.gif" width="440" alt="navegação entre abas"><br><sub><b>navegação</b> · 1..7 troca de aba · T troca o tema</sub></td>
<td align="center"><img src="assets/tui-wheel.gif" width="440" alt="roda polar"><br><sub><b>a roda</b> · ←→ som · ↑↓ registro · Enter detalha</sub></td>
</tr>
<tr>
<td align="center"><img src="assets/tui-game.gif" width="440" alt="aba jogo"><br><sub><b>o jogo</b> · 1..4 responde · n próxima</sub></td>
<td align="center"><img src="assets/tui-text.gif" width="440" alt="texto e análise"><br><sub><b>texto → análise</b> · i edita · 5 analisa</sub></td>
</tr>
</table>
</div>

<details>
<summary><b>Todos os comandos</b></summary>

```text
help                              esta ajuda
version                           versão e modos
about                             autor, contato, licença e créditos
tui                               abre a interface ncurses
repl                              abre o REPL de texto
lang pt|en                        heurística de idioma
translate <texto>                 texto -> glifos
decode <palavra>                  glifos + registros + essências
info <elemento|glifo>             detalhes (ex.: R, RE, THU)
analyze <texto>                   energia, entropia, histograma
create <palavra> [definição]       cria palavra no léxico
words                             lista o léxico
find <palavra>                    busca no léxico
forget <palavra>                  remove do léxico
save [arquivo.azlx]               salva léxico (binário+CRC32)
load [arquivo.azlx]               carrega/importa léxico
svg word <texto> <arq> | grid <arq> | wheel <arq>
wav <texto> <arquivo.wav>          sintetiza o som da palavra
spell <texto>                     leitura fonética dos glifos
day [AAAAMMDD]                    elemento do dia (arte + essência)
quiz [rodadas] [--seed N]          jogo: adivinhe elementos
html [arquivo.html]               playground interativo
bench                             micro-benchmarks do motor
selftest                          bateria de testes internos
quit | sair | exit                encerra o REPL
```

</details>

## Compile

Requer `ncursesw`:

```bash
make          # gera ./abazith
make test     # roda o autoteste (52 verificações)
make asan     # AddressSanitizer + UBSan
make playground
```

Debian/Ubuntu: `sudo apt install libncurses-dev` · Fedora: `sudo dnf install ncurses-devel`

Variáveis: `ABAZITH_LEX=<arquivo>` (léxico), `ABAZITH_LANG=pt|en`,
`NO_COLOR=1` (desliga cores).

## Estrutura

| caminho | papel |
|---|---|
| `abazith.c` | motor completo em um único arquivo (G2P, SVG, DSP, léxico, quiz, TUI) |
| `assets/` | arte do README, gerada pelo próprio motor |
| `Makefile` | build, testes, sanitizadores e playground |
| `AUTHORS` | créditos do sistema original e da implementação local |
| `LICENSE` | BSD-3-Clause |

## Autores

- **Sistema Abazith (conceito original):** Samuel Alderson e Matt Garrett · <https://abazith.com/>
- **Implementação local (ABAZITH ENGINE):** F E R M I ∞ H A R T · contact@fermihart.com · <https://github.com/fermihart>

Créditos completos em [`AUTHORS`](AUTHORS).

## Licença

O código desta implementação é distribuído sob **BSD-3-Clause** (texto
completo em [`LICENSE`](LICENSE)). A licença cobre o código desta
implementação, não o sistema Abazith nem sua propriedade intelectual, que
permanece com seus criadores.

<div align="center"><sub>feito para estudo e contemplação · ∞</sub></div>
