# ABAZITH ENGINE

Implementação local **NÃO OFICIAL**, em C11, do sistema **Abazith**
(<https://abazith.com/>), criado por **Samuel Alderson** e **Matt Garrett**:
24 elementos sonoros × 5 registros = **120 glifos**.

- **Implementação local:** F E R M I ∞ H A R T
- **Contato:** contact@fermihart.com
- **GitHub:** <https://github.com/fermihart>
- **Licença:** BSD-3-Clause (texto completo em [`LICENSE`](LICENSE))

> Os conceitos, nomes, glifos e significados do sistema Abazith pertencem aos
> seus criadores. Esta licença cobre o código desta implementação local.

## Compilar

Requer `ncursesw`:

```bash
make              # gera ./abazith
make test         # roda o autoteste
make asan         # build com AddressSanitizer + UBSan
make playground   # gera abazith.html (interativo)
```

Debian/Ubuntu: `sudo apt install libncurses-dev` · Fedora: `sudo dnf install ncurses-devel`

## Usar

```bash
./abazith                    # TUI ncurses (7 abas, mouse, temas)
./abazith repl               # REPL de texto
./abazith help               # lista de comandos
./abazith translate "casa e caça"
./abazith spell "ABAZITH"
./abazith day                # elemento do dia
./abazith quiz 5             # jogo no terminal
./abazith html abazith.html  # playground no navegador
./abazith bench              # micro-benchmarks
./abazith selftest           # bateria de testes internos
```

Variáveis: `ABAZITH_LEX=<arquivo>` (léxico), `ABAZITH_LANG=pt|en`,
`NO_COLOR=1` (desliga cores).

## O que tem aqui

- modelo dos 24 elementos × 5 registros, com glifos procedurais (SVG e arte de terminal)
- G2P heurístico para português e inglês
- síntese DSP de áudio (formantes, fricativas, plosivas) → WAV
- léxico persistente em hash table com CRC32 e arquivo atômico
- analisador (densidade energética, entropia, histograma)
- TUI ncurses com roda polar, grade dos 120 glifos, editor UTF-8, popups e mouse
- quiz (CLI + aba Jogo), elemento do dia e playground HTML autocontido
- autoteste com fuzz, corrupção de arquivo e centenas de casos internos

## Estrutura

| arquivo | papel |
|---|---|
| `abazith.c` | motor completo em um único arquivo (G2P, SVG, DSP, léxico, quiz, TUI) |
| `Makefile` | build, testes, sanitizadores e playground |
| `AUTHORS` | créditos do sistema original e da implementação local |
| `LICENSE` | BSD-3-Clause |
| `.gitignore` / `.editorconfig` | higiene do repositório |

## Autores

- **Sistema Abazith (conceito original):** Samuel Alderson e Matt Garrett · <https://abazith.com/>
- **Implementação local (ABAZITH ENGINE):** F E R M I ∞ H A R T · contact@fermihart.com · <https://github.com/fermihart>

Créditos completos em [`AUTHORS`](AUTHORS).

## Licença

O código desta implementação é distribuído sob **BSD-3-Clause** (texto
completo em [`LICENSE`](LICENSE)). A licença cobre o código desta
implementação, não o sistema Abazith nem sua propriedade intelectual, que
permanece com seus criadores.

Feito para estudo e contemplação. ∞
