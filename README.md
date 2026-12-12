# Squares of integer distance graphs with one extra step

[中文摘要](RESULTS.zh-CN.md) · [Proof and theorem index](PROOF.md) · [Prior work and search limits](PRIORITY.md) · [Lean signatures](verification/statements.txt)

For integers $2\le m<a$, join two integers if their absolute difference belongs to $\{1,\ldots,m,a\}$. How many colors are needed if vertices one or two edges apart must have distinct colors?

This is the **second family** in [Benmedjdoub, Sopena and Bouchemakh, §6, p. 12](https://arxiv.org/pdf/1602.09111#page=12). We give a **partial solution** with exact formulas for a full initial range and a full tail, a complete answer at $m=2$, and a sharp criterion for attaining a multicoloring bound. Intermediate cases remain. The results have Lean 4 proofs. The priority review is provisional.

Write
$$L=2m+1,\qquad K=L+2,\qquad n=a+m+1,\qquad t=\lfloor(n-1)/L\rfloor.$$

Use $\chi$ for the chromatic number of the square. All bounds apply to colorings of the entire integer line. The lower bounds allow arbitrary, including nonperiodic, assignments unless a period is expressly required.

## Exact values

**Initial range.** For every $m$ and $m<a\le 7m+4$, equivalently $L<n\le4L+1$, use the following table. [`square_initial`](Spike/Bands.lean#L85) proves the complete table against the original graph.

| $n$ | $\chi$ |
|---|---|
| $L+1$ | $K$ |
| $L+2$ through $2L$ | $n$ |
| $2L+1$ | $(3L+3)/2$ |
| $2L+2$ | $\lceil(4L+5)/3\rceil$ |
| $2L+3$ | $K$ |
| $2L+4$ through $3L+2$ | $\lceil n/2\rceil$ |
| $3L+3$ | $\lceil(5L+6)/4\rceil$ |
| $3L+4$ | $\lceil(7L+11)/6\rceil$ |
| $3L+5$ | $K$ |
| $3L+6$ through $4L+1$ | $\lceil n/3\rceil$ |

**Tail.** Whenever $n+1\ge LK$, the answer is $K$ for $n\bmod K\in\{0,K-1\}$ and $K+1$ otherwise. The same rule holds earlier whenever $n\bmod K\le\lfloor n/K\rfloor$ or the residue is $K-1$. The $K$ criterion is known from the original paper. The issue is sufficiency of one more color. See [`stable_exact` and `square_tail`](Spike/Classify.lean#L67).

**Two short steps.** For $m=2$ and all $a\ge3$, the answer is 7 if $a\bmod7\in\{3,4\}$, 10 if $a=7$, 9 if $a\in\{6,8,9,14\}$, and 8 otherwise. See [`square_two`](Spike.lean#L14). See the [priority caveat](PRIORITY.md) about Holub and Hofman.

**Further regions.** If $tK\le n$, then $\chi=\lceil n/t\rceil$. If $t\ge3$, $n=tL+1$ and $(t-1)K\le n$, then $\chi=\lceil n/(t-1)\rceil$. Requiring the shift $n$ to be a period gives a separate exact test for every valid input. A $k$-coloring with this period exists precisely when $n\le k\lfloor n/K\rfloor$. See [`window_exact`, `boundary_exact` and `period_iff`](Spike/Classify.lean).

## Why the window bound can fail

Give each vertex $b$ distinct colors from a palette of size $k$, with disjoint sets on adjacent vertices of the square. An interval of $n$ vertices contains each color at most $t$ times. Hence $nb\le kt$.

* If $tK\le n$, this inequality is **necessary and sufficient for every** $b,k$. At equality each vertex's color set repeats after $n$ steps.
* If $n<tK$, every assignment satisfies the stronger inequality
  $$ (2n+1)nb+k\le k(2n+1)t. $$
  Thus increasing the multiplicity cannot remove the obstruction.

The proof slides an interval one vertex at a time. If a color met its capacity in every window, the entering and leaving incidences would agree. Two repetitions force two additional excluded separations. See [`square_dichotomy`](Spike/SquareFold.lean#L32) and [`equality_rigid`](Spike/Windows.lean#L158).

## What remains

[`answer`](Spike.lean#L29) is an executable partial classifier. Every `some k` carries the guarantee proved by `answer_sound`. A valid input returning `none` must have $m\ge3$, $7m+4<a$, $a+m+2<(2m+1)(2m+3)$ and satisfy two additional inequalities in [`missing_region`](Spike.lean#L75). For example, `answer 3 28 = none` is itself checked. This describes our coverage only. It makes no claim about whether someone else knows the value there.

## Reproduce

Use [Lean 4.36.0](lean-toolchain) and its bundled Std and Lake. The [manifest](lake-manifest.json) has no external packages. Python 3.12 with its standard library was used for the check driver.

```sh
python verify.py
```

The driver creates a clean temporary project, checks the source inventory, builds, prints every public theorem's type and axioms, audits every local declaration and replays the root module with its imports in a fresh kernel environment. To replace the local logs add `--record`. Direct commands are below.

```sh
lean --version
lake --version
lake build
lake env lean Statements.lean
lake env lean Audit.lean
lake env leanchecker --fresh --verbose Spike
```

The recorded run passed [build](verification/build.txt), [52 public theorem checks](verification/statements.txt), [19 modules and 793 declarations](verification/axioms.txt), and [fresh replay](verification/replay.txt). The 760 theorem declarations in the audit include private and generated proofs. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. [SHA-256 input inventory](verification/sha256.txt) uses LF line endings. To query the classifier after building, put `import Spike` and, on the next line, `#eval Spike.answer 3 28` in a Lean file and run it under `lake env lean`.

AI-assisted mathematical work. The kernel checks the stated mathematics. Literature priority and the interpretation of the research question require separate review.
