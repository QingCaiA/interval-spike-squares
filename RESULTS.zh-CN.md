# 连续短步长与一个额外步长的整数距离图

**本轮给出原问题的部分解。** 任取整数 $2\le m<a$，在整数轴上，两个点的绝对差属于 $\{1,\ldots,m,a\}$ 时连边。相距一步或两步的不同点均须异色。目标是求最少颜色数 $\chi$。证明中的下界允许不具备周期的着色。

[2016 年原文第 6 节](https://arxiv.org/pdf/1602.09111#page=12)列出两个图族。QingCaiA 先前的 [triangular-distance-squares](https://github.com/QingCaiA/triangular-distance-squares) 处理第一族，本轮处理第二族。原文已经知道何时能用 $2m+3$ 色，其他情形给出 $2m+4$ 至 $4m+2$ 的区间。

令 $L=2m+1$、$K=L+2$、$n=a+m+1$、$t=\lfloor(n-1)/L\rfloor$。这里 $n$ 是观察窗口的长度，图本身有无限多个顶点。

## 已经确定的范围

**所有 $m<a\le7m+4$ 的合法参数**均由下表给出精确答案。[Lean 原图定理](Spike/Bands.lean#L85)调用同文件中的分段函数 `initial`。表中 $\lceil x\rceil$ 表示向上取整。

| 窗口长度 $n$ | 最少颜色数 |
|---|---|
| $L+1$ | $K$ |
| $L+2\le n\le2L$ | $n$ |
| $2L+1$ | $(3L+3)/2$ |
| $2L+2$ | $\lceil(4L+5)/3\rceil$ |
| $2L+3$ | $K$ |
| $2L+4\le n\le3L+2$ | $\lceil n/2\rceil$ |
| $3L+3$ | $\lceil(5L+6)/4\rceil$ |
| $3L+4$ | $\lceil(7L+11)/6\rceil$ |
| $3L+5$ | $K$ |
| $3L+6\le n\le4L+1$ | $\lceil n/3\rceil$ |

**长步长区间。** 只要 $n+1\ge LK$，当 $n$ 除以 $K$ 的余数为 $0$ 或 $K-1$ 时，答案是 $K$，其余情况恰为 $K+1$。在此区间之前，若余数不超过 $\lfloor n/K\rfloor$，同样的规则也成立。[证明](Spike/Classify.lean#L67)给出充分阈值，未证明阈值最优。

**$m=2$ 的全部情形。** [`square_two`](Spike.lean#L14) 证明，$a$ 除以 7 余 3 或 4 时需要 7 色，$a=7$ 时需要 10 色，$a$ 属于 $\{6,8,9,14\}$ 时需要 9 色，其他情况需要 8 色。

**其他可判定范围。** 当 $tK\le n$ 时答案是 $\lceil n/t\rceil$。当 $t\ge3$、$n=tL+1$ 且 $(t-1)K\le n$ 时答案是 $\lceil n/(t-1)\rceil$。若额外要求平移 $n$ 后颜色不变，则存在 $k$ 色方案的充要条件是 $n\le k\lfloor n/K\rfloor$。详见[分类定理](Spike/Classify.lean)。

## 为什么有些参数无法达到计数下界

[原图与禁距的双向证明](Spike/Graph.lean)表明，所有禁止同色的正距离恰为 $[1,L-1]$、$[n-L,n-1]$ 以及孤立的 $2n-L-1$。

推广到每点分配 $b$ 种互异颜色、相距一两步的点不能共享颜色。每段连续 $n$ 个位置中，一种颜色最多出现 $t$ 次。若总共可用 $k$ 种颜色，必有 $nb\le kt$。

* 当 $tK\le n$ 时，这条不等式对任意 $b,k$ 也是充分条件。等号成立时，每点的颜色集合在平移 $n$ 后不变。
* 当 $n<tK$ 时，所有方案都满足更强的限制 $(2n+1)nb+k\le k(2n+1)t$。

关键在于把窗口逐次右移一格。如果某种颜色在连续 $2n+1$ 个窗口都出现了 $t$ 次，每次滑入和滑出的位置对这种颜色的使用情况必然一致。把重复的三个区块放在一起，就能用孤立禁距排除两种短间隔之一，并配合另一段禁距，迫使同色点至少间隔 $K$。因此在第二种情形下，每种颜色在这些窗口中合计至少少出现一次。详见[多重着色定理](Spike/SquareFold.lean#L32)、[取等刚性](Spike/Windows.lean#L158)和[分情形证明导读](PROOF.md)。

## 未覆盖范围与验收

[`answer`](Spike.lean#L29) 返回 `some k` 时，`answer_sound` 保证该值是原图的精确答案。对合法参数，返回 `none` 必须满足 $m\ge3$、$7m+4<a$、$a+m+2<(2m+1)(2m+3)$，以及 [`missing_region`](Spike.lean#L75) 列出的额外限制。`uncovered_example` 证明函数对 $(3,28)$ 返回 `none`。本轮没有确定该图的色数。

本项目使用 Lean 4.36.0 自带的 Std，无外部包。运行 `python verify.py` 会重新创建干净目录并复验。[构建日志](verification/build.txt)、[52 条公开定理的类型与公理](verification/statements.txt)、[19 个模块全部 793 项声明的审计](verification/axioms.txt)和[内核重放](verification/replay.txt)均通过。公开定理中，41 条使用全部三项允许的标准公理，8 条使用 `propext` 和 `Quot.sound`，3 条不依赖公理。审计未发现自设公理。

**查新边界。** 最早找到的 [HAL 归档副本](https://www.academia.edu/91395006/2_DISTANCE_Colorings_of_Integer_Distance_Graphs)标有 2016 年 2 月 28 日提交，[arXiv](https://arxiv.org/abs/1602.09111) 于 2 月 29 日收到稿件。未核实首次公开可见的准确时刻。只确认了一组直接处理原题的独立工作。[2023 年 Holub 与 Hofman 论文](https://doi.org/10.1016/j.amc.2023.127855)的公开段落显示，作者在同一图族中主要研究混合分离要求，未把它计为独立推进全 2 序列的第二篇论文。全文访问受限。选择本题的依据是能对原问题给出整段公式和一般结构定理。[逐项查新报告](PRIORITY.md)区分已知数学结论、可能的新结果、证明方法及形式化先例。本轮不主张全球首创。
