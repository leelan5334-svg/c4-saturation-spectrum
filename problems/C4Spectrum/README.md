# 四环饱和图的边数谱

[连续初段](有限区间.md) · [相邻边数之差与最小值](缺口与最小值.md) · [顶点替换](顶点替换.md) · [替换类的完整谱](替换类的完整谱.md) · [加点与递归](加点与递归.md) · [英文稿](output/pdf/saturation-intervals.pdf) · [TeX 源码](paper/saturation-intervals.tex) · [复现说明](paper/README.md) · [Lean 入口](lean/C4Spectrum.lean) · [全量核验](verification/full.txt) · [文献核对](references/README.md)

固定 $n$ 个点，图中没有四环，补上任一条缺边就产生四环。这样的图能有多少条边？记所有可达边数组成的集合为 $\mathcal S(n)$，其最大值是 $e(n)=\operatorname{ex}(n,C_4)$。当 $n\ge5$ 时，最小值是 $b(n)=\lfloor(3n-5)/2\rfloor$。记从最小值开始的最长连续整数区间为 $[b(n),J(n)]$。

## 一般点数的两个界

**从下端出发，首项常数已经确定。** 对每个 $n\ge3393$，取不超过 $\sqrt n$ 的最大素数幂 $q$，则
$$
\boxed{\quad J(n)\ge\left\lfloor\frac{3(n-1)+q^3-3q^2-2q+4}2\right\rfloor .\quad}
$$
由素数定理与两步路计数给出的 $e(n)\le n(1+\sqrt{4n-3})/4$，可得 $J(n)\sim e(n)\sim n^{3/2}/2$。例如 $n=3393$，上式保证从 5087 条到 75262 条边逐一可达，实际构造还可到 78069 条。

**任何一段缺口都有上界。** 对每个 $n\ge5$，若 $a<b$ 是 $\mathcal S(n)$ 的相邻两项，则
$$
\boxed{\qquad (b-a)^2+3\le n.\qquad}
$$
这个界来自把一个点改成叶子后再补边，详见[证明](缺口与最小值.md)。结合已有稳定性定理，最大相邻差 $D(n)$ 满足 $1/2\le\limsup D(n)/\sqrt n\le1$。所以不能对所有 $n$ 把量级改为 $o(\sqrt n)$。**一般点数的完整边数谱和最优门槛仍未确定。**

## 射影平面点数附近

设 $q$ 是素数幂，$N=q^2+q+1,\ E=q(q+1)^2/2$。以下各行都是从最小值开始、没有缺口的保证右端，满足多个条件时取较大者。

| 点数和条件 | $J$ 的下界 | 依据 |
|---|---|---|
| $N-d$，$q\ge59,\ 0\le d\le q$ | $E-(q+1)d-q$ | [保留列和删点](有限区间.md) |
| $N$，$q\ge59$ | $E-q+2$，另有 $E$ | [两个端点](lean/C4Spectrum/EndCap.lean) |
| $N+h$，$q\ge64,\ 1\le h\le q$ | $E+2h+e(h)$ | [小图递归](加点与递归.md) |
| $N+h$，$q\ge59,\ 1\le h\le q$ | $E+\min\{\lfloor(h+1)^2/2\rfloor,q+\lfloor(h+2)/2\rfloor\}$ | [成对分配](顶点替换.md) |
| $N+h$，$q\ge59,\ h\ge1,\ q\ge\lfloor(h+1)(h+6)/6\rfloor$ | $E+M(q,h+1)$，见下式 | [合并三元组](替换类的完整谱.md) |
| $N+h$，$q\ge59,\ a\ge5$ 为素数幂，$a^2\le q,\ h\ge a+3$ | [式 (3) 的显式右端](顶点替换.md)，无须 $h\le q$ | [双有限域](lean/C4Spectrum/Pencil.lean) |

- 对 $N$ 个点，当 $q$ 为充分大的偶素数幂时，最小值与最大值之间缺失的整数个数为 $\Theta(\sqrt N)$。下界来自 He、Ma、Yang，连续初段给出上界。另有 $N-1$ 的高端分类及 $0\le d\le q/2$ 时 $e(N-d)-J(N-d)=O((N-d)^{31/32})$ 的推论，条件与外部来源见[第 7 节](有限区间.md)。
- 对 $N+h$ 个点，当 $\sqrt q=o(h)$ 且 $h\le q$ 时，双有限域构造给出 $J(N+h)\ge E+(1-o(1))h\sqrt q$。在**只替换一个绝对点、保留其余旧边、新旧接边限于原邻点**的类中，还确定了达到净增量 $\lfloor(h+1)^2/2\rfloor$ 所需的最小列数。这个最优性结论有明确的构造范围。

## 替换类内的完整答案

记 $r=h+1$。在上述只替换一个绝对点的类中，若 $q\ge4$ 且 $q\ge\lfloor r(r+5)/6\rfloor$，那么能实现的边数**恰好**是下列区间内的所有整数。
$$
 [E+\lceil3h/2\rceil,\ E+M(q,r)],\qquad
 M(q,r)=\min\left\{\left\lfloor\frac{r^2}2\right\rfloor,\left\lfloor\frac{r^2+r+2q}4\right\rfloor\right\}.
$$
下端只需 $q\ge4,\ 0\le h\le q$。例如 $q=64,\ h=16$ 时，[替换类的完整谱](替换类的完整谱.md)恰为 135224 至 135308。对所有 4177 点四环饱和图，已证明从 6263 至 135308 的每个整数都能实现，仍可能继续延伸。可用 [triples.py](tools/triples.py) 直接生成指定增量的图。

## 从点数和边数直接生成图

在本目录运行以下命令，仅需 Python 标准库。前五个例子逐对检查实际图，最后一个只反求参数。

~~~powershell
python tools/runway.py 3393 6782
python tools/runway.py 4161 135138
python tools/runway.py 4177 135308 --check
python tools/runway.py 4218 135666
python tools/runway.py 4225 135725 --check
python tools/runway.py 281487861809153 562975723618302 --compact
~~~

[runway.py](tools/runway.py) 的 `plan(n,m)` 返回构造参数，`materialize(plan(n,m))` 返回图及可选的根。`g.adj` 是邻接集的列表，`g.audit(root=root)` 检查对称性、公共邻点和每条缺边所需的三边路。大图默认只打印参数。输入超出程序能构造的范围时，报错不能用作不存在证明。

## 复核范围

最小值、有限区间、相邻差、递归、双有限域构造及上述替换类的完整谱均有 Lean 证明。有限结果用实际简单图的边集基数和所有严格超图表述。素数定理、外部极值与稳定性定理用于渐近或缺失个数推论。它们没有作为额外公理引入。

| 问题 | 重点文件 | 独立检查 |
|---|---|---|
| 三边路、加点、低密度全区间 | [Core](lean/C4Spectrum/Core.lean) · [Cap](lean/C4Spectrum/Cap.lean) · [Low](lean/C4Spectrum/Low.lean) | [2,400 张低密度图等](verification/construction.txt) |
| 最小值和相邻差 | [Gaps](lean/C4Spectrum/Gaps.lean) · [Minimum](lean/C4Spectrum/Minimum.lean) | [5 至 8 点全部 4,771,880 张无四环标号图](verification/gaps.txt) |
| 3393 起的连续初段 | [Staircase](lean/C4Spectrum/Staircase.lean) · [Projective](lean/C4Spectrum/Projective.lean) · [Below](lean/C4Spectrum/Below.lean) | [小域过渡、删点、反向选参](verification/runway.txt) |
| 保持小图及补齐各个中间值 | [Recursion](lean/C4Spectrum/Recursion.lean) · [Filled](lean/C4Spectrum/Filled.lean) | [两种特征与小图穷举](verification/extend.txt) |
| 替换一个绝对点 | [SharpSplit](lean/C4Spectrum/SharpSplit.lean) · [Pencil](lean/C4Spectrum/Pencil.lean) | [1,441 次实际构图和负对照](verification/split.txt) |
| 替换类的上下端与无缺口性 | [SplitSpectrum](lean/C4Spectrum/SplitSpectrum.lean) · [TripleOptimum](lean/C4Spectrum/TripleOptimum.lean) | [1,233 次构图、五组完整枚举](verification/triples.txt) |

在工作区根目录运行 `& .\problems\C4Spectrum\verify.ps1`，或在本题目录运行 `python -B -X utf8 tools/verify.py`。脚本核对 Lean 4.36.0 和 9 个锁定依赖的 Git 版本，重编 81 个主题模块、主文件及审计文件，把警告当作错误，最后审计 [341 个声明](lean/Audit.lean)。允许的依赖只有 `propext`、`Classical.choice` 和 `Quot.sound`。加入 `--lean-only` 可跳过 Python 检验，完整运行加 `--record` 可在全部通过后刷新[核验记录](verification/full.txt)。

本机只读复用已有的 Mathlib 缓存。其他机器可在 [lean](lean) 中按清单配置依赖，运行 `lake build` 与 `lake env lean Audit.lean`。若已有同版本缓存，将 `C4_PROJECT` 指向含 `.lake/packages` 的项目，必要时用 `C4_LEAN` 指定编译器。

另保留[原始素数窗口证明](证明.md)与[三列分组的极值附近构造](极值附近.md)，便于独立对照。[早期构造程序](tools/spectrum.py)与[三列程序](tools/poles.py)中的参数和阈值各自对应这些证明。
