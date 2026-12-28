# 四环饱和图边数谱的文献核对

[研究结果](../README.md) · [完整证明](../证明.md) · [独立检验](../tools/check.py)

以下核对截至北京时间 2026 年 12 月 27 日。等号的字面问题、具体图的缺边问题和区间包含定理是三件不同的事。

## 已有下界与区间问题

- D. B. West 的 [Saturation spectrum 问题页](https://dwest.web.illinois.edu/regs/satspec.html)介绍了固定顶点数时哪些边数可以由饱和图实现。顶端等于极值数，因为边数最大的无四环图必饱和。
- Zs. Tuza, [*C₄-saturated graphs of minimum size*](https://dml.cz/handle/10338.dmlcz/701810), *Acta Universitatis Carolinae. Mathematica et Physica* 30 (1989), no. 2, 161–167。见[原文定理 1 及证明](https://dml.cz/bitstream/handle/10338.dmlcz/701810/ActaCarolinae_030-1989-2_25.pdf#page=5)。[Faudree、Faudree 与 Schmitt 的综述，定理 13](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Surveys/ds19.pdf#page=11)也追溯了 Ollmann、Tuza 和 Fisher 等人的结果。对 $n\ge5$，最小边数为 $\lfloor(3n-5)/2\rfloor$。本项目另给出[最小性的权重证明](../缺口与最小值.md)并以 Lean 验证，同时构造了该值和其上的整个区间。
- P. Chodok, N. Songsuwan, P. Kaemawichanurat, [*The existence of C₄-saturated graphs having sizes close to the lower bound*](https://doi.org/10.61091/um127-10), *Utilitas Mathematica* 127 (2026), 141–151。第 2 节给出两列匹配的构造。本文保留路径骨架，只用奇数条三边路，通过至多三个加点操作处理其余情形。

## 两处可直接复核的区别

**定理 2.4 的等号。** [原文第 148 页](https://combinatorialpress.com/article/um/volume%20127/the-existence-of-c_4-saturated-graphs-having-sizes-close-to-the-lower-bound.pdf#page=8)的奇数公式取 $n=5$ 只得到 $\{5\}$。[同文表 1](https://combinatorialpress.com/article/um/volume%20127/the-existence-of-c_4-saturated-graphs-having-sizes-close-to-the-lower-bound.pdf#page=5)还列出 6。两个三角形恰共享一个顶点，所得图有 5 个点、6 条边。每对缺边端点属于不同三角形，可先走本三角形的另一非中心点、再走公共顶点到达另一端。因此该等式不能按整个边数谱来理解。

**偶数参数的匹配。** 这里沿用[原文第 145–146 页](https://combinatorialpress.com/article/um/volume%20127/the-existence-of-c_4-saturated-graphs-having-sizes-close-to-the-lower-bound.pdf#page=6)的下标 $1,\ldots,t$。当 $t\ge4$ 为偶数时，原图 $G(t)$ 中 $a$ 列配对 $(1,2),(3,4),\ldots,(t-1,t)$，$b$ 列配对 $(2,3),\ldots,(t-2,t-1)$。于是
$$
N(b_1)=\{z,a_1\},\qquad N(b_t)=\{z,a_t\}.
$$
这两个邻域之间没有边。$z$ 不与自己或任何 $a_i$ 相连，$a_1,a_t$ 也不是一对。因此添加缺边 $b_1b_t$ 不会产生四环。[检验程序](../tools/check.py)对每个偶数 $t=4,6,\ldots,58$ 检查了所有缺边，均只发现这一对未饱和。这一论证指出某个具体构造存在缺口，并不否定相同点数和边数的其他图。[本文第 3 节](../证明.md)和 [Lean 证明](../lean/C4Spectrum/Low.lean)给出完整区间包含结论。

## 稠密图与数论工具

- D. F. Daza, C. A. Trujillo, F. A. Benavides, [*Sidon sets and C₄-saturated graphs*](https://arxiv.org/abs/1810.05262)。这是用有限群加法结构产生四环饱和图的相关工作。[Füredi 与 Simonovits 的综述](https://www.renyi.hu/~miki/FurediSimW.pdf#page=30)介绍了四环极值问题中的有限几何构造。仿射邻接关系 $u+v=ab$ 已有使用，另见[明确采用这一关系的证明](https://itsdavis.com/solved-conjectures/results/erdos-85-four-cycle-threshold/proof/)。本文直接证明限制完整列、添根、删点后的饱和性和边数，不以构造本身的命名作为新意。
- J. Nagura, [*On the interval containing at least one prime number*](https://www.jstage.jst.go.jp/article/pjab1945/28/4/28_4_177/_pdf), *Proceedings of the Japan Academy* 28 (1952), 177–181。第 7 节只对 $x\ge65537$ 用到 $(x,6x/5)$ 内有素数。这给出便于计算的连续列方案。
- 第 8 节通过四色计数，改用 [Mathlib 已证的伯特兰定理](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Bertrand.lean)。因此 Lean 主定理不需要 Nagura 定理。
- [Á. Lozano-Robledo 的数论教材，定理 3.3.8](https://alozano.clas.uconn.edu/wp-content/uploads/sites/490/2022/12/amstext35.pdf#page=81)给出素数定理。本文仅在把显式上端解释为 $(1/2-o(1))n^{3/2}$ 时引用。

## 射影平面点数和极值端

J. He, J. Ma, T. Yang, [*Some exact results on 4-cycles: stability and supersaturation*](https://arxiv.org/abs/1912.00986)。[第 2 页定理 1.3](https://arxiv.org/pdf/1912.00986#page=2)给出偶数 $q$ 时的极性图稳定性。[式 (3) 和命题 2.6](https://arxiv.org/pdf/1912.00986#page=5)说明极性图的可能边数，[第 10 节](https://arxiv.org/pdf/1912.00986#page=29)已明确说明这对极大无四环图意味着高端边数稀疏。该文第 2 页的脚注也提到 $E-q+2$ 是继续下移稳定阈值的障碍。另见三位作者较早的[期刊论文](https://doi.org/10.1016/j.jctb.2021.01.007)。这些文献同时交代了 Brown、Erdős–Rényi–Sós 极性图和 Füredi 的上界。

[本题的进一步构造](../极值附近.md)保留完整仿射部分，按三个特殊列分组，令每条相关匹配边恰有一个端点保留列邻接，从而逐一调节边数。这里使用既有的高端稀疏性作为缺失个数的下界。新增的证明工作是给出从下方连续到达 $E-q+2$ 的区间，从而得到相同量级的上界。第 2 页脚注提到的单个边数并非本文的优先权主张。

## 相邻点数、拆点和外部上界

- He、Ma、Yang 的[原预印本第 10 节，第 38 页](https://arxiv.org/pdf/1912.00986v1#page=38)已给出将一点拆成相邻两点、旧邻集恰相交于一点的构造。W. Howe、G. Huffman、J. Kohlmeyer、L. Kruer 在 [*Four-cycles one edge above the extremal threshold*，引理 2.1](https://hexagonmath.org/pdf/2611.00751v1#page=2)允许交集大小为 $r$ 并计算四环数。取 $r=1$ 给出 $q$ 为 2 的幂时 $N+1$ 点、$E+2$ 边的无四环图。[本文的替换定理](../顶点替换.md)考虑任意数目的新点，给出指定边数的饱和性、替换类上界和等号的充要条件。没有使用 $e(N+1)=E+2$ 之类的猜测。
- T. Yang、X. Yu，[ *Improved upper bounds for $C_4$-free graphs*，定理 1.1](https://arxiv.org/pdf/2612.38189#page=1)。将 $c=2q-d$ 代入后两段，给出 $0\le d\le q/2$ 的外部极值上界。与[连续初段第 7 节](../有限区间.md)比较，二者相差 $o(n)$。
- Z. Sun，[ *Four-cycle supersaturation and polarity stability at q-squared plus q vertices*，定理 1.1、1.3](https://hexagonmath.org/pdf/2611.00176v1#page=2)。对 $N-1$ 个点，稳定性定理给出高端一段内仅有两种饱和边数的推论。两篇上界预印本仅用于比较，未作 Lean 前提。

## 三元组与替换类的完整谱

[完整谱证明](../替换类的完整谱.md)把一个列顶点分给三个新点，需要在完全图中避开指定点集内部的边，选取足量的边不相交三角形。三角形填装与部分三元系是已有的组合设计问题，可参见 [Handbook of Combinatorial Designs 中不完全三元系的定义](https://api.pageplace.de/preview/DT0400.9781420010541_A25103714/preview-9781420010541_A25103714.pdf#page=90)与 [ETSU 设计理论讲义第 4 章](https://faculty.etsu.edu/gardnerr/Design-Theory/notes-Design-Theory-LR2/Design-Theory-LR2-4-1.pdf#page=1)。此处只证明逐层衔接边数所需的式 (4)，不求最大填装数，也无须完整分解。定理的上下端和连续性针对保持其余旧边、接边限于原邻点的饱和替换类。一般饱和图只取其包含关系。

## 检索边界

复核了上述期刊论文、预印本、综述和线上问题页。用 `C4-saturated`、`maximal C4-free`、`saturation spectrum`、`all sizes`、`prescribed size`、`Sidon sets`、`affine polarity` 等关键词交叉检索了公开结果。所能访问的材料中未发现直接给出本项目连续初段定理的先前表述。未对未收录的工作作推断，未向任何平台投稿或向原作者发送更正。
