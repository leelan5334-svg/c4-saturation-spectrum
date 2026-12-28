# 四环饱和图的边数谱

**Intervals and gaps in the C4-saturation spectrum** · 2026-12-28 复核版

记 $J(n)$ 为四环饱和图从最小边数开始的最长连续整数区间右端。记 $e(n)$ 为最大边数。由一般构造及素数定理可得

$$
J(n)\sim e(n)\sim \tfrac12n^{3/2}.
$$

对每个 $n\ge5$，若 $a<b$ 是相邻可实现边数，则 $(b-a)^2+3\le n$。在只替换一个绝对点的限定类里还有完整区间公式，带显式参数条件。一般点数的全谱仍未确定。

## 阅读顺序

[中文成果摘要](RESULTS.md) · [复核记录和复现方法](VERIFY.md) · [下一步的研究价值](RESEARCH.md)

[问题与定理](problems/C4Spectrum/README.md) · [有限初段](problems/C4Spectrum/有限区间.md) · [相邻差](problems/C4Spectrum/缺口与最小值.md) · [限定类完整谱](problems/C4Spectrum/替换类的完整谱.md) · [英文研究稿](problems/C4Spectrum/output/pdf/saturation-intervals.pdf) · [独立生成器](problems/C4Spectrum/tools/runway.py) · [形式化入口](problems/C4Spectrum/lean/C4Spectrum.lean) · [文献范围](problems/C4Spectrum/references/README.md)

[4177 点检查](交付/4177点复核.txt) · [逐边数复查程序](交付/check_4177.py)

## 怎样检查

仓库根目录使用 Python 3.11 或更新版本运行下列命令。第一条仅依赖标准库。第二条需要固定版本的 Lean 4.36.0、Mathlib 和对应检查程序。

~~~text
python -B -X utf8 tools/check_package.py
python -B -X utf8 tools/check_lean.py --replay all
~~~

[本轮检查记录](review/checks.txt)包含 341 项具名定理的导出指纹和 6 个检查程序对相同证明项的验收结果。[有限计算](review/computations.txt)另列。证明的范围以数学定义及实际导出的声明为准。

研究、证明整理和代码有 AI 参与。本记录不作首创性、平台验收或同行评审认定。相关出处随各篇正文列出。[依赖许可](licenses)保留原有归属。

## 使用许可与署名

原创代码和 Lean 证明采用 [Apache-2.0](LICENSE)，原创论文、图表与说明采用 [CC BY 4.0](legal/CC-BY-4.0.txt)。两者都允许商用、修改和再分发。第三方材料沿用原许可。

> [c4-saturation-spectrum](https://github.com/leelan5334-svg/c4-saturation-spectrum) · 四环饱和图的边数谱 · 未修改

改编时请将“未修改”换成“已修改”并简述改动。参见[署名示例与第三方来源](ATTRIBUTION.md)、[代码署名声明](NOTICE)和[引用信息](CITATION.cff)。
