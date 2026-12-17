# 稳定子秩与魔态的精确转换

[English](README.md) · [下载六篇合集](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/download/v1.3.0/stabilizer-proofs-v1.3.0.zip) · [41 条编号结果索引](checks/RESULTS.md) · [审查记录](REVIEW.md) · [复现方法](REPRODUCE.md) · [数据字典](DATA.md)

**[v1.3.0](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.3.0) · 2026 年 12 月 17 日（UTC）· 供审阅的研究手稿**

前两篇研究用多少个稳定子态才能近似一个纯态乘积。后四篇讨论怎样用稳定子操作精确制备目标态、测量反馈能提高多少成功率，以及借来的量子态能否原样归还。

本版修订第一、二、四、五、六篇。第三篇的正文和 PDF 沿用 [v1.2.0](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.2.0)。六篇均附可编译的 TeX、Lean 证明、计算记录和复现说明，尚未经独立人工核验或同行评审。

## 六篇手稿

| 论文与源码 | 主要结果和适用范围 | Lean 证明索引 |
| --- | --- | --- |
| [① 奇素数维的近似稳定子秩](papers/01-odd-prime.pdf) · [TeX](manuscripts/prime) | 给出纯态乘积的条件性保真度界。另证对奇素数 p，用 2p²(p−2) 份相同的纯非稳定子态，可按预先固定的方案以正概率精确提取三次相位态。 | [16 条](checks/prime-lean.md) |
| [② 复合维数的投影与稳定子秩](papers/02-composite.pdf) · [TeX](manuscripts/composite) | 从有限阿贝尔群上的单份纯非稳定子态投影到素数维系统。群的指数整除同一个固定整数时，可给出统一转换率，并将素数维的秩估计推广到乘积。本版补齐二元情形。 | [7 条](checks/composite-lean.md) |
| [③ Strange 态的精确转换](papers/03-strange.pdf) · [TeX](manuscripts/strange) | 分类至多六份输入的可达赤道态和最优概率。四份或五份输入制备反射态时，固定测量最优成功率为 3/8，允许反馈时为 5/8。 | [2 条](checks/strange-lean.md) |
| [④ 从七份未知量子比特提取 CCZ](papers/04-seven-ccz.pdf) · [TeX](manuscripts/seven) | 对七份相同的未知纯态，固定测量与允许反馈的最优成功率分别为 m₃/3 和 m₃/2。一轮反馈即可达上界，另对 119 类首测给出分类。 | [2 条](checks/seven-lean.md) |
| [⑤ 有无催化剂时的精确转换](papers/05-field.pdf) · [TeX](manuscripts/field) | 从振幅比判断能否以正概率制备目标。分别研究不借催化剂、成功时归还、所有结果都归还三种要求，区分已指定和可自行选择的催化剂。 | [7 条](checks/field-lean.md) |
| [⑥ 素数维的确定性催化合成](papers/06-deterministic.pdf) · [TeX](manuscripts/deterministic) | 对可选择的有限纯态催化剂，给出纯态制备和等距量子信道的充要条件。对振幅比为平方自由整数平方根的一类单比特目标，求出最少需要借用的量子比特数。 | [7 条](checks/deterministic-lean.md) |

第四篇中，输入纯态的布洛赫向量为 $(x,y,z)$，$m_3=(1-x^6-y^6-z^6)/2$。方案不能依赖未知振幅，也不允许使用催化剂。对于每个纯非稳定子输入，反馈都能将最优成功率提高到原来的 1.5 倍。

## 前两篇的结论有多强

对每个纯态块，计算它和最接近的稳定子态之间的失真度，即 1 减去最大重叠模方。把各块的失真度相加得到 $D$。在论文明确列出的几何假设下，对于任意非零的联合近似向量 $v$，有

$$
F\left(\bigotimes_i\psi_i,v\right)\leq\chi(v)\exp(-cD).
$$

其中 $F$ 表示归一化重叠的模方，$\chi(v)$ 表示稳定子秩。第二篇中，只要所有有限阿贝尔群的指数都整除固定的 $d\geq2$，就能使用同一个只依赖于 $d$ 的正常数 $c$。近似向量允许跨块纠缠。反复使用同一个非稳定子纯态时，$D$ 随份数线性增长。把整个系统当成一个块时，$D$ 至多为 1。这条界针对稳定子展开，无法排除其他经典压缩方法。

[几何假设的 Lean 原文](checks/geometry/statements.txt)列出了普通平面谱系统和保真度估计所用的正余弦不等式。更强的剪切估计还需要高斯切割公式。Lean 在这些假设下推出矩形积分、投影秩和有限比较规则，外部定理见[逐项审查](REVIEW.md#odd)。第一篇的[精确提取和压缩电路](checks/circuits/statements.txt)、第二篇的单份投影和统一转换率、第三至六篇的主要结果均不依赖这些几何假设。

## 如何核验

[结果索引](checks/RESULTS.md)把 41 条编号命题连到 PDF 页码、TeX 行、Lean 查询和实际输出。六篇的证明入口[合并去重后涉及 897 个模块](checks/paper-modules.csv)，另有 37 个补充模块，共 [934 个](checks/lean.csv)。[三批空目录构建](checks/batches.csv)有重叠。内核检查只能证明形式化命题在所列前提下成立。

在解压目录中执行以下命令即可核对文件与索引，两个 Python 脚本只需标准库。Linux 可将首行换成 `sha256sum -c MANIFEST.sha256`。

```sh
shasum -a 256 -c MANIFEST.sha256
python3 -B formal/script/check_release.py
python3 -B formal/script/check_strange_tables.py
```

[复现说明](REPRODUCE.md)提供固定版本的 Lean、mathlib 及逐篇构建命令，也列出 17 个计算程序、26 份数据表、180 份生成源码和 [75 页 PDF](checks/manuscripts.csv) 的复核方式。

**分工**　zhong, xun zhe 负责选题和方向指导。OpenAI Codex 承担文献与仓库检索、数学构造和推导、论文写作、程序实现、Lean 证明及运行检查。不同程序和复核过程仍可能共享建模错误。本项目未获 OpenAI 背书，未主张研究优先权。排版所用开源材料的出处及许可见[英文说明](README.md#contributions-and-provenance)。
