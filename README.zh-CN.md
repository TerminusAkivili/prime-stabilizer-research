# 稳定子秩与魔态的精确转换

[英文首页](README.md) · [逐项审查](REVIEW.md) · [复现方法](REPRODUCE.md) · [数据字典](DATA.md) · [Lean 实际类型](checks/statements.txt) · [逐文件记录](checks/lean.csv)

**2026 年 12 月 17 日 · [v1.1.0](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/tag/v1.1.0)**

本次更新[奇素数稿](papers/01-odd-prime.pdf)和[复合维数稿](papers/02-composite.pdf)。在论文所设定的模型和外部前提下，[第一篇的 16 条](checks/prime-lean.md)与[第二篇的 7 条](checks/composite-lean.md)编号结论均有对应的 Lean 证明。[双篇压缩包](https://github.com/TerminusAkivili/prime-stabilizer-research/releases/download/v1.1.0/stabilizer-rank-v1.1.0.zip)含 PDF、TeX、两篇实际依赖的 282 个证明模块和复现脚本。其余四篇沿用 v1.0.0，本标签只包含它们的部分形式化结果。六篇均未经独立人工核验或同行评审。

## 算术张量几何在这里解决什么问题

用三个稳定子展开一份三元三次相位态很容易。困难出现在很多份一起近似时。新的展开可以跨份纠缠，各项的系数也可以很大，最后相互抵消。只控制目标与单个稳定子的重叠，无法控制目标与归一化线性组合的重叠。主稿对整个线性组合构造矩阵，再比较两种平面放置的代价。近似情形用到了 [Arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) 定理 8.3 的复数相关性下界及定理 5.8 的模平坦构造。

[奇素数主稿](papers/01-odd-prime.pdf)第 2 节列出三项外部输入。仅用普通谱系统，稿件提出三次相位态精确秩至少为 2 的 n/100 次方。再用复数相关性界，可得近似情形统一指数 0.0022。加入定理 A.1 的高斯切割公式后，所列统一指数为 1/200，p = 3 时可取 0.007。这里的指数以 2 为底。Lean 证明从有限几何规则出发，构造比较矩阵并给出所列指数。几何规则本身及其与 ATG 原文的衔接仍需外部审查。一般纯态乘积的定理 1.1 只用第 1、3 项。单个大块的贡献至多为 1，结论取决于给定的乘积分解。

同一篇的定理 1.3 不用这些几何假设。对奇素数 p，固定方案可以从任意纯非稳定子态的 2p²(p−2) 份相同输入中，以正概率精确提取三次相位态。[归一化提取证明](code/ExtractionInstrument.lean)在明确的有限寄存器操作模型中证明了拷贝数、每条成功路径的正确性、总概率守恒以及远离稳定子时的紧集正下界。这个拷贝数是充分上界。

## 其余五篇分别回答什么

| 稿件 | 主张 | 核验边界 |
| --- | --- | --- |
| [复合维](papers/02-composite.pdf) | 单份有限阿贝尔群纯非稳定子可投到素数维。群指数有界时有统一转换率。 | 单份投影和统一转换率均无需几何假设。第 7 节的秩结论分别要求式 (7.1) 的精确界或保真度界。奇素数情形衔接第一篇，偶数指数上界还保留二进制前提。 |
| [Strange 态](papers/03-strange.pdf) | 四份或五份输入制备反射态，固定测量为 3/8，允许反馈为 5/8。六份时还出现互为共轭的两个无限阶相位。 | 一至三份直接检查，四份有独立振幅优化。五、六份的完整轨道覆盖和任意辅助电路的归约仍有纸面步骤。 |
| [七份 CCZ](papers/04-seven-ccz.pdf) | 设纯量子比特的 Bloch 向量为 (x,y,z)，令 m₃=(1−x⁶−y⁶−z⁶)/2。固定与反馈的最优概率分别为 m₃/3 与 m₃/2。 | Lean 证明了构造和带符号子空间模型中的上界及首测分类。由任意物理电路归约到该模型仍需论证。 |
| [催化剂的归还](papers/05-field.pdf) | 在通用转换中，无催化剂、仅成功时归还、每个结果都归还，对目标坐标比提出不同的数域要求。 | 已验证选定催化剂时的矩阵判据等。完整电路合成与可选数域的充分性仍需衔接。 |
| [确定性合成](papers/06-deterministic.pdf) | 可借用有限纯催化剂时，检验迹一投影或归一化 Choi 投影的元素。 | 已验证部分必要性、等距扩张和给定表示下的通道构造。数域表示及外部合成定理仍未全部形式化。 |

## 复核中改动了什么

* 主稿第 4 节的五门近似估计需要 a ≥ 1/35。当 a = 1/100、k = 1、e = 2/3 时，原先声称非正的量为 13/540。正文、检验程序和 [Lean 反例](formal/lean/TiltRepair.lean)已对齐。列出的四组近似参数都在修正范围内。
* ξ = (−3−8ω)/7 的实部为 1/7，与共轭之和为 2/7。[无限阶证明](formal/lean/StrangePhase.lean)使用修正后的数值。
* 七份 CCZ 的 1,297 个带符号类别只对应 1,285 个压缩查表键。六个键分别被三个秩二类别共用，矩阵逐项相同。跨表衔接另外核对实际集合的双向置换。两套程序各测试 730,830 次，Lean 进一步归约后测试 44,942 个扩展。

## 如何复现

在安装 Python 3.12 和 C++17 编译器的环境中进入解压目录。校验、复跑程序与 Lean 检查可以分别执行。

```sh
shasum -a 256 -c MANIFEST.sha256
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -B verify.py
```

完整仓库的 17 项程序复核了 26 份数据表。两篇专用包可用下面的命令从空目录重编，需先按[说明](REPRODUCE.md#lean)准备 Lean 4.29.1 和指定版本的 mathlib。

```sh
PROOF_STATEMENTS=checks PROOF_JOBS=4 python3 -B formal/script/parallel_audit.py /path/to/mathlib code
```

专用包有 282 个 Lean 证明模块，涉及 3,426 个定理声明，含编译器自动生成的声明。完整仓库在同一命令下检查 `code` 中 309 个模块，另有 104 个旧版证明模块保留在 `formal/lean`。公理依赖核验和[命题类型对照](checks/statements.txt)分别检查证明依赖与命题表述。每条命题所带的数学前提仍然有效。

**分工**　zhong, xun zhe 负责选题和研究方向指导。OpenAI Codex 承担文献与仓库检索、数学构造和推导、论文写作、程序实现、Lean 证明及运行检查。多次检查可能共有同一个建模错误。本项目没有获得 OpenAI 背书。
