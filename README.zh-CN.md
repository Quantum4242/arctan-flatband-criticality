# 各向异性反正切势平带晶格的局域化与临界谱标度

**研究归档 v0.2.0 · 2026年12月** · [English](README.md)

## 摘要

Mallick 和 Andreanov 在 [*Phys. Rev. B* **111**, 014201 (2025)](https://doi.org/10.1103/PhysRevB.111.014201) 中通过数值计算发现，有界各向异性势下的零能平带本征态沿势场方向发生局域化—退局域化转变。本文针对原文式 (12)、(19) 所给出的 $(1,1)$ 方向最近邻反正切势方格晶格（[原文第 IV.B 节](https://arxiv.org/html/2409.11336v2#S4.SS2)），建立该转变的解析理论。证明场方向平方可和零模存在的充要条件为 $\lambda>(8/\pi)|\cos(k/2)|$，其中 $\lambda>0$ 为以跃迁振幅为单位的势强，$k$ 为横向动量。无限二维晶格在任意正耦合下均存在零能本征态，但仅当 $\lambda>8/\pi$ 时零能谱点与其余谱隔离。在局域侧趋近临界点时，激发谱隙服从 $3/2$ 次幂律，逆参与率服从带对数修正的线性标度律。进一步利用离散 Coulomb 参照与转折点分析，导出谱隙高阶展开及有限尺寸渐近规律。上述结果定量刻画了局域化转变的相界、本征态及低能谱的临界行为。

精确局域化阈值与二维谱论已纳入随工程提供的 Lean 4 审计；临界渐近结果的解析证明与验证范围见下文。

## 论文及研究材料

- [中文论文 PDF](papers/paper-zh.pdf) · [中文 LaTeX 源码](papers/paper-zh.tex)
- [英文论文 PDF](papers/paper-en.pdf) · [英文 LaTeX 源码](papers/paper-en.tex)
- [完整研究记录、证明及原始程序](research/README.md) · [科学结项审计](research/scientific-closure-audit.md)
- [成果与证明映射](docs/RESULTS.md) · [复现指南](docs/REPRODUCIBILITY.md) · [文献与范围](docs/LITERATURE.md)

## 主要成果

令 $\lambda>0$、$\xi>0$，取原晶格最近邻跃迁为能量单位。纵向坐标 $z=n_1+n_2$，横向动量 $k\in[-\pi,\pi]$，固定势宽 $\xi>0$，动量纤维哈密顿量为

$$ (H_k\psi)_z=\lambda\arctan(z/\xi)\psi_z-J_k(\psi_{z+1}+\psi_{z-1}),\qquad J_k=2|\cos(k/2)|. $$

当 $J_k>0$ 时，平方可和零模存在的充要条件为 $\lambda>4J_k/\pi$，等号不成立；$J_k=0$ 为单独的对角纤维。无限二维晶格的零平带在 $\lambda_*=8/\pi$ 以上隔离。

令 $c_0=4\xi/\pi$，$\epsilon=\lambda/(4J/\pi)-1$，$d=\lambda\pi/4-J$，$\delta=\lambda/\lambda_*-1$。

1. **临界波函数及参与率。** 局域侧转折距离 $T\sim c_0/(2\epsilon)$，逆参与率 $P_2\sim\log T/(\pi^2T)$；进一步得到模型特有有限部、有限尺寸交叉与 Airy 墙修正。
2. **低能谱隙与离散 Coulomb 参照。** 第一正激发谱隙满足 $\Delta\sim4\sqrt{2}J\epsilon^{3/2}/c_0$。近临界四阶平方谱隙展开（固定势宽，$J$ 位于 2 的紧邻域）为

$$ \Delta^2=\frac{32d^3}{c_0^2J}\left[1-\left(\frac{5}{2J}+\frac{10}{c_0^2J}\right)d+O(d^{3/2}\log(1/d))\right]. $$

3. **二维最低动量与曲率。** 每个固定 $\xi>0$，充分近临界的超临界区域中，最低正激发唯一位于 $k=0$，曲率 $K_\delta\sim(3\sqrt{2}/c_0)\sqrt\delta$。另有强势区定理，中间耦合尚未完整分类。
4. **积分态数与最低带边。** 以 $E_*=8\sqrt{2}\delta^{3/2}/c_0$ 为能量尺度，按横向原胞计算、能量低于 $xE_*$ 的正谱积分态数满足

$$ \frac{N_\delta(xE_*)}{\sqrt\delta}\longrightarrow\frac1\pi\sum_{1\le j<x}\sqrt{8[(x/j)^{2/3}-1]}. $$

真实最低带边 $D_\delta$ 处，$\rho(D_\delta+s)\sim1/(\pi\sqrt{2K_\delta s})$，其反平方根奇异性的系数按 $\delta^{-1/4}$ 发散。

![晶格几何与精确阈值](figures/01_model.png)

![二维低能谱与积分态数](figures/06_transverse.png)

## Lean 形式化里程碑（v0.2.0）

随工程提供的 Lean 4.36.0 审计日志记录 **20 个数学模块、500 个声明**，传递公理仅为 `propext`、`Classical.choice` 和 `Quot.sound`。已审计范围包括无限链零模阈值、本质谱、严格低于本质谱带底的简单第一正本征值、谱隙变分原理及凹性、实际二维全谱与纤维谱并集的等式、任意正耦合下的二维平方可和零模，以及零能点谱恰在 $\lambda>8/\pi$ 时隔离。逐格点核投影 Fourier 积分等式也在审计范围内。

[形式化定理与源码映射](formalization/README.md) · [原始公理审计日志](formalization/verification-zero-band.txt) · [累计进度](formalization/PROGRESS.md)。精确零平带总权重与 Coulomb 尾部辅助估计的源码亦已保存，但未纳入这次 500 声明审计。下文的临界渐近成果仍属于解析研究，不作为本次 Lean 已审计定理。

## 证明与验证状态

解析证明及项目内部结项审计完整保存在 `research/`；两段窄耦合区间另有计算机辅助区间证书，其余数值对照是浮点有限链计算。新配图有独立绘图程序和 CSV 数据。Lean 已推进至局域化阈值与二维谱论，**临界渐近定理尚未纳入已记录的全工程审计**。本次整理保留原环境的编译与审计日志，未独立重新编译。详见[形式化状态](formalization/README.md)。

纯 Airy 常数、Coulomb–Pollaczek 递推等既有数学工具均区分引用。现有项目内复核并非外部同行评审或完整优先权认证。本项目不解决全部有界势，也不提供中间耦合全局唯一性或近临界邻域的显式宽度。

## 与原 CLS35 的关系

[原 CLS35 项目](https://github.com/Quantum4242/anisotropic-flatband-cls) 研究特殊多共振层奇势与无限程、绝对可和跃迁下的 35 格点完整实空间紧致局域态。其 Lean 整合定理针对该构造及连通性。

本项目则针对原论文指定的最近邻反正切模型，研究场方向平方可和性、局域化临界行为与谱隔离。两者是同一文献背景下的互补研究，不是同一模型的版本迭代；原 CLS35 的 Lean 验证不认证本项目的临界谱结论，本项目亦不主张反正切模型存在完整二维实空间 CLS。

论文未填写作者、单位、邮箱；引用可暂以题名、版本号及发布后的仓库链接或提交号标识。归档未自行选定授权许可。

## AI 辅助声明

本研究工作由 OpenAI Codex 辅助完成。
