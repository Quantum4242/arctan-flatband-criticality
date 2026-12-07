# 各向异性反正切势平带晶格的局域化与临界谱标度

**研究归档 v0.1.0 · 2026年12月** · [English](README.md)

本项目研究 Mallick 与 Andreanov, *Physical Review B* **111**, 014201 (2025) 中式 (12)、(19) 指定的最近邻 $(1,1)$ 反正切势模型，回应原论文第 IV.B 节的局域化转变解析问题，而非所有有界各向异性势的完整分类。[DOI](https://doi.org/10.1103/PhysRevB.111.014201) · [原文](https://arxiv.org/abs/2409.11336)。

## AI 辅助声明

本研究工作由 OpenAI Codex 辅助完成。

## 论文及研究材料

- [中文论文 PDF](papers/paper-zh.pdf) · [中文 LaTeX 源码](papers/paper-zh.tex)
- [英文论文 PDF](papers/paper-en.pdf) · [英文 LaTeX 源码](papers/paper-en.tex)
- [完整研究记录、证明及原始程序](research/README.md) · [科学结项审计](research/scientific-closure-audit.md)
- [成果与证明映射](docs/RESULTS.md) · [复现指南](docs/REPRODUCIBILITY.md) · [文献与范围](docs/LITERATURE.md)

## 主要研究成果

令 $\lambda>0$、$\xi>0$，取原晶格最近邻跃迁为能量单位，纵向坐标 $z=n_1+n_2$，横向动量 $k\in[-\pi,\pi]$。动量纤维为

$$ (H_k\psi)_z=\lambda\arctan(z/\xi)\psi_z-J_k(\psi_{z+1}+\psi_{z-1}),\qquad J_k=2|\cos(k/2)|. $$

当 $J_k>0$ 时，平方可和零模存在当且仅当 $\lambda>4J_k/\pi$，等号不成立；$J_k=0$ 为单独的对角纤维。无限二维晶格的零平带在 $\lambda_*=8/\pi$ 以上隔离。

令 $c_0=4\xi/\pi$，$\epsilon=\lambda/(4J/\pi)-1$，$d=\lambda\pi/4-J$，$\delta=\lambda/\lambda_*-1$。

- 局域侧转折距离 $T\sim c_0/(2\epsilon)$，逆参与率 $P_2\sim\log T/(\pi^2T)$，并有模型特有有限部及有限尺寸 Airy 墙修正。
- 第一正激发谱隙的近临界展开（固定势宽，$J$ 位于 2 的紧邻域）：

$$ \Delta^2=\frac{32d^3}{c_0^2J}\left[1-\left(\frac{5}{2J}+\frac{10}{c_0^2J}\right)d+O(d^{3/2}\log(1/d))\right]. $$

- 对任意固定势宽，充分近临界的超临界区中最低正激发唯一位于 $k=0$，其曲率 $K_\delta\sim(3\sqrt{2}/c_0)\sqrt\delta$。
- 以 $E_*=8\sqrt{2}\delta^{3/2}/c_0$ 为能量尺度，按横向原胞计数的正谱积分态数满足

$$ \frac{N_\delta(xE_*)}{\sqrt\delta}\longrightarrow\frac1\pi\sum_{1\le j<x}\sqrt{8[(x/j)^{2/3}-1]}. $$

真实最低带边 $D_\delta$ 处，$\rho(D_\delta+s)\sim1/(\pi\sqrt{2K_\delta s})$，其反平方根奇异性的振幅按 $\delta^{-1/4}$ 发散。

![晶格几何与精确阈值](figures/01_model.png)

![二维低能谱与积分态数](figures/06_transverse.png)

## 研究状态

解析结果已进行项目内部科学复核。两段窄耦合区间另有计算机辅助区间证书，其余数值对照为浮点检验。Lean 形式化尚处于阶段性开发，主要临界定理尚未通过完整 Lean 验证；详见[形式化状态](formalization/README.md)。当前不声称外部同行评审或完整优先权核查已经完成。全超临界耦合区间的最低动量唯一性仍开放，近临界邻域的显式宽度也未量化。

## 与 CLS35 的关系

[原 CLS35 项目](https://github.com/Quantum4242/anisotropic-flatband-cls) 研究特殊多共振层奇势与无限程、绝对可和跃迁下的 35 格点完整实空间紧致局域态。其 Lean 整合定理针对该构造及连通性。

本项目则针对原论文指定的最近邻反正切模型，研究场方向平方可和性、局域化临界行为与谱隔离。两者是同一文献背景下的互补研究，不是同一模型的版本迭代；原 CLS35 的 Lean 验证不认证本项目的临界谱结论，本项目亦不主张反正切模型存在完整二维实空间 CLS。

## 引用及归档

论文未填写作者、单位或邮箱；引用可暂以题名、版本号和仓库链接或提交号标识。归档未自行选定授权许可。
