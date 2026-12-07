# 各向异性反正切势平带晶格的局域化与临界谱标度

**研究归档 v0.1.0 · 2026年12月** · [English](README.md)

本项目直接研究 Mallick 与 Andreanov, *Phys. Rev. B* **111**, 014201 (2025) 中式 (12)、(19) 所指定的最近邻 $(1,1)$ 反正切势模型，回应原论文第 IV.B 节的有界反正切势局域化转变解析问题。[DOI](https://doi.org/10.1103/PhysRevB.111.014201) · [原文预印本](https://arxiv.org/abs/2409.11336)。

## AI 辅助声明

本研究工作由 OpenAI Codex 辅助完成。

## 论文及研究材料

- [中文论文 PDF](papers/paper-zh.pdf) · [中文 LaTeX 源码](papers/paper-zh.tex)
- [英文论文 PDF](papers/paper-en.pdf) · [英文 LaTeX 源码](papers/paper-en.tex)
- [完整研究记录、证明及原始程序](research/README.md) · [科学结项审计](research/scientific-closure-audit.md)
- [成果与证明映射](docs/RESULTS.md) · [复现指南](docs/REPRODUCIBILITY.md) · [文献与范围](docs/LITERATURE.md)

## 主要成果

取原晶格最近邻跃迁为能量单位。纵向坐标 $z=n_1+n_2$，横向动量 $k\in[-\pi,\pi]$，固定势宽 $\xi>0$，动量纤维哈密顿量为

$$ (H_k\psi)_z=\lambda\arctan(z/\xi)\psi_z-J_k(\psi_{z+1}+\psi_{z-1}),\qquad J_k=2|\cos(k/2)|. $$

当 $J_k>0$ 时，平方可和零模存在的充要条件为 $\lambda>4J_k/\pi$，等号不成立；$J_k=0$ 为单独的对角纤维。无限二维晶格的零平带在 $\lambda_*=8/\pi$ 以上隔离。

令 $c_0=4\xi/\pi$，$\epsilon=\lambda/(4J/\pi)-1$，$d=\lambda\pi/4-J$，$\delta=\lambda/\lambda_*-1$。

1. **临界波函数及参与率。** 局域侧转折距离 $T\sim c_0/(2\epsilon)$，逆参与率 $P_2\sim\log T/(\pi^2T)$；进一步得到模型特有有限部、有限尺寸交叉与 Airy 墙修正。
2. **低能谱隙与离散 Coulomb 参照。** 第一正激发谱隙满足 $\Delta\sim4\sqrt{2}J\epsilon^{3/2}/c_0$。近临界四阶平方谱隙展开（固定势宽，$J$ 位于 2 的紧邻域）为

$$ \Delta^2=\frac{32d^3}{c_0^2J}\left[1-\left(\frac{5}{2J}+\frac{10}{c_0^2J}\right)d+O(d^{3/2}\log(1/d))\right]. $$

3. **二维最低动量与曲率。** 每个固定 $\xi>0$，充分近临界的超临界区域中，最低正激发唯一位于 $k=0$，曲率 $K_\delta\sim(3\sqrt{2}/c_0)\sqrt\delta$。另有强势区定理，中间耦合尚未完整分类。
4. **积分态数与最低带边。** 以 $E_*=8\sqrt{2}\delta^{3/2}/c_0$ 为能量尺度，按横向原胞计算的正谱积分态数满足

$$ \frac{N_\delta(x)}{\sqrt\delta}\longrightarrow\frac1\pi\sum_{1\le j<x}\sqrt{8[(x/j)^{2/3}-1]}. $$

真实最低带边 $D_\delta$ 处，$\rho(D_\delta+s)\sim1/(\pi\sqrt{2K_\delta s})$，其反平方根奇异性的系数按 $\delta^{-1/4}$ 发散。

![晶格几何与精确阈值](figures/01_model.png)

![二维低能谱与积分态数](figures/06_transverse.png)

## 证明与验证状态

解析证明及项目内部结项审计完整保存在 `research/`；两段窄耦合区间另有计算机辅助区间证书，其余数值对照是浮点有限链计算。新配图有独立绘图程序和 CSV 数据。Lean 开发仅处于基础模型及递推模块阶段，**当前归档不宣称主要临界定理已通过 Lean，也不宣称本次归档环境已完成编译或公理审计**。详见[形式化状态](formalization/README.md)。

纯 Airy 常数、Coulomb–Pollaczek 递推等既有数学工具均区分引用。现有项目内复核并非外部同行评审或完整优先权认证。本项目不解决全部有界势，也不提供中间耦合全局唯一性或近临界邻域的显式宽度。

## 与原 CLS35 的关系

[原项目](https://github.com/Quantum4242/anisotropic-flatband-cls)研究不同的多共振层奇势与无限程跃迁下的 35 格点紧致局域态。两项研究源于同一篇 PRB，但模型和科学结论不同；本项目独立发布，未改变旧项目的证明范围，也不主张反正切零模具有紧支撑。

论文未填写作者、单位、邮箱；引用可暂以题名、版本号及发布后的仓库链接或提交号标识。归档未自行选定授权许可。
