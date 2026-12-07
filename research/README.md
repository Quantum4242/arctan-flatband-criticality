# 交接 · Arctan (1,1) · 2026-12-03

- [解析研究记录](arctan-results.md) 给出无限链零点谱、三个有限尺寸渐近区域、墙附近常数项，以及无限链由局域侧逼近临界时的参与率。原 v5 的转折层预测用于比较。
- [原脚本](arctan_airylayer_repro.py) 与 [12 组重跑日志](arctan-replay.txt) 对照原交接。使用 Python、NumPy、SciPy 和 Numba 执行 `python arctan_airylayer_repro.py --large`。
- [固定转折区的新核查](check_fixed_alpha.py) 和 [运行日志](fixed-alpha-output.txt) 使用动态重标度防止溢出。执行 `python check_fixed_alpha.py`。

- [墙边归一化修正](normalization-correction.md) 证明 v5 的首个次阶项。[二次矩核查](check_normalization.py) · [运行结果](normalization-output.txt)。
- [广义参与率与位置分布](participation-moments.md) 给出参与率阶数的分界及其对数交叉窗口。[核查脚本](check_high_moments.py) · [运行结果](high-moments-output.txt)。
- [固定格点振幅](local-amplitude.md) 给出局域侧中心权重的相位和幂律。[核查脚本](check_local_amplitude.py) · [运行结果](local-amplitude-output.txt)。
- [零模谱隙与带隙内量子化](gap-spectrum.md) 给出最近激发能标度，以及远离本质谱边缘的能级数与间距。[核查脚本](check_gap_spectrum.py) · [运行结果](gap-spectrum-output.txt)。
- [固定耦合时的带边积聚](edge-spectrum.md) 给出平方反比定律与半轴匹配相位。[核查脚本](check_edge_spectrum.py) · [运行结果](edge-spectrum-output.txt)。
- [整张二维晶格的谱](two-dimensional-spectrum.md) 区分嵌入零态与隔离零带，并给出全局谱隙的临界指数。
- [有限链低能谱](finite-chain-spectrum.md) 推出三种区域的能级间距，并证明 Airy 墙的首个修正与 IPR 归一化共用同一个函数。[数值脚本](check_finite_gap.py) · [日志](finite-gap-output.txt)。
- [局部谱权重](local-spectral-weights.md) 给出奇偶编号的权重互补和中央窗的局部谱测度极限。[数值脚本](check_local_spectral_weights.py) · [日志](local-spectral-weights-output.txt)。
- [谱隙审查补记](spectral-audit.md) 记录独立 Sturm 计数、带边误差界、连续角提升和二维全局最小点的定位。[横向谱隙核查](check_transverse_gap.py) · [日志](transverse-gap-output.txt)。
- [二维积分谱测度与最小动量判据](transverse-integrated-spectrum.md) 给出积分态数、固定层权重和强势区的精确最小点。[核查脚本](check_2d_spectral_scaling.py) · [运行结果](2d-spectral-scaling-output.txt)。
- [核心证明审读](core-proof-review.md) 统一参数和极限顺序，复核 Airy 首项，记录局部谱测度的定量误差和多格点复算。
- [有限链墙边二阶展开](finite-wall-second-order.md) 用离散 Wronskian 直接把能级相位导数连到二次矩，分离体尺度的 (M^{-1/3}) 漂移。
- [IPR 的非对数二阶项](ipr-constant-term.md) 保留 Airy 四次有限部的曲率权，显式计算与对数项同幂次的常数系数。[核查脚本](check_ipr_constant.py) · [日志](ipr-constant-output.txt)。

- [有限墙两处抵消与局域侧 IPR 常数](wall-cancellation-audit.md) 给出加权四次矩边界恒等式、非负墙位置的零点唯一性、纯 Airy 常数的已发表出处及原反正切链的截距预测。[复算脚本](check_wall_cancellation.py) · [区间界与链数据](wall-cancellation-output.txt)。
- [无限链谱隙的最小动量证书](pinned-gap-certificate.md) 将折叠块的变分曲率界与尾链 Schur 补、区间 Sturm 计数结合，严格验证两段临界上方的耦合区间。[脚本](check_pinned_gap_certificate.py) · [运行记录](pinned-gap-certificate-output.txt)。
- [离散 Coulomb 参照与近临界最小动量](coulomb-pinning.md) 控制离散奇相位，确定谱隙平方四阶系数，并证明充分近临界时唯一取 \(k=0\) 及该点的曲率。[脚本](check_coulomb_pinning.py) · [运行记录](coulomb-pinning-output.txt)。
- [科学结项审计](scientific-closure-audit.md) 复核 Coulomb 证明的极点、匹配、编号和一致性，并给出二维最低激发带边的态密度、临界振幅及核心定理的适用范围。

离散链数值使用浮点。上列零点另有区间算术夹逼。解析证明已记录各段误差，尚未经外部审读。
