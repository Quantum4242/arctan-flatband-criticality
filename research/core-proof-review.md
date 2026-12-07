# 核心证明审读与复算 · 2026-12-03

## 研究边界和参数

CLS35 和反正切是两个独立项目。以下只保留原 PRB 的最近邻 \((1,1)\) 反正切纤维。固定耦合下编号趋于无限的带边积聚留作补充。原始问题是 [Mallick–Andreanov，PRB 111, 014201](https://doi.org/10.1103/PhysRevB.111.014201) 式 (12)、(19) 与 §IV.B 的局域化转变。

| 符号 | 统一定义 |
|---|---|
| \(J,J_k\) | 规范后实动量纵向跃迁，\(2|\cos(k/2)|\)，式中先取 \(J>0\) |
| \(g,e\) | \(g=\lambda/J,\ e=E/J\) |
| \(\epsilon,c,c_0\) | \(\epsilon=\pi g/4-1,\ c=g\xi,\ c_0=4\xi/\pi\) |
| \(T,T_e,\ell_e\) | \(T=T_0\)，\(T_e=\xi\tan((2+e)/g)\)，\(\ell_e=((T_e^2+\xi^2)/c)^{1/3}\) |
| \(M,L,\alpha,\tau\) | 开边界在 \(\pm(M+1)\)，\(L=2M+1,\ \alpha=\epsilon L/c_0,\ \tau=(c_0M)^{1/3}(\alpha-1)\) |
| \(s,\delta\) | 中央谱窗 \(s=e/(2\epsilon)\)，整张二维晶格的临界参数 \(\delta=\lambda/(8/\pi)-1\) |

除带边补充以外，\(T\to\infty\) 表示 \(g\downarrow4/\pi\)；固定 \(\alpha\) 或固定 \(\tau\) 的有限链结果则同时令 \(M\to\infty\) 并随 \(M\) 选定 \(g\)。固定 \(\tau\) 时 \(\alpha\to1\)，并不等于无限链的临界耦合 \(\alpha=0\)。

## 两种 \(D(\tau)\) 的来源及单独数值检验

用 \(\Phi_\tau=(\operatorname{Bi}(\tau)\operatorname{Ai}-\operatorname{Ai}(\tau)\operatorname{Bi})/\sqrt{\operatorname{Ai}(\tau)^2+\operatorname{Bi}(\tau)^2}\)。对于二次矩，\((x\Phi^2-\Phi'^2)'=\Phi^2\) 把有限部变成 \(-\Phi_\tau'(\tau)^2\)。对于有限链激发能，曲率修正的墙角为 \(\arg(\operatorname{Bi}+i\operatorname{Ai})\)，其导数为 \(-1/[\pi(\operatorname{Ai}^2+\operatorname{Bi}^2)]=\pi D\)。二者同出一个 Airy Wronskian。能量差的相位项必须有因子二：左右取 \(e,-e\)，而 \(\partial_e[(M+1-T_e)/\ell_e]=-\ell_0^2+O(M)\) 于边界窗口的尺度上。于是相位差中墙项为 \(2\pi D\,\ell_0^2 e\)。用外区体相位 \(\pi M^{3/2}e/(2\sqrt{c_0})\) 除得同一个 \(4c_0^{-1/6}D M^{-1/6}\) 相对修正。完整匹配中的无量纲取舍与余项见 [二次矩](normalization-correction.md) 和 [有限能级](finite-chain-spectrum.md)。

对于直接由能级反推 \(D\) 的数值，审查发现最大的有限尺寸偏移来自将真实转折尺度 \(T\) 提前换成 \(M\)。设 \(r=M^{3/2}e_1/(2\sqrt{c_0})\)，体相位的精确线性系数（相对于 \(r\)）为
\[
 B_M=(T/M)^{3/2}\sqrt{c_0/c}\,(1+\xi^2/T^2).
\]
因此从实测 \(1/r\) 扣 \(B_M\) 再除 \(4c_0^{-1/6}M^{-1/6}\)，比扣 1 更直接地观察墙项。因为 \(T/M=1-\tau c_0^{-1/3}M^{-1/3}+O(M^{-2/3})\)，旧估计中这一可计算的体漂移会被放大为 \(O(M^{-1/6})\) 的 \(D\) 反推偏差。这里仅从已知相位中消去体尺度漂移，未把完整离散模型的下一系数宣称为已证。

二次矩也做分开的重居中数值核查。直接向内递推并用含曲率的墙导数比例 \(\sqrt{\zeta'(x_*)}/(\sqrt{\pi\ell}\sqrt{\operatorname{Ai}(\zeta(x_*))^2+\operatorname{Bi}(\zeta(x_*))^2})\) 归一，再减去精确体尺度 \(\pi T^{3/2}/(4\sqrt c)\)，除 \(\pi\ell^2\)。将墙初值由差分换成墙导数的相对误差为 \(O(h^2)\)，因方程令墙上的二阶导数为零。这两个检验只使用对应的本征能或直接二次和，以及已知体尺度/墙坐标；不拿精化相位整体的拟合误差当作 \(D\) 的误差。[有限能级日志](finite-gap-output.txt) · [二次矩日志](normalization-output.txt)。

## 中央局部谱测度的定量误差

对每个固定有限格点集、任意紧 \(s\) 区间 \(I\subset(-1,1)\) 及其上的有界 Lipschitz 测试函数 \(f\)，在前一份 [局部谱权重](local-spectral-weights.md) 的归一化下，可以取某个 \(\beta>0\)，使
\[
 \left|\frac{1}{2\epsilon}\sum_{s_j\in I} f(s_j)|\psi_z^{(j)}|^2
       -\frac{|w_z|^2}{2\pi}\int_I f(s)\,ds\right|
 \le C T^{-\beta}(\|f\|_\infty+\operatorname{Lip}(f)).
\]
常数可依赖固定格点集与能窗，不能扩大为对随 \(T\) 移动的格点一致。

证明的定量部分如下。局部波函数用 [带边审查补记](spectral-audit.md) 的正向 \(U=(\eta\log T)^{2/3}\) 匹配以排除 Bi 分量，允许区取 \(N=\lceil T^{1/2}\rceil\) 和 \(R=T^{1/12}\)。它的全部常数可取为紧 \(s\) 窗一致，因为 \(T_\pm/T\) 互相有界，且到临界基的系数扰动统一为 \(O(1/T)\)。精确两列基内从 \(N\) 到固定格点的传递误差为 \(O(N^{3/2}/T)\)，故局部相位和主幅度分别取得 \(O(T^{-\beta})\) 的包络误差。二次矩在允许区平均所产生的相对误差受 \(O(N^{-1/2}+R^{-3/2})\) 控制，配上 Bi 振幅误差。被截掉的转折区的相对二次质量上界为 \(O(T^{-1/6}\sqrt R)=O(T^{-1/8})\)；固定尺度禁止区再用指数上解。可取 \(\beta\) 为 \(1/8\) 与正向 Bi 振幅幂次界中的较小者或更小。

相位量子化根用 \(\tilde e_j=\mathcal Q_T^{-1}(j\pi)\) 替换真实 \(e_j\)。\(\mathcal Q'_T\asymp T^{3/2}\)，在紧窗中 \(|e_j-\tilde e_j|=O(T^{-3/2-\beta})\)，所以窗端进出至多有限条谱线（每侧少于两个，充分大 \(T\)）。每条权重归一后至多 \(O(T^{-1/2})\)。真实与参考间距的相对误差是 \(O(T^{-\beta})\)。量子化结果给 \(O(\sqrt T)\) 条谱线，每条权重 \(O(T^{-3/2})\)，故一致相对包络误差在能量缩放后保持 \(O(T^{-\beta})\)。替换 \(f(s_j)\) 与作黎曼和的常规误差分别由 Lipschitz 界与 \(s\) 网格 \(O(T^{-1/2})\) 控制。

振荡项使用 \(e^{2i\vartheta(\tilde e_j)}\)。每步相位差是 \(2\pi\) 乘上 \(\vartheta'/\mathcal Q_T'\) 在一个量子化步长的平均。该比值单调，在紧 \(s\) 窗内统一远离 0 和 1；分部求和给任意子区间上部分和一致有界。乘上的平滑网格权重 \((\pi/\mathcal Q_T') f(s_j)\) 的最大值和总变差均为 \(O(T^{-3/2})(\|f\|_\infty+\operatorname{Lip}(f))\)。再次分部求和并除以 \(2\epsilon\asymp1/T\) 得 \(O(T^{-1/2})\)。这里保留了离散谱线，并在缩放能窗取连续极限。数值另在非对称正能窗核查 \(z=0,\pm1,\pm3,\pm8\)。[多格点日志](local-spectral-weights-output.txt)

## 尚待独立复核的事项

以上为对已有推导的逐段复核和新增定量估计，尚未由独立同行审读。近临界时的二维谱隙前因子及缩放轮廓在本记录中已核对。后续通过离散 Coulomb 参照建立近临界的精确 \(k=0\) 钉点。[统一临界证明](coulomb-pinning.md) · [最终科学审计](scientific-closure-audit.md)

