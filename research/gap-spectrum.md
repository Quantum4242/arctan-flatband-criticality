# 反正切无限链的零模谱隙与带隙内量子化

采用 \((1,1)\) 模型的纵向能量单位 \(J>0\)。记 \(e=E/J\)，\(b(n)=g\arctan(n/\xi)\)，\(q=g\pi/2=2+2\epsilon\)，\(c_0=4\xi/\pi\)，\(\epsilon>0\)。本质谱在中央留下 \((-2\epsilon,2\epsilon)\)。零能转折点 \(T=\xi\tan(2/g)\)，在 \(\epsilon\downarrow0\) 时 \(T\sim c_0/(2\epsilon)\)。

## 结论

令 \(e_j\) 为第 \(j\) 个正的带隙内本征值，\(e_0=0,e_{-j}=-e_j\)。固定任意 \(s_0<1\)。当 \(\epsilon\downarrow0\)，对所有 \(|e_j|\le 2\epsilon s_0\) 一致成立
\[
 \frac{\sqrt{c_0}}{2}\big[\sqrt{T(e_j)}-\sqrt{T(-e_j)}\big]
 =j+o(1),\qquad T(e)=\xi\tan((2+e)/g).
\]
每个落在该窗内部的匹配根附近有唯一简单本征值。特别对固定整数 \(j\)，
\[
 \frac{T^{3/2} E_j}{2J\sqrt{c_0}}\longrightarrow j.
\]
零能离最近激发态的真正谱隙因此为
\[
 \Delta_0\sim \frac{2J\sqrt{c_0}}{T^{3/2}}
 \sim \frac{4\sqrt2\,J}{c_0}\epsilon^{3/2}.
\]
零能离本质谱边缘仅给 \(2J\epsilon\)。实际谱隙与该距离之比趋于零。

在这一窗口，还可按 \(s=e/(2\epsilon)\) 读出本征值数的极限。若 \(0<s<1\)，把 \(N_T(s)\) 定义为 \(0<e\le2\epsilon s\) 的本征值数，则
\[
 \frac{N_T(s)}{\sqrt T}\longrightarrow
 \frac{\sqrt{c_0}}{2}\left[(1-s)^{-1/2}-(1+s)^{-1/2}\right].
\]
在 \(s\) 的紧子区间内，可进一步用下文光滑相位 \(\mathcal Q_T(e)\) 表示相邻间距为 \(\pi/\mathcal Q_T'(e_j)\,[1+o(1)]\)。

## 半轴 Airy 相位的统一估计

对于 \(|e|\le 2\epsilon s_0\)，正轴上的衰减态 \(u(e)\) 满足
\[
 u_{n+1}+u_{n-1}=[b(n)-e]u_n .
\]
其转折点为 \(T(e)\asymp T\)，斜率为 \(g\xi/(\xi^2+T(e)^2)\)。在正半轴禁区取正衰减解，与零能情形用同一个 Airy 幅度约定来归一化。令 \(w\) 为已有 [临界复基解](local-amplitude.md)，满足 \(w_n\sim c_0^{-1/4}n^{1/4}e^{2i\sqrt{c_0n}}\)。对 \(n=0,1\)，有统一近似
\[
 u_n(e)=\operatorname{Im}\!\big[e^{i\vartheta(e)}\overline{w_n}\big]+o(1),
 \qquad
 \vartheta(e)=\frac{\pi}{2}\sqrt{c_0T(e)}+\frac{\pi}{4}.
\]
下面说明为什么 [零能匹配](local-amplitude.md) 的估计对这整个能量窗有效。首先，递推中把 \(b\) 换成 \(b-e\) 后，转折点以外单调性、斜率和所有变参数残差估计只依赖 \(T(e)\asymp T\) 及 \(g\) 位于固定紧邻域。其次，允许区内有精确式
\[
 2-[b(t)-e]=g\int_t^{T(e)}\frac{\xi\,ds}{\xi^2+s^2}.
\]
所以到转折点的积分相位与 \(\int_N^{T(e)}\sqrt{c_0(1/t-1/T(e))}\,dt\) 之差至多为 \(O(N^{-1/2}+T^{-1/2})\)，常数对窗口一致。再次，固定大 \(N\) 后，在 \(0,\ldots,N\) 的有限步递推趋于临界递推，其中 \(e=O(T^{-1})\) 一致。由正轴禁区衰减归一化选中 Ai，证明与零能记录相同。先令 \(T\to\infty\)，再移除固定的大 \(N\) 与 Airy 匹配距离，得到统一的 \(o(1)\)。

## 连接两个半轴与本征值编号

反射后，负半轴的衰减态是 \((-1)^n u_n(-e)\)（用 \(n\ge0\) 计离中心的距离）。用振幅系数分别乘两态，在中心需同时满足共同 \(u_0\) 与 \(u_1+u_{-1}=-eu_0\)。因此中心匹配条件可以写成两个非零实向量共线，
\[
 v(e)\parallel v(-e),\qquad
 v(e)=(u_0(e),\,u_1(e)+e\,u_0(e)/2).
\]
这个条件也覆盖某个半轴解的 \(u_0=0\)。若位于本质谱隙内，左右衰减解唯一，所以它正好等价于全链点谱。

令 \(\phi(e)\) 为 \(v(e)\) 的连续提升角。固定 \(T\)，可在窗口统一取足够远的禁区格点，把 \(u_{n_0}=1\) 固定。其右尾由谱参数处的半轴预解式给出。尾算子的对角减去 \(e\) 一致大于 2，保证该预解式解析，解与对 \(e\) 的导数均在 \(\ell^2\)。归一化的正因子不影响角度。差分 Wronskian 恒等式给
\[
 u_0\partial_e u_1-u_1\partial_e u_0=\sum_{n\ge1}u_n^2 .
\]
确切地，\(W_n-W_{n-1}=-u_n^2\)，且 \(W_n\to0\)。因此
\[
 \phi'(e)=\frac{\sum_{n\ge1}u_n^2+u_0^2/2}{\|v(e)\|^2}>0.
\]
全线条件于是化为 \(\phi(e)-\phi(-e)=j\pi\)；左端自 0 严格递增，所以编号唯一。这里沿用经典 Jacobi 振荡理论的 Wronskian 思路。 [Teschl 的 Jacobi 振荡理论](https://www.mat.univie.ac.at/~gerald/ftp/articles/OscJac.html)

最后定义 \(\chi(\theta)\) 为 \((\operatorname{Im}(e^{i\theta}\bar w_0),\operatorname{Im}(e^{i\theta}\bar w_1))\) 的提升角。临界复基的 Wronskian 为正，所以该向量是单位圆经保定向可逆线性映射的像。故 \(\chi(\theta+\pi)=\chi(\theta)+\pi\)，且导数有正下界与有限上界。统一的半轴相位估计给
\[
 \phi(e)-\phi(-e)=\chi(\vartheta(e))-\chi(\vartheta(-e))+o(1)
\]
（分别取连续角，常整数差在 \(e=0\) 消去）。在匹配点，利用逆映射的 Lipschitz 界得到 \(\mathcal Q_T(e_j)=j\pi+o(1)\)，其中 \(\mathcal Q_T(e)=\vartheta(e)-\vartheta(-e)\)。反过来，每个远离窗端的相位根的两侧有异号残差，由连续性与严格单调性得到唯一根。

\(T'(0)=(T^2+\xi^2)/(g\xi)\)，因此
\[
 \mathcal Q_T(e)=\frac{\pi T^{3/2}}{2\sqrt{c_0}}e+o(1)
 \qquad (e T^{3/2}\text{ 有界}).
\]
在整个紧 \(s\) 窗内，\(T(2\epsilon s)/T\to(1-s)^{-1}\)，于是得到计数式。相邻解的相位差为 \(\pi+o(1)\)。在紧窗中 \(\mathcal Q_T'\asymp T^{3/2}\) 且 \(\mathcal Q_T''=O(T^{5/2})\)，中值定理再给局部间距结论。

## 证据范围

`check_gap_spectrum.py` 独立构造开边界三对角矩阵，在正能窗中直接计算本征值，在最大转折距离之外留出禁区缓冲。它核对低阶间距和窗内量子化，不能替代无限算子的误差估计。当前解析证明尚未经独立审读。

