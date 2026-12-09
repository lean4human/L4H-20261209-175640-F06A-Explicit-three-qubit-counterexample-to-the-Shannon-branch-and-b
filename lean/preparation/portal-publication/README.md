# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Explicit three-qubit counterexample to the Shannon branch-and-bound conjecture

## Original statement

    Take full support $R=I_3$. For $d,x\in\mathbb F_2^3$, strictly upper-triangular binary $Q'$ and binary $c$, let $b_{Q',c,d}(x)=2^{-3/2}(-1)^{d\cdot x+x^TQ'x}i^{\sum_j c_jx_j}$, where $d\cdot x$ and $x^TQ'x$ are computed in $\mathbb F_2$ and the exponent of $i$ is the ordinary integer sum. For a normalized $\psi$ put $p_{Q',c}(d)=|\sum_x\overline{b_{Q',c,d}(x)}\psi(x)|^2$ and $q(d)=|\sum_x b_{0,0,d}(x)\,|\psi(x)||^2$. The conjecture asserts $\min_{Q',c}H(p_{Q',c})\ge H(q)$ for every normalized state, with $H(r)=-\sum r\log r$ (natural log, $0\log0=0$). Order strings as $000,\dots,111$ (index $4x_0+2x_1+x_2$) and let $\psi=\frac1{\sqrt8}(1,0,2,-1,1,0,0,1)$, which is normalized. Then $q=\frac1{16}(9,1,1,1,1,1,1,1)$ and $p_{0,0}=\frac14(1,1,0,0,0,1,0,1)$, so $H(p_{0,0})=\log4<\log16-\frac98\log3=H(q)$. Hence the conjectured inequality is false.

## Source or original work

    Mathesis: tarabunga-frau-haug-tirrito-piroli-2025-shannon-branch-bound, version 1.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23903315-a-counterexample-to-the-shannon-conjecture-following-eq-69-in-tarabunga-et/blob/07415df52a37376699a7ddbba5cd308672bfd7f8/versions/v1/manuscript/note.tex
    Statement location: quote_1: bytes 3619..3910 sha256 96ef417fc5b6fabcaba4a8e24a859fd52ed62f8ef51264ebee181feaaff8ae8e; quote_2: bytes 1851..1894 sha256 b86201b8ff6e77806c0f18766e66a5351b5239fd86955afbd51b84be0111405d; quote_3: bytes 2555..2618 sha256 6ec0ae21c2a8dae98bdb0f51eb9b12bed169d92a22a919ad82607dd97337037f
    Mathesis target: mathesis-papers/10.5281-zenodo.23903315-a-counterexample-to-the-shannon-conjecture-following-eq-69-in-tarabunga-et/direct-0f42dff8cbc86dc8a2c5cab5
    Source SHA-256: 33442ac7b4bbb4cbac56f89dce286c4b36d74ee28ed27b8db8fa2fb919355943
    Target SHA-256: 7552d35da0a5b5c3e3abee97c1aaefacd7c51eddd924659e8236bcdfe7d8e0af
    Public package SHA-256: 32b3cb0d46bbcff783aaa468e8a486155ecaf50e7c41bc374c8d47b26dd11aa9

## Definitions and assumptions

    definitions: Full support ($R=I_N$, $k=N$). For $d,x\in\mathbb F_2^N$, strictly upper-triangular binary $Q'$ and binary $c$, the stabilizer basis vector is $b_{Q',c,d}(x)=2^{-N/2}(-1)^{d\cdot x+x^TQ'x}i^{\sum_j c_jx_j}$, where $d\cdot x$ and $x^TQ'x$ are computed in $\mathbb F_2$ and the exponent of $i$ is the ordinary integer sum. For a normalized amplitude vector $\psi$, the overlap distribution is $p_{Q',c}(d)=|\sum_x\overline{b_{Q',c,d}(x)}\psi(x)|^2$ and the comparison distribution is $q(d)=|\sum_x b_{0,0,d}(x)|\psi(x)||^2$. Shannon entropy $H(r)=-\sum r\log r$ with natural log and $0\log 0=0$. The conjecture (eq:conjecture) at $R=I_3$ says $\min_{Q',c}H(p_{Q',c})\ge H(q)$ for every normalized state. Computational order $000,\dots,111$: the string $x_0x_1x_2$ has index $4x_0+2x_1+x_2$.
    
    domains: $\psi:\mathbb F_2^3\to\mathbb C$ (the witness is real); $d,x\in\mathbb F_2^3$; $Q'$ a $3\times3$ strictly upper-triangular matrix over $\mathbb F_2$; $c\in\mathbb F_2^3$.
    
    quantifiers: For the specific $\psi=\frac1{\sqrt8}(1,0,2,-1,1,0,0,1)$: for all $d$, $q(d)$ and $p_{0,0}(d)$ have the displayed values; and it is not the case that for all normalized $\psi'$ and all admissible $(Q',c)$, $H(q_{\psi'})\le H(p_{Q',c,\psi'})$.
    
    assumptions: None beyond the definitions: the witness is explicit; $R=I_3$, $Q'=0$, $c=0$.
    
    boundaries: Zero amplitudes occur at three strings; $0\log0=0$. The gap $H(q)-H(p)=\frac18\log(2^{16}/3^9)>0$ is strict.
    
    nonvacuity: The witness is explicit, normalized (squares sum to 8, divided by 8), and $Q'=0$ is strictly upper triangular; the refutation is a concrete existential.
    
    prerequisites: Direct computation of the Walsh transforms $W(1,0,2,-1,1,0,0,1)^T=(4,4,0,0,0,4,0,-4)^T$ and $W(1,0,2,1,1,0,0,1)^T=(6,2,-2,2,2,2,-2,-2)^T$, and $65536>19683$.
