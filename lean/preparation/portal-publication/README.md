# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős–Graham conjecture on a quadratic upper bound for consecutive powerful parts

## Original statement

    For every fixed positive integer $k$, do there exist a constant $C_k>0$ and a threshold such that $G_2(n,k)<C_k n^2$ for every positive integer $n$ beyond the threshold?

## Source or original work

    Paul Erdős and Ronald L. Graham, Old and New Problems and Results in Combinatorial Number Theory, Monographies de L’Enseignement Mathématique 28, 1980. Section 8, Diophantine Problems, printed page 68. The display introduced by “Perhaps” after the definition of the block product.

## Definitions and assumptions

    For a positive integer $m=\prod_p p^{v_p(m)}$ and an integer $r\ge 2$, its $r$-full part is $B_r(m)=\prod_{p:\,v_p(m)\ge r}p^{v_p(m)}$. Each factor includes the full exponent of the prime in $m$. Write $G_r(n,k)=\prod_{i=1}^{k}B_r(n+i)$ for positive integers $n,k$. An empty product is $1$.

## Source attribution

Authors: Paul Erdős, Ronald L. Graham

Location: Section 8, Diophantine Problems, printed page 68. The display introduced by “Perhaps” after the definition of the block product.

Wouter van Doorn gave the Pell construction and Terence Tao verified the lifting. Boris Alexeev formalized the disproof with Aristotle. Feng and coauthors report Aletheia’s independent rediscovery.

Previous manuscript commit: `ecfc66230243a3cdd11a2104b6396df26ddf654f`

## 中文题名

埃尔德什与格雷厄姆关于连续整数强幂部分乘积的二次上界猜想

## 中文题面

对每个固定的正整数 $k$，是否存在常数 $C_k>0$ 和一个阈值，使得每个超过阈值的正整数 $n$ 都满足 $G_2(n,k)<C_k n^2$？

## 中文假设

设正整数 $m$ 的素因数分解为 $m=\prod_p p^{v_p(m)}$。对整数 $r\ge 2$，$m$ 的 $r$ 阶强幂部分为 $B_r(m)=\prod_{p:\,v_p(m)\ge r}p^{v_p(m)}$，每个保留的素因数取它在 $m$ 中的完整指数。对正整数 $n,k$，记 $G_r(n,k)=\prod_{i=1}^{k}B_r(n+i)$。空积为 $1$。

## 中文来源说明

保罗·埃尔德什、罗纳德·格雷厄姆，《组合数论的新老问题与结果》，L’Enseignement Mathématique 专著第 28 卷，1980 年。 第八节「丢番图问题」，印刷第 68 页。定义连乘积之后，以“Perhaps”开头的陈述。
