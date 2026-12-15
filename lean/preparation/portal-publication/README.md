# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Unbounded monochromatic odd girth in edge-coloured complete graphs

## Original statement

    For each positive integer $n$, let $f(n)$ be the least integer $m$ such that every $n$-colour edge colouring of $K_{2^n+1}$ contains a monochromatic odd cycle of length at most $m$. Is $f(n)$ unbounded? Equivalently, for every length threshold $r$, does there exist a positive integer $n$ and an $n$-colour edge colouring of $K_{2^n+1}$ in which every monochromatic odd cycle has length at least $r$?

## Source or original work

    UCSD Erdős graph theory problem collection, Decomposing a complete graph to avoid small odd cycles, second Problem.

## Definitions and assumptions

    The length threshold $r$ is a nonnegative integer. Each unordered pair of distinct vertices receives one colour from the palette. A cycle is simple and has length at least $3$.

## Source attribution

Authors: Paul Erdős, Ronald L. Graham

Location: UCSD Erdős graph theory problem collection, Decomposing a complete graph to avoid small odd cycles, second Problem

The UCSD entry labels the question as proposed by Erdős and Graham. Day and Johnson attribute the explicit unboundedness question to Fan Chung and answer it affirmatively in Theorem 2 of their 2017 preprint revision.

Previous manuscript commit: `02fe23c5ddd9cc8c31bcf14b563710891288f12b`

## 中文题名

完全图边染色中单色奇围长的无界性

## 中文题面

对每个正整数 $n$，令 $f(n)$ 为满足下述条件的最小整数 $m$：完全图 $K_{2^n+1}$ 的每个 $n$ 色边染色都含有长度至多为 $m$ 的单色奇圈。问 $f(n)$ 是否无界。等价地，是否对每个长度阈值 $r$，都存在正整数 $n$ 和 $K_{2^n+1}$ 的一个 $n$ 色边染色，使其中每个单色奇圈的长度都至少为 $r$？

## 中文假设

阈值 $r$ 为非负整数。每对不同顶点构成一条无向边，边取调色板中的一种颜色。圈为长度至少为 $3$ 的简单圈。

## 中文来源说明

UCSD 埃尔德什图论问题集，《分解完全图以避开短奇圈》，第二个 Problem。

## Mathematical value

A fixed target captures the existence of a colouring at each finite length threshold, the subquestion answered by Day and Johnson.

## 中文价值说明

固定目标逐个核验长度阈值所需的染色存在性，对应 Day 与 Johnson 已解答的子问。
