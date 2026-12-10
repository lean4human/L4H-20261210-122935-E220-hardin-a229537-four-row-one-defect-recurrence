# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s A229537 recurrence for four-row colourings with one defect

## Original statement

    For each integer $n\ge 1$, consider $4\times n$ arrays with entries in $\{0,1,2\}$. Use row indices $i=0,1,2,3$ and column indices $j=0,\ldots,n-1$. Join $(i,j)$ to $(i,j+1)$, $(i,j)$ to $(i+1,j+1)$, and $(i+1,j)$ to $(i,j+1)$ whenever both sites lie in the array. Count each bond once. A bond is a defect if its endpoints have the same colour.
    
    Let $a(n)$ count arrays with exactly one defect that obey the following colour rule. When reading rows from top to bottom and each row from left to right, every occurrence of a colour $c$ must be preceded by an occurrence of each colour smaller than $c$.
    
    Does the following recurrence hold for every integer $n\ge 15$?
    
    $$
    \begin{aligned}
    a(n)={}&6a(n-1)+23a(n-2)-102a(n-3)\\
     &-288a(n-4)+250a(n-5)+787a(n-6)\\
     &-238a(n-7)-741a(n-8)+124a(n-9)\\
     &+196a(n-10)-16a(n-11)-16a(n-12).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229537 (entry dated September 25, 2013), NAME, OFFSET and the empirical FORMULA.

## Definitions and assumptions

    The strip has four rows, open boundaries, and exactly one monochromatic bond among the specified bonds. The recurrence is evaluated in $\mathbb{Z}$.
