# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counts and finite range for sums of a twin prime and a cousin prime

## Original statement

    For an integer $n\ge 1$, let $a(n)$ count ordered pairs of primes $(p,q)$ with $p+q=2n$ for which at least one of $p-2,p+2$ is prime and at least one of $q-4,q+4$ is prime. Thus $p$ belongs to a twin prime pair and $q$ to a cousin prime pair. We allow $p=q$.
    
    For indices $1$ to $93$, the counts in order are given below. Continue from one row to the next.
    
    $(0,0,1,1,2,1,3,3,3,4,4,5,4,3,5,3)$
    
    $(3,4,2,3,4,4,4,6,5,4,7,3,3,5,3,3)$
    
    $(4,2,3,5,5,4,7,4,5,8,5,4,6,2,2,5)$
    
    $(3,4,5,4,4,8,8,8,12,7,6,11,5,5,9,4)$
    
    $(5,6,3,2,8,7,7,11,5,5,9,5,5,8,4,4)$
    
    $(6,2,3,8,7,6,10,4,4,8,5,5,8)$
    
    For $n=15$, exactly five pairs contribute, giving $$30=7+23=11+19=13+17=17+13=19+11.$$
    
    Every even integer $2n$ with $6\le 2n\le 34\,000\,000\,000$ has at least one such representation.

## Source or original work

    Ali Ashter gave the counts, example and verification through thirty four billion in A401368. Paul Bilokon previously reported coverage through one hundred million in Theorem 2.1 of his paper on Polignac families.

## Definitions and assumptions

    Use positive primes and allow either neighbor in each test. The two summands may coincide and their prime pairs may overlap. Each ordered pair counts once regardless of how many neighbors qualify.
