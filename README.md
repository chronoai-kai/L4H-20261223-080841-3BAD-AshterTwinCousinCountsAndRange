# Counts and finite range for sums of a twin prime and a cousin prime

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Writing an even number as the sum of a twin prime and a cousin prime

https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A401/A401368.seq

Paper 6b2b65d6ca2843b0b3995fe8 / 5 / root

SHA-256: 4d5fcce0ebe1d39caeac8b516914060c2a6a4f18d6c7e421bb040e6db2c7393f

OEIS A401368, revision six, lines two to eight and nineteen, initial values, definitions, verified interval, example and offset

%S A401368 0,0,1,1,2,1,3,3,3,4,4,5,4,3,5,3,3,4,2,3,4,4,4,6,5,4,7,3,3,5,3,3,4,2,
%T A401368 3,5,5,4,7,4,5,8,5,4,6,2,2,5,3,4,5,4,4,8,8,8,12,7,6,11,5,5,9,4,5,6,3,
%U A401368 2,8,7,7,11,5,5,9,5,5,8,4,4,6,2,3,8,7,6,10,4,4,8,5,5,8
%N A401368 Number of ways to write 2n as p + q with p a twin prime and q a cousin prime.
%C A401368 Here a twin prime is a prime p with p-2 or p+2 prime (A001097), and a cousin prime is a prime q with q-4 or q+4 prime (A023200, A046132).
%C A401368 Conjecture: a(n) > 0 for all n > 2, i.e., every even number greater than 4 is the sum of a twin prime and a cousin prime. Verified for 2n <= 3.4*10^10.
%e A401368 a(15) = 5: 30 = 7 + 23 = 11 + 19 = 13 + 17 = 17 + 13 = 19 + 11.
%o A401368 (PARI) tw(p)=isprime(p)&&(isprime(p+2)||(p>2&&isprime(p-2)))
%o A401368 co(p)=isprime(p)&&(isprime(p+4)||(p>4&&isprime(p-4)))
%o A401368 a(n)=sum(p=2, 2*n-2, tw(p)&&co(2*n-p))
%o A401368 (Python)
%o A401368 from sympy import isprime
%o A401368 def co(p): return isprime(p) and (isprime(p+4) or (p > 4 and isprime(p-4)))
%o A401368 def tw(p): return isprime(p) and (isprime(p+2) or (p > 2 and isprime(p-2)))
%o A401368 def a(n): return sum(1 for p in range(2, 2*n-1) if tw(p) and co(2*n-p))
%Y A401368 Cf. A001097, A023200, A046132, A002375, A007534.
%K A401368 nonn
%O A401368 1,5
