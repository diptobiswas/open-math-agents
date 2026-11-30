# Factoring the remaining inputs for A128276

The full proof checks the same 1,648 residual inputs in [the finite certificate](PrefixCertificate.md). For an input below 25,000,000, the new factor finder first computes its greatest common divisor with 5,000 factorial. Every composite input in that range has a prime factor at most 5,000. A proper common divisor of a product of two primes identifies one of its factors. The proof falls back to trial division where needed. Lean also verifies the literal value of the factorial.

The [standalone Lean proof](GcdCertificate.lean) proves both clauses of the registered theorem. The [pinned checker verdict](gcd-verdict.json) records all axioms used. On the same machine this replay took 281.38 seconds and the previously submitted compact version took 413.53 seconds. Both measurements cover the complete checker invocation.
