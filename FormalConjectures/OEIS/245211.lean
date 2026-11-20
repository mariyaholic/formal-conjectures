/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Sum of $d \cdot \tau(d)$ over proper divisors $d$ of $n$

The sequence $a(n)$ is the sum of $d \cdot \tau(d)$ over all proper divisors $d < n$ of $n$,
where $\tau(d)$ is the number of divisors of $d$:
$$a(n) = \sum_{d \mid n, d < n} d \cdot \tau(d)$$

*References:*
- [A245211](https://oeis.org/A245211)
- [Sugui26] M. A. P. Sugui,
  ["Formal Verification of Parity Obstructions and Fixed-Point Exclusions for Proper-Divisor Moments (OEIS A245211) in Lean 4"](https://doi.org/10.5281/zenodo.24372701),
  Zenodo, 2026.
-/

@[expose] public section

namespace OeisA245211

open Finset
open scoped ArithmeticFunction.Omega

/-- Sum over all proper divisors $d$ of $n$ of $d \cdot \tau(d)$, where $\tau(d)$ is the
number of divisors of $d$. -/
def a (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d * d.divisors.card

/-- Full divisor moment $S(n) = \sum_{d \mid n} d \cdot \tau(d) = a(n) + n \cdot \tau(n)$
(OEIS A060640). -/
def fullMoment (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d * d.divisors.card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by
  decide

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 5 := by
  decide

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by
  decide

@[category test, AMS 11]
theorem a_21 : a 21 = 21 := by
  decide

/-- "Formula: $a(p) = 1$ for prime $p$." — Jaroslav Krizek, Jul 14 2014. -/
@[category API, AMS 11]
theorem a_prime {p : ℕ} (hp : p.Prime) : a p = 1 := by
  sorry

/-- "Formula: $a(2p) = 2p + 5$ for prime $p > 2$." — Jaroslav Krizek, Jul 14 2014. -/
@[category API, AMS 11]
theorem a_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : a (2 * p) = 2 * p + 5 := by
  sorry

/-- Closed-form semiprime identity: for primes $p < q$, $a(p q) = 1 + 2p + 2q$; see [Sugui26]. -/
@[category API, AMS 11]
theorem a_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    a (p * q) = 1 + 2 * p + 2 * q := by
  sorry

/-- Prime-power congruence: for prime $p$ and $k \ge 1$, $a(p^k) \equiv 1 \pmod{p}$,
so no prime power is a fixed point of $a$; see [Sugui26]. -/
@[category API, AMS 11]
theorem a_prime_pow_mod {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    a (p ^ k) % p = 1 := by
  sorry

/-- Fundamental Dominance Inequality: if $n = k m$ with $1 < k$, $1 < m$, and $k \le \tau(m)$,
then $a(n) \ge n + 1$; see [Sugui26]. -/
@[category API, AMS 11]
theorem le_a_of_mul_le_card_divisors {k m : ℕ} (hk : 1 < k) (hm : 1 < m)
    (hkm : k ≤ m.divisors.card) :
    k * m + 1 ≤ a (k * m) := by
  sorry

/-- Every even integer $2m$ with $m \ge 2$ satisfies $a(2m) \ge 2m + 1$, and no positive even
integer satisfies $a(n) = n$.

Proved in standalone Lean 4.35.0 (`OeisA245211.ne_self_of_even`); see [Sugui26]. -/
@[category research solved, AMS 11]
theorem a_ne_self_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) : a n ≠ n := by
  sorry

/-- Among multiples of $3$, $n = 21$ is the unique fixed point $a(n) = n$.

Proved in standalone Lean 4.35.0 (`OeisA245211.three_dvd_fixedPoint_iff_eq_21`); see [Sugui26]. -/
@[category research solved, AMS 11]
theorem a_eq_self_iff_of_three_dvd {n : ℕ} (h3 : 3 ∣ n) : a n = n ↔ n = 21 := by
  sorry

/-- General Parity Obstruction: if $a(n) = n$ with $n > 0$, $\tau(n)$ is even, and $p^e \parallel n$
for a prime $p$, then $e \equiv 0 \pmod{4}$ or $e \equiv 1 \pmod{4}$.

Proved in standalone Lean 4.35.0 (`OeisA245211.exact_exponent_mod_four_of_isFixedPoint`);
see [Sugui26]. -/
@[category research solved, AMS 11]
theorem exact_exponent_mod_four_of_a_eq_self {n p e : ℕ} (hn : 0 < n) (hfp : a n = n)
    (htau : Even n.divisors.card) (hp : p.Prime) (hdvd : p ^ e ∣ n) (hndvd : ¬ p ^ (e + 1) ∣ n) :
    e % 4 = 0 ∨ e % 4 = 1 := by
  sorry

/-- Sharpened Dominance Bound: if $a(n) = n$ and $n = p^e m$ with $p$ prime, $\gcd(p^e, m) = 1$,
$1 \le e$, and $1 < m$, then $e \cdot \tau(m) < p$.

Proved in standalone Lean 4.35.0 (`OeisA245211.sharpened_dominance_bound`); see [Sugui26]. -/
@[category research solved, AMS 11]
theorem mul_card_divisors_lt_prime_of_a_eq_self {p e m : ℕ} (hp : p.Prime)
    (hcop : (p ^ e).Coprime m) (he : 1 ≤ e) (hm : 1 < m) (hfp : a (p ^ e * m) = p ^ e * m) :
    e * m.divisors.card < p := by
  sorry

/-- Unconditional $\Omega(n) \le 4$ classification: $n = 21$ is the unique positive integer with
$\Omega(n) \le 4$ satisfying $a(n) = n$.

Proved in standalone Lean 4.35.0 (`OeisA245211.fixedPoint_eq_21_of_omegaBig_le_four`);
see [Sugui26]. -/
@[category research solved, AMS 11]
theorem a_eq_self_iff_of_cardFactors_le_four {n : ℕ} (hn : 0 < n) (hΩ : Ω n ≤ 4) :
    a n = n ↔ n = 21 := by
  sorry

/-- $\Omega(n) = 5$ reduction: any fixed point $a(n) = n$ with $\Omega(n) = 5$ is squarefree and
its smallest prime factor satisfies $p \ge 17$.

Proved in standalone Lean 4.35.0 (`OeisA245211.omegaFive_must_be_squarefree_ge_17`);
see [Sugui26]. -/
@[category research solved, AMS 11]
theorem squarefree_and_minFac_ge_17_of_cardFactors_eq_five {n : ℕ} (hn : 0 < n)
    (hfp : a n = n) (hΩ : Ω n = 5) :
    Squarefree n ∧ 17 ≤ n.minFac := by
  sorry

/--
"Are there any other solutions to A245211(n) = n besides n = 21?" — Jaroslav Krizek, Jul 14 2014.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 0 < n) : a n = n ↔ n = 21 := by
  sorry

end OeisA245211
