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
# Maximum number of vertices of an $n$-dimensional cube that only determine acute angles

Let $a(n)$ denote the maximum cardinality of a subset $S \subseteq \{0,1\}^n$ such that every
triple of distinct points $P, Q, R \in S$ determines a strictly acute angle $\angle PQR < \pi/2$
in $\mathbb{R}^n$ (equivalently, $(P - Q) \cdot (R - Q) > 0$, or there exists a coordinate $i$
with $P_i = R_i \ne Q_i$).

*References:*
- [A089676](https://oeis.org/A089676)
- [ErdosFuredi83] P. Erdős and Z. Füredi,
  ["The greatest angle among $n$ points in the $d$-dimensional Euclidean space"](https://doi.org/10.1016/S0304-0208(08)73398-X),
  *Ann. Discrete Math.* **17** (1983), 275–283.
- [Bevan06] D. Bevan,
  ["Sets of points determining only acute angles and some related colouring problems"](https://doi.org/10.37236/1038),
  *Electron. J. Combin.* **13** (2006), no. 1, #R12.
- [Harangi11] V. Harangi,
  ["Acute sets in Euclidean spaces"](https://doi.org/10.1137/100807809),
  *SIAM J. Discrete Math.* **25** (2011), no. 3, 1212–1229.
- [Randriambololona13] H. Randriambololona,
  ["$(2,1)$-Separating systems beyond the probabilistic bound"](https://doi.org/10.1007/s11856-012-0126-9),
  *Israel J. Math.* **195** (2013), 171–186.
- [Sugui26] M. A. P. Sugui,
  ["Formal Verification and Lower-Bound Records for Cubic Acute Sets (OEIS A089676) in Lean 4"](https://doi.org/10.5281/zenodo.24210870),
  Zenodo, 2026, and OEIS table [a089676_3.txt](https://oeis.org/A089676/a089676_3.txt).
-/

@[expose] public section

namespace OeisA89676

open Finset

/-- A subset $S \subseteq \{0,1\}^n$ is a cubic acute set if for every three distinct vertices
$p, q, r \in S$, there exists a coordinate $i \in \operatorname{Fin} n$ such that
$p_i = r_i \ne q_i$ (equivalently, $(p - q) \cdot (r - q) > 0$ in $\mathbb{Z}^n$). -/
def IsCubicAcuteSet {n : ℕ} (S : Finset (Fin n → Bool)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r →
    ∃ i : Fin n, p i = r i ∧ q i ≠ p i

open Classical in
/-- Maximum number of vertices of an $n$-dimensional hypercube $\{0,1\}^n$ that determine only
acute angles (OEIS A089676). -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Fin n → Bool), IsCubicAcuteSet S ∧ S.card = k}

@[category test, AMS 5 52]
theorem a_0 : a 0 = 1 := by
  sorry

@[category test, AMS 5 52]
theorem a_1 : a 1 = 2 := by
  sorry

@[category test, AMS 5 52]
theorem a_2 : a 2 = 2 := by
  sorry

@[category test, AMS 5 52]
theorem a_3 : a 3 = 4 := by
  sorry

@[category test, AMS 5 52]
theorem a_4 : a 4 = 5 := by
  sorry

@[category test, AMS 5 52]
theorem a_5 : a 5 = 6 := by
  sorry

@[category test, AMS 5 52]
theorem a_6 : a 6 = 8 := by
  sorry

@[category test, AMS 5 52]
theorem a_7 : a 7 = 9 := by
  sorry

/-- Danzer–Grünbaum and parity upper bound on the hypercube: for $n \ge 2$, $a(n) \le 2^{n-1}$. -/
@[category API, AMS 5 52]
theorem a_le_two_pow_pred {n : ℕ} (hn : 2 ≤ n) : a n ≤ 2 ^ (n - 1) := by
  sorry

/-- "Formula: If $k \le m \le n$, $a(k+2m) \ge a(k) a(m)$, $a(k+2m+3n) \ge a(k) a(m) a(n)$."
— David Bevan, 2006 [Bevan06]. -/
@[category API, AMS 5 52]
theorem a_mul_le_a_add_two_mul {k m : ℕ} (hkm : k ≤ m) :
    a k * a m ≤ a (k + 2 * m) := by
  sorry

/-- Three-factor composition bound [Bevan06]: for $k \le m \le n$,
$a(k) a(m) a(n) \le a(k + 2m + 3n)$. -/
@[category API, AMS 5 52]
theorem a_mul_three_le_a_add_two_mul_add_three_mul {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    a k * a m * a n ≤ a (k + 2 * m + 3 * n) := by
  sorry

/-- Harangi $s = 2$ prime composition bound [Harangi11, Theorem 3.14]: for prime $p$ and
$n_1, n_2, n_3 \le p$, $a(n_1) a(n_2) a(n_3) \le a(n_1 + n_2 + n_3 + 2p)$. -/
@[category API, AMS 5 52]
theorem a_mul_three_le_harangi_s2 {p n₁ n₂ n₃ : ℕ} (hp : p.Prime)
    (h₁ : n₁ ≤ p) (h₂ : n₂ ≤ p) (h₃ : n₃ ≤ p) :
    a n₁ * a n₂ * a n₃ ≤ a (n₁ + n₂ + n₃ + 2 * p) := by
  sorry

/--
"$a(16) \ge 129$, $a(17) \ge 130$, $a(18) \ge 132$, $a(19) \ge 133$, $a(20) \ge 136$,
$a(21) \ge 138$, $a(22) \ge 139$, $a(23) \ge 140$, $a(24) \ge 142$."
— Mar Allen Sugui, Nov 14 2026 [Sugui26].

Certified in standalone Lean 4.35.0 (`CubicAcuteSets.Records`); see [Sugui26].
-/
@[category research solved, AMS 5 52]
theorem lower_bounds_16_to_24 :
    129 ≤ a 16 ∧ 130 ≤ a 17 ∧ 132 ≤ a 18 ∧ 133 ≤ a 19 ∧ 136 ≤ a 20 ∧
      138 ≤ a 21 ∧ 139 ≤ a 22 ∧ 140 ≤ a 23 ∧ 142 ≤ a 24 := by
  sorry

/--
"I should also add that Erdős–Füredi claimed (without proof) a lower bound of $2^{n/4}$ which,
if correct, would be even better (but also non-constructive)."
— Hugues Randriambololona, Apr 08 2016 (referring to [ErdosFuredi83]).
-/
@[category research open, AMS 5 52]
theorem erdos_furedi_quarter_exp_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (2 : ℝ) ^ ((n : ℝ) / 4) ≤ (a n : ℝ) := by
  sorry

end OeisA89676
