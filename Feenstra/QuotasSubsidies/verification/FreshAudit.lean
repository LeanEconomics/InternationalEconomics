import Mathlib
import TIOMonopoly.Multiproduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import RealExchangeRate.DFSStatic
import TIOEntryAccommodationExit.StackelbergSpenceDixit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import FeenstraDiscreteChoice.NestedLogit
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Equivalence of tariffs and quotas (Feenstra, Ch. 8, pp. 255–259)

Perfect competition in the home market: demand `D`, supply `S`, import demand `M = D − S`
(`quotaImportDemand`).

Small country (Figure 8.1), world price `p*`:
* `quotaPrice_unique`, `quota_binding_iff`: with `M` strictly decreasing the quota `X̄` pins down a
  unique home price `p₁` (`M p₁ = X̄`), and the quota binds (`X̄ < m₀ = M p*`) iff `p₁ > p*`.
* `tariffQuotaEquivalence` (p. 255): the tariff `t = p₁ − p*` gives the same price, consumption,
  output and imports as the quota; `tariffQuotaEquivalence_converse`: for each tariff the quota
  `X̄ = M(p* + t)` is equivalent.
* Welfare as areas (integrals of `D` and `S` over `[p*, p₁]`): `quotaConsumerLoss` (`a+b+c+d`),
  `quotaProducerGain` (`a`), `quotaRent` (`c = (p₁ − p*)m₁`), `quotaAreaB`, `quotaAreaD`,
  `quotaDeadweight` (`b + d`); `quotaDeadweight_eq` (`b + d = ∫(M − M(p₁))`),
  `quotaAreaB_nonneg`, `quotaAreaD_nonneg`, `quotaDeadweight_nonneg`.
* The four rent allocations (pp. 256–257), via `quotaWelfareChange` (rents kept at home as an
  argument): `quotaWelfare_homeLicences` and `quotaWelfare_auction` (`−(b+d)`),
  `quotaWelfare_rentSeeking` and `quotaWelfare_VER` (`−(b+c+d)`), `tariffWelfareChange` and
  `quotaWelfare_tariff_eq` (the tariff loss is `−(b+d)`), `quotaWelfare_VER_minus_tariff`
  (the extra VER loss is `c ≥ 0`).
* `quotaLinear_areas`: with linear `D = α − βp`, `S = γ + δp`, `b = δ(p₁−p*)²/2` and
  `d = β(p₁−p*)²/2`.

Large country (Figure 8.2), foreign export supply `X`:
* `largeCountryTariffEqm` and `largeCountry_tariffQuotaEquivalence`: the equivalent tariff is the
  wedge `p₁ − p*` between the home price and the foreign price under the quota.
* `largeCountry_rents` (p. 257): the rents `(p₁ − p*)m₁` are `c + e`, split at the free-trade
  price `p₀`; `quotaForeignDeadweight`, `quotaForeignDeadweight_nonneg`: the foreign deadweight
  loss `f` is nonnegative. (The home loss `b + d` and the VER loss `b + c + d` are the
  small-country lemmas with `p₀` in place of `p*`.)
* `equivalentTariff_printed_false`: the printed `t ≡ p₁ − p₀` (`p₀` the free-trade price, as in
  Figure 8.2) is not equivalent: a linear instance.
-/

namespace Feenstra.QuotasSubsidies

open intervalIntegral

/-- Feenstra, p. 255: the import demand curve `M = D − S`. -/
def quotaImportDemand (D S : ℝ → ℝ) (p : ℝ) : ℝ := D p - S p

/-- Feenstra, p. 255: with a strictly decreasing import demand, at most one price clears a quota
`X̄`. -/
theorem quotaPrice_unique {D S : ℝ → ℝ} {Xbar p p' : ℝ}
    (hM : StrictAnti (quotaImportDemand D S)) (hp : quotaImportDemand D S p = Xbar)
    (hp' : quotaImportDemand D S p' = Xbar) : p = p' :=
  hM.injective (hp.trans hp'.symm)

/-- Feenstra, p. 255: the quota `X̄ = M(p₁)` binds (is below free-trade imports `m₀ = M(p*)`) iff
the home price under the quota is above the world price. -/
theorem quota_binding_iff {D S : ℝ → ℝ} {pstar p1 : ℝ}
    (hM : StrictAnti (quotaImportDemand D S)) :
    quotaImportDemand D S p1 < quotaImportDemand D S pstar ↔ pstar < p1 :=
  hM.lt_iff_gt

/-- Feenstra, equivalence of tariffs and quotas (Bhagwati), p. 255: if the quota `X̄` is met at
the home price `p₁`, the tariff `t = p₁ − p*` gives the home price `p* + t = p₁`, which is the
only price at which imports equal `X̄`, and the same consumption, output and imports. (The book
prints `t ≡ p₁ − p₀`; in Figure 8.1 the world price is `p*`.) -/
theorem tariffQuotaEquivalence {D S : ℝ → ℝ} {pstar p1 Xbar : ℝ}
    (hM : StrictAnti (quotaImportDemand D S)) (hq : quotaImportDemand D S p1 = Xbar) :
    (∀ p, quotaImportDemand D S p = Xbar ↔ p = pstar + (p1 - pstar)) ∧
      D (pstar + (p1 - pstar)) = D p1 ∧ S (pstar + (p1 - pstar)) = S p1 ∧
      quotaImportDemand D S (pstar + (p1 - pstar)) = Xbar := by
  have he : pstar + (p1 - pstar) = p1 := by ring
  refine ⟨fun p => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_⟩
  · rw [he]; exact quotaPrice_unique hM h hq
  · rw [h, he]; exact hq
  · rw [he]
  · rw [he]
  · rw [he]; exact hq

/-- Feenstra, p. 255: conversely, for every tariff `t` there is an equivalent quota, namely
`X̄ = M(p* + t)`: the only price clearing that quota is `p* + t`. -/
theorem tariffQuotaEquivalence_converse {D S : ℝ → ℝ} {pstar t : ℝ}
    (hM : StrictAnti (quotaImportDemand D S)) (p : ℝ) :
    quotaImportDemand D S p = quotaImportDemand D S (pstar + t) ↔ p = pstar + t :=
  ⟨fun h => hM.injective h, fun h => by rw [h]⟩

/-- Feenstra, Figure 8.1, p. 255: the consumer surplus loss `a + b + c + d` from the price rise
`p* → p₁`. -/
noncomputable def quotaConsumerLoss (D : ℝ → ℝ) (pstar p1 : ℝ) : ℝ := ∫ p in pstar..p1, D p

/-- Feenstra, Figure 8.1, p. 255: the producer surplus gain `a`. -/
noncomputable def quotaProducerGain (S : ℝ → ℝ) (pstar p1 : ℝ) : ℝ := ∫ p in pstar..p1, S p

/-- Feenstra, p. 256: the quota rents `c = (p₁ − p*)m₁`. -/
def quotaRent (D S : ℝ → ℝ) (pstar p1 : ℝ) : ℝ := (p1 - pstar) * quotaImportDemand D S p1

/-- Feenstra, Figure 8.1: the production distortion `b = (p₁ − p*)y₁ − a`. -/
noncomputable def quotaAreaB (S : ℝ → ℝ) (pstar p1 : ℝ) : ℝ :=
  (p1 - pstar) * S p1 - quotaProducerGain S pstar p1

/-- Feenstra, Figure 8.1: the consumption distortion `d = (a+b+c+d) − (p₁ − p*)c₁`. -/
noncomputable def quotaAreaD (D : ℝ → ℝ) (pstar p1 : ℝ) : ℝ :=
  quotaConsumerLoss D pstar p1 - (p1 - pstar) * D p1

/-- Feenstra, Figure 8.1: the deadweight loss `b + d`. -/
noncomputable def quotaDeadweight (D S : ℝ → ℝ) (pstar p1 : ℝ) : ℝ :=
  quotaConsumerLoss D pstar p1 - quotaProducerGain S pstar p1 - quotaRent D S pstar p1

/-- Feenstra, Figure 8.1: `b + d` is the sum of the two triangles. -/
theorem quotaDeadweight_eq_add (D S : ℝ → ℝ) (pstar p1 : ℝ) :
    quotaDeadweight D S pstar p1 = quotaAreaB S pstar p1 + quotaAreaD D pstar p1 := by
  unfold quotaDeadweight quotaAreaB quotaAreaD quotaRent quotaImportDemand
  ring

/-- Feenstra, Figure 8.1(b): `b + d = ∫_{p*}^{p₁} (M(p) − M(p₁)) dp`, the area between the import
demand curve and the quota price. -/
theorem quotaDeadweight_eq {D S : ℝ → ℝ} (hD : Continuous D) (hS : Continuous S)
    (pstar p1 : ℝ) :
    quotaDeadweight D S pstar p1 =
      ∫ p in pstar..p1, (quotaImportDemand D S p - quotaImportDemand D S p1) := by
  unfold quotaDeadweight quotaConsumerLoss quotaProducerGain quotaRent
  have hMc : Continuous (quotaImportDemand D S) := hD.sub hS
  rw [intervalIntegral.integral_sub (hMc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  unfold quotaImportDemand
  rw [intervalIntegral.integral_sub (hD.intervalIntegrable _ _) (hS.intervalIntegrable _ _)]

/-- Feenstra, Figure 8.1: with supply increasing and `p* ≤ p₁`, area `b ≥ 0`. -/
theorem quotaAreaB_nonneg {S : ℝ → ℝ} (hS : Continuous S) (hmono : Monotone S) {pstar p1 : ℝ}
    (h : pstar ≤ p1) : 0 ≤ quotaAreaB S pstar p1 := by
  unfold quotaAreaB quotaProducerGain
  have hint : ∫ p in pstar..p1, (S p1 - S p) = (p1 - pstar) * S p1 - ∫ p in pstar..p1, S p := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hS.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
  rw [← hint]
  exact intervalIntegral.integral_nonneg h fun p hp => sub_nonneg.2 (hmono hp.2)

/-- Feenstra, Figure 8.1: with demand decreasing and `p* ≤ p₁`, area `d ≥ 0`. -/
theorem quotaAreaD_nonneg {D : ℝ → ℝ} (hD : Continuous D) (hanti : Antitone D) {pstar p1 : ℝ}
    (h : pstar ≤ p1) : 0 ≤ quotaAreaD D pstar p1 := by
  unfold quotaAreaD quotaConsumerLoss
  have hint : ∫ p in pstar..p1, (D p - D p1) = (∫ p in pstar..p1, D p) - (p1 - pstar) * D p1 := by
    rw [intervalIntegral.integral_sub (hD.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [← hint]
  exact intervalIntegral.integral_nonneg h fun p hp => sub_nonneg.2 (hanti hp.2)

/-- Feenstra, Figure 8.1: the deadweight loss `b + d` is nonnegative. -/
theorem quotaDeadweight_nonneg {D S : ℝ → ℝ} (hD : Continuous D) (hS : Continuous S)
    (hanti : Antitone D) (hmono : Monotone S) {pstar p1 : ℝ} (h : pstar ≤ p1) :
    0 ≤ quotaDeadweight D S pstar p1 := by
  rw [quotaDeadweight_eq_add]
  exact add_nonneg (quotaAreaB_nonneg hS hmono h) (quotaAreaD_nonneg hD hanti h)

/-- Feenstra, pp. 256–257: the home welfare change from the quota, `−(a+b+c+d) + a + R`, where
`R` is the part of the quota rents that stays at home. -/
noncomputable def quotaWelfareChange (D S : ℝ → ℝ) (pstar p1 rentKept : ℝ) : ℝ :=
  -quotaConsumerLoss D pstar p1 + quotaProducerGain S pstar p1 + rentKept

/-- Feenstra, p. 255: the home welfare change from a specific tariff `t` (consumer loss, producer
gain, tariff revenue `t·M(p* + t)`). -/
noncomputable def tariffWelfareChange (D S : ℝ → ℝ) (pstar t : ℝ) : ℝ :=
  -quotaConsumerLoss D pstar (pstar + t) + quotaProducerGain S pstar (pstar + t) +
    t * quotaImportDemand D S (pstar + t)

/-- Feenstra, p. 256, first allocation: licences given to home firms, which keep the rents `c`;
the loss is `−(b + d)`. -/
theorem quotaWelfare_homeLicences (D S : ℝ → ℝ) (pstar p1 : ℝ) :
    quotaWelfareChange D S pstar p1 (quotaRent D S pstar p1) = -quotaDeadweight D S pstar p1 := by
  unfold quotaWelfareChange quotaDeadweight; ring

/-- Feenstra, pp. 256–257, second allocation: rent seeking wastes the rents; the loss is
`−(b + c + d)`. -/
theorem quotaWelfare_rentSeeking (D S : ℝ → ℝ) (pstar p1 : ℝ) :
    quotaWelfareChange D S pstar p1 0 =
      -(quotaDeadweight D S pstar p1 + quotaRent D S pstar p1) := by
  unfold quotaWelfareChange quotaDeadweight; ring

/-- Feenstra, p. 257, third allocation: a well-organised auction collects the rents as revenue;
the loss is `−(b + d)`. -/
theorem quotaWelfare_auction (D S : ℝ → ℝ) (pstar p1 : ℝ) :
    quotaWelfareChange D S pstar p1 (quotaRent D S pstar p1) = -quotaDeadweight D S pstar p1 :=
  quotaWelfare_homeLicences D S pstar p1

/-- Feenstra, p. 257, fourth allocation: under a VER the foreign exporters earn the rents; the loss
is `−(b + c + d)`. -/
theorem quotaWelfare_VER (D S : ℝ → ℝ) (pstar p1 : ℝ) :
    quotaWelfareChange D S pstar p1 0 =
      -(quotaDeadweight D S pstar p1 + quotaRent D S pstar p1) :=
  quotaWelfare_rentSeeking D S pstar p1

/-- Feenstra, p. 256: the equivalent tariff `t = p₁ − p*` has the same welfare cost `−(b + d)`
as the quota with home licences. -/
theorem quotaWelfare_tariff_eq (D S : ℝ → ℝ) (pstar p1 : ℝ) :
    tariffWelfareChange D S pstar (p1 - pstar) = -quotaDeadweight D S pstar p1 := by
  have he : pstar + (p1 - pstar) = p1 := by ring
  unfold tariffWelfareChange quotaDeadweight quotaRent
  rw [he]; ring

/-- Feenstra, p. 257: the VER costs the importing country the rents `c ≥ 0` more than the
equivalent tariff (for a binding quota, `p₁ ≥ p*`, `m₁ ≥ 0`). -/
theorem quotaWelfare_VER_minus_tariff (D S : ℝ → ℝ) {pstar p1 : ℝ} (h : pstar ≤ p1)
    (hm : 0 ≤ quotaImportDemand D S p1) :
    tariffWelfareChange D S pstar (p1 - pstar) - quotaWelfareChange D S pstar p1 0 =
        quotaRent D S pstar p1 ∧ 0 ≤ quotaRent D S pstar p1 := by
  refine ⟨?_, mul_nonneg (sub_nonneg.2 h) hm⟩
  rw [quotaWelfare_tariff_eq, quotaWelfare_VER]; ring

/-- Feenstra, Figure 8.1 with linear curves `D = α − βp`, `S = γ + δp`: the triangles are
`b = δ(p₁ − p*)²/2` and `d = β(p₁ − p*)²/2`. -/
theorem quotaLinear_areas (α β γ δ pstar p1 : ℝ) :
    quotaAreaB (fun p => γ + δ * p) pstar p1 = δ * (p1 - pstar) ^ 2 / 2 ∧
      quotaAreaD (fun p => α - β * p) pstar p1 = β * (p1 - pstar) ^ 2 / 2 := by
  unfold quotaAreaB quotaAreaD quotaProducerGain quotaConsumerLoss
  constructor
  · rw [intervalIntegral.integral_add (f := fun _ => γ) (g := fun p => δ * p)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    ring
  · rw [intervalIntegral.integral_sub (f := fun _ => α) (g := fun p => β * p)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    ring

/-- Feenstra, Figure 8.2, p. 257: a large-country tariff equilibrium with tariff `t`: the foreign
price `p'` clears the market, `M(p' + t) = X(p')`, with export supply `X`. -/
def largeCountryTariffEqm (D S X : ℝ → ℝ) (t p' : ℝ) : Prop :=
  quotaImportDemand D S (p' + t) = X p'

/-- Feenstra, Figure 8.2, p. 257: under the quota `X̄` the home price `p₁` and the foreign price
`p*` satisfy `M(p₁) = X̄ = X(p*)`. With `M` decreasing and `X` increasing (strictly in one),
the tariff `t = p₁ − p*` is equivalent: its unique equilibrium has foreign price `p*` and home
price `p₁`. -/
theorem largeCountry_tariffQuotaEquivalence {D S X : ℝ → ℝ} {Xbar p1 pstar : ℝ}
    (hM : StrictAnti (quotaImportDemand D S)) (hX : Monotone X)
    (hq : quotaImportDemand D S p1 = Xbar) (hx : X pstar = Xbar) :
    ∀ p', largeCountryTariffEqm D S X (p1 - pstar) p' ↔ p' = pstar := by
  intro p'
  unfold largeCountryTariffEqm
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hM (show p' + (p1 - pstar) < p1 by linarith)
      have h2 := hX hlt.le
      linarith
    · have h1 := hM (show p1 < p' + (p1 - pstar) by linarith)
      have h2 := hX hgt.le
      linarith
  · intro h
    rw [h, show pstar + (p1 - pstar) = p1 by ring, hq, hx]

/-- Feenstra, Figure 8.2, p. 257: with free-trade price `p₀` between the foreign price `p*` and the
home price `p₁`, the quota rents `(p₁ − p*)m₁` split into `c = (p₁ − p₀)m₁` and
`e = (p₀ − p*)m₁`. -/
theorem largeCountry_rents (p0 p1 pstar m1 : ℝ) :
    (p1 - pstar) * m1 = (p1 - p0) * m1 + (p0 - pstar) * m1 := by ring

/-- Feenstra, Figure 8.2(b), p. 257: the foreign deadweight loss `f`, the fall in foreign producer
surplus `∫_{p*}^{p₀} X` less the rectangle `e = (p₀ − p*)X(p*)`. -/
noncomputable def quotaForeignDeadweight (X : ℝ → ℝ) (pstar p0 : ℝ) : ℝ :=
  (∫ p in pstar..p0, X p) - (p0 - pstar) * X pstar

/-- Feenstra, Figure 8.2(b), p. 257: with export supply increasing, `f ≥ 0`. -/
theorem quotaForeignDeadweight_nonneg {X : ℝ → ℝ} (hX : Continuous X) (hmono : Monotone X)
    {pstar p0 : ℝ} (h : pstar ≤ p0) : 0 ≤ quotaForeignDeadweight X pstar p0 := by
  unfold quotaForeignDeadweight
  have hint : ∫ p in pstar..p0, (X p - X pstar) =
      (∫ p in pstar..p0, X p) - (p0 - pstar) * X pstar := by
    rw [intervalIntegral.integral_sub (hX.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  rw [← hint]
  exact intervalIntegral.integral_nonneg h fun p hp => sub_nonneg.2 (hmono hp.1)

/-- Feenstra, p. 255, printed `t ≡ p₁ − p₀`: read with `p₀` the free-trade price (as in
Figure 8.2), this tariff is not equivalent to the quota. Instance: `M(p) = 10 − p`, `X(p) = p`,
free trade `p₀ = 5`; the quota `X̄ = 4` gives `p₁ = 6`, `p* = 4`; the tariff `p₁ − p₀ = 1` gives the
foreign price `9/2` and home price `11/2 ≠ 6`. -/
theorem equivalentTariff_printed_false :
    ¬ ∃ p', largeCountryTariffEqm (fun p => 10 - p) (fun _ => 0) (fun p => p) (6 - 5) p' ∧
      p' + (6 - 5) = 6 := by
  rintro ⟨p', h, hp⟩
  unfold largeCountryTariffEqm quotaImportDemand at h
  linarith

/-- Feenstra, p. 255 (instance check for `equivalentTariff_printed_false`): in that linear
example `p₀ = 5` is the free-trade price and the quota `X̄ = 4` gives `p₁ = 6`, `p* = 4`, and the
tariff `p₁ − p* = 2` is equivalent. -/
theorem equivalentTariff_instance :
    quotaImportDemand (fun p => 10 - p) (fun _ => 0) 5 = (5 : ℝ) ∧
      quotaImportDemand (fun p => 10 - p) (fun _ => 0) 6 = (4 : ℝ) ∧
      largeCountryTariffEqm (fun p => 10 - p) (fun _ => 0) (fun p => p) (6 - 4) 4 := by
  unfold largeCountryTariffEqm quotaImportDemand
  norm_num

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonequivalence of tariffs and quotas under imperfect competition (Feenstra, Ch. 8, pp. 259–263)

Domestic monopoly (Bhagwati 1965, Figure 8.3). Under a tariff `t` the monopolist is a price taker
at `p* + t` and produces `y₁` with `C'(y₁) = p* + t`; imports are `m₁ = D(p* + t) − y₁`. Under the
quota `m₁` it faces the residual demand `D − m₁`, with inverse `P` (`D(P(y)) = y + m₁`).
* `bhagwati_mr_below`: at `y₁ > 0` the marginal revenue on the residual curve is below
  `P(y₁) = C'(y₁)`.
* `bhagwati_quota_price` (p. 260): if `MR − MC` is decreasing, the quota output `y₂`
  (`MR(y₂) = MC(y₂)`) is below `y₁` and the quota price is `p₂ = P(y₂) > p* + t`.
* `bhagwati_example_output_falls`, `bhagwati_example_output_rises`: linear demand `D = 10 − p`,
  costs `y²/2`; both `y₂ < y₀` and `y₂ > y₀` (free-trade output `y₀`) occur, with `y₂` the
  profit maximiser on the residual demand.

Bertrand duopoly with a VER (Harris 1985, Figure 8.4). The text argues graphically; we use the
concrete linear model `x = 1 − p + q/2` (foreign), `y = 1 − q + p/2` (home), zero costs.
* `harris_bertrand_eqm`: the free-trade Bertrand equilibrium is `B = (2/3, 2/3)`, and it is the
  only one; `harris_reaction_elasticity` (fn 7): the foreign reaction elasticity is below one.
* `verForeignReaction`, `verForeignReaction_isBest`: under the VER `x ≤ x̄` the foreign firm's
  best response is the kinked curve `R*BX̄` (maximum of the free reaction and the constraint).
* `harris_leader_weak_gain`: the home firm, leading along that curve, gains weakly (`π_S ≥ π_B`)
  whenever `B` lies on it.
* `harris_ver_stackelberg` (p. 262): with `x̄` at the free-trade level `2/3`, the leader's optimum
  is `S = (13/18, 7/9)`; both prices rise, imports are unchanged, and both profits rise:
  `π_S = 49/108 > 4/9 = π_B` and `π*_S = 13/27 > 4/9 = π*_B` (p. 262, "facilitating practice").
-/

namespace Feenstra.QuotasSubsidies

/-- Feenstra, p. 260: on the residual inverse demand `P` (with `P' < 0`), marginal revenue at
`y₁ > 0` is `P(y₁) + y₁P'(y₁) < P(y₁)`. -/
theorem bhagwati_mr_below {P : ℝ → ℝ} {y1 dP mr : ℝ} (hP : HasDerivAt P dP y1)
    (hmr : HasDerivAt (fun y => y * P y) mr y1) (hdP : dP < 0) (hy : 0 < y1) : mr < P y1 := by
  have h2 : HasDerivAt (fun y => y * P y) (1 * P y1 + y1 * dP) y1 := (hasDerivAt_id y1).mul hP
  rw [hmr.unique h2]
  nlinarith

/-- Feenstra, Bhagwati (1965), Figure 8.3, p. 260: with strictly decreasing demand `D`, residual
inverse demand `P` (`D(P y) = y + m₁`), tariff output `y₁` (`C'(y₁) = p* + t`, imports
`m₁ = D(p* + t) − y₁`), `MR(y₁) < P(y₁)`, and `MR − MC` decreasing, the quota output `y₂`
(`MR(y₂) = MC(y₂)`) satisfies `y₂ < y₁` and the quota price exceeds the tariff price:
`p₂ = P(y₂) > p* + t`. -/
theorem bhagwati_quota_price {D P mr mc : ℝ → ℝ} {pstar t y1 y2 m1 : ℝ}
    (hD : StrictAnti D) (hres : ∀ y, D (P y) = y + m1) (hm1 : m1 = D (pstar + t) - y1)
    (htariff : mc y1 = pstar + t) (hmr1 : mr y1 < P y1)
    (hφ : Antitone fun y => mr y - mc y) (hfoc : mr y2 = mc y2) :
    y2 < y1 ∧ pstar + t < P y2 := by
  have hP1 : P y1 = pstar + t := hD.injective (by rw [hres, hm1]; ring)
  have hy : y2 < y1 := by
    by_contra h
    have := hφ (le_of_not_gt h)
    simp only at this
    linarith
  refine ⟨hy, ?_⟩
  rw [← hP1]
  by_contra h
  have h1 := hD.antitone (le_of_not_gt h)
  rw [hres, hres] at h1
  linarith

/-- Feenstra, Figure 8.3, p. 260, `y₂ < y₀` is possible: `D = 10 − p`, `C = y²/2`, `p* = 2`,
`t = 1/2`. Then `y₀ = 2`, `y₁ = 5/2`, `m₁ = 5`, `P(y) = 5 − y`; the quota output `y₂ = 5/3`
maximises `yP(y) − y²/2`, and `y₂ < y₀` while `p₂ = 10/3 > p* + t`. -/
theorem bhagwati_example_output_falls :
    (5 / 3 : ℝ) < 2 ∧ (2 : ℝ) + 1 / 2 < 5 - 5 / 3 ∧
      (∀ y : ℝ, y * (5 - y) - y ^ 2 / 2 ≤ 5 / 3 * (5 - 5 / 3) - (5 / 3) ^ 2 / 2) ∧
      (5 / 3 : ℝ) < 5 / 2 ∧ 2 + 1 / 2 < (5 : ℝ) - 5 / 3 := by
  have h := bhagwati_quota_price (D := fun p => 10 - p) (P := fun y => 5 - y)
    (mr := fun y => 5 - 2 * y) (mc := fun y => y) (pstar := 2) (t := 1 / 2) (y1 := 5 / 2)
    (y2 := 5 / 3) (m1 := 5) (fun a b hab => by simp only; linarith) (fun y => by ring)
    (by norm_num) (by norm_num) (by norm_num) (fun a b hab => by simp only; linarith)
    (by norm_num)
  refine ⟨by norm_num, by norm_num, fun y => by nlinarith [sq_nonneg (y - 5 / 3)], h.1, h.2⟩

/-- Feenstra, Figure 8.3, p. 260, `y₂ > y₀` is also possible: `D = 10 − p`, `C = y²/2`, `p* = 2`,
`t = 2`. Then `y₀ = 2`, `y₁ = 4`, `m₁ = 2`, `P(y) = 8 − y`; the quota output `y₂ = 8/3`
maximises `yP(y) − y²/2`, `y₀ < y₂ < y₁` and `p₂ = 16/3 > p* + t = 4`. -/
theorem bhagwati_example_output_rises :
    (2 : ℝ) < 8 / 3 ∧
      (∀ y : ℝ, y * (8 - y) - y ^ 2 / 2 ≤ 8 / 3 * (8 - 8 / 3) - (8 / 3) ^ 2 / 2) ∧
      (8 / 3 : ℝ) < 4 ∧ 2 + 2 < (8 : ℝ) - 8 / 3 := by
  have h := bhagwati_quota_price (D := fun p => 10 - p) (P := fun y => 8 - y)
    (mr := fun y => 8 - 2 * y) (mc := fun y => y) (pstar := 2) (t := 2) (y1 := 4)
    (y2 := 8 / 3) (m1 := 2) (fun a b hab => by simp only; linarith) (fun y => by ring)
    (by norm_num) (by norm_num) (by norm_num) (fun a b hab => by simp only; linarith)
    (by norm_num)
  exact ⟨by norm_num, fun y => by nlinarith [sq_nonneg (y - 8 / 3)], h.1, h.2⟩

/-- Feenstra, p. 261, linear Bertrand instance: demand for the foreign (imported) good
`x(p, q) = 1 − p + q/2`. -/
noncomputable def verForeignDemand (p q : ℝ) : ℝ := 1 - p + q / 2

/-- Feenstra, p. 261, linear Bertrand instance: demand for the home good `y(p, q) = 1 − q + p/2`. -/
noncomputable def verHomeDemand (p q : ℝ) : ℝ := 1 - q + p / 2

/-- Foreign profit `π* = p·x(p, q)` (zero costs). -/
noncomputable def verForeignProfit (p q : ℝ) : ℝ := p * verForeignDemand p q

/-- Home profit `π = q·y(p, q)` (zero costs). -/
noncomputable def verHomeProfit (p q : ℝ) : ℝ := q * verHomeDemand p q

/-- Feenstra, Figure 8.4(a), p. 262: in the linear instance the free-trade Bertrand equilibrium is
`B = (p, q) = (2/3, 2/3)`: each price is a global best response, and no other price pair is a
Bertrand equilibrium. -/
theorem harris_bertrand_eqm :
    ((∀ p', verForeignProfit p' (2 / 3) ≤ verForeignProfit (2 / 3) (2 / 3)) ∧
      ∀ q', verHomeProfit (2 / 3) q' ≤ verHomeProfit (2 / 3) (2 / 3)) ∧
    ∀ p q : ℝ, (∀ p', verForeignProfit p' q ≤ verForeignProfit p q) →
      (∀ q', verHomeProfit p q' ≤ verHomeProfit p q) → p = 2 / 3 ∧ q = 2 / 3 := by
  unfold verForeignProfit verHomeProfit verForeignDemand verHomeDemand
  refine ⟨⟨fun p' => by nlinarith [sq_nonneg (p' - 2 / 3)],
    fun q' => by nlinarith [sq_nonneg (q' - 2 / 3)]⟩, fun p q hp hq => ?_⟩
  have h1 := hp ((1 + q / 2) / 2)
  have h2 := hq ((1 + p / 2) / 2)
  have e1 : p = (1 + q / 2) / 2 := by nlinarith [sq_nonneg (p - (1 + q / 2) / 2)]
  have e2 : q = (1 + p / 2) / 2 := by nlinarith [sq_nonneg (q - (1 + p / 2) / 2)]
  constructor <;> linarith

/-- Feenstra, p. 261 and fn 7: the foreign reaction curve `r*(q) = (1 + q/2)/2` has slope `1/4`,
and its elasticity `r*'(q)·q/r*(q)` is below one for `q ≥ 0` (dampened response). -/
theorem harris_reaction_elasticity (q : ℝ) (hq : 0 ≤ q) :
    HasDerivAt (fun q : ℝ => (1 + q / 2) / 2) (1 / 4) q ∧ 1 / 4 * q / ((1 + q / 2) / 2) < 1 := by
  refine ⟨?_, ?_⟩
  · have := (((hasDerivAt_id q).div_const 2).const_add 1).div_const 2
    convert this using 1 <;> norm_num
  · rw [div_lt_one (by positivity)]; linarith

/-- Feenstra, Figure 8.4(b), p. 262: the foreign firm's reaction curve under the VER
`x(p, q) ≤ x̄`, the kinked curve `R*BX̄`: the larger of its free reaction `(1 + q/2)/2` and the
price `1 − x̄ + q/2` at which the constraint binds. -/
noncomputable def verForeignReaction (xbar q : ℝ) : ℝ := max ((1 + q / 2) / 2) (1 - xbar + q / 2)

/-- Feenstra, p. 262: `verForeignReaction` is the foreign firm's best response under the VER: it
satisfies the constraint and maximises `π*` among all constrained prices. -/
theorem verForeignReaction_isBest (xbar q : ℝ) :
    verForeignDemand (verForeignReaction xbar q) q ≤ xbar ∧
      ∀ p, verForeignDemand p q ≤ xbar →
        verForeignProfit p q ≤ verForeignProfit (verForeignReaction xbar q) q := by
  unfold verForeignReaction verForeignProfit verForeignDemand
  refine ⟨by linarith [le_max_right ((1 + q / 2) / 2) (1 - xbar + q / 2)], fun p hp => ?_⟩
  rcases le_total (1 - xbar + q / 2) ((1 + q / 2) / 2) with h | h
  · rw [max_eq_left h]; nlinarith [sq_nonneg (p - (1 + q / 2) / 2)]
  · rw [max_eq_right h]
    nlinarith [mul_nonneg (show 0 ≤ p - (1 - xbar + q / 2) by linarith)
      (show 0 ≤ p + (1 - xbar + q / 2) - (1 + q / 2) by linarith)]

/-- Feenstra, p. 262: a Stackelberg leader moving along a follower reaction curve `r` that passes
through the Bertrand point (`r q_B = p_B`) does at least as well as at `B`: `π_S ≥ π_B`. -/
theorem harris_leader_weak_gain {π : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {pB qB qS : ℝ} (hB : r qB = pB)
    (hS : ∀ q, π (r q) q ≤ π (r qS) qS) : π pB qB ≤ π (r qS) qS := by
  rw [← hB]; exact hS qB

/-- Feenstra, Harris (1985), Figure 8.4(b), p. 262: with the VER at the free-trade exports
`x̄ = 2/3`, the curve `R*BX̄` passes through `B`, the home firm's optimum along it is
`S = (p, q) = (13/18, 7/9)` (on the constraint), both prices rise, imports stay at `x̄`, and both
firms' profits rise: `π_S = 49/108 > π_B = 4/9` and `π*_S = 13/27 > π*_B = 4/9`. -/
theorem harris_ver_stackelberg :
    verForeignReaction (2 / 3) (2 / 3) = 2 / 3 ∧
      verForeignReaction (2 / 3) (7 / 9) = 13 / 18 ∧
      (∀ q, verHomeProfit (verForeignReaction (2 / 3) q) q ≤
        verHomeProfit (verForeignReaction (2 / 3) (7 / 9)) (7 / 9)) ∧
      (2 / 3 : ℝ) < 13 / 18 ∧ (2 / 3 : ℝ) < 7 / 9 ∧
      verForeignDemand (13 / 18) (7 / 9) = 2 / 3 ∧ verForeignDemand (2 / 3) (2 / 3) = 2 / 3 ∧
      verHomeProfit (13 / 18) (7 / 9) = 49 / 108 ∧ verHomeProfit (2 / 3) (2 / 3) = 4 / 9 ∧
      verForeignProfit (13 / 18) (7 / 9) = 13 / 27 ∧ verForeignProfit (2 / 3) (2 / 3) = 4 / 9 ∧
      (4 / 9 : ℝ) < 49 / 108 ∧ (4 / 9 : ℝ) < 13 / 27 := by
  have hS : verForeignReaction (2 / 3) (7 / 9) = 13 / 18 := by
    unfold verForeignReaction; rw [max_eq_right (by norm_num)]; norm_num
  refine ⟨?_, hS, fun q => ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num,
    by norm_num⟩
  · unfold verForeignReaction; rw [max_eq_left (by norm_num)]; norm_num
  · rw [hS]
    unfold verHomeProfit verHomeDemand verForeignReaction
    rcases max_choice ((1 + q / 2) / 2) (1 - 2 / 3 + q / 2) with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (q - 7 / 9), sq_nonneg (q - 5 / 7)]
  all_goals simp only [verForeignDemand, verHomeProfit, verHomeDemand, verForeignProfit]
  all_goals norm_num

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Quality choice: the free-trade equilibrium (Feenstra, Ch. 8, pp. 263–267)

Varieties `i` have characteristics `zᵢ : Z`, scalar quality `f(zᵢ)`, consumption `cᵢ`, unit costs
`gᵢ(zᵢ)`. Effective demand is `dᵢ = f(zᵢ)cᵢ` and the quality-adjusted price is `qᵢ = pᵢ/f(zᵢ)`.
For the firm's problem, `ι` indexes the firm's own products and the demand `d(q)` takes the other
firms' prices and income as fixed.

* `qualityUtility` (8.1), `qualityCESUtility` (8.2), `qualityAdjustedPrice`, `qualityEffective`.
* `quality_expenditure_eq`, `equation_8_3` (the Lagrangian in `(d, q)` form), and
  `equation_8_3_argmax`: `c` solves the consumer problem iff `d = fc` solves the problem in
  quality-adjusted form.
* `qualityProfitP`, `qualityProfitQ`, `equation_8_4` (the two profit expressions agree) and
  `equation_8_4_argmax` (`(p, z)` is optimal iff `(p/f(z), z)` is).
* `quality_characteristics_min` (generic: whenever profit is `∑ (rᵢ(q) − κᵢ(zᵢ))dᵢ(q)` with
  `dᵢ > 0` and `z` chosen with `q`, each `zᵢ` minimises `κᵢ`), `equation_8_5_min` (the optimal
  characteristics minimise `gᵢ/f`), `equation_8_5` (the first-order condition
  `(1/f)∂f/∂z = (1/gᵢ)∂gᵢ/∂z` at an interior minimum of `gᵢ/f`).
* `equation_8_6` (multiproduct first-order condition, from Tirole's `eq_1_6_separable`),
  `equation_8_7` (with symmetric demand derivatives, in elasticity form),
  `quality_costPriceRatio` (`(gⱼ/f)/(pⱼ/f) = gⱼ/pⱼ`), `equation_8_8` (a common markup `μ`
  gives `(μ − 1)/μ = 1/(−∑ⱼ ∂ln dᵢ/∂ln qⱼ)`), `quality_lerner` (`(μ − 1)/μ = (p − g)/p`).
-/

namespace Feenstra.QuotasSubsidies

open Finset

variable {ι Z : Type*} [Fintype ι]

/-- Feenstra, (8.1), p. 263: aggregate utility `U[f(z₁)c₁, …, f(z_N)c_N]`. -/
def qualityUtility (U : (ι → ℝ) → ℝ) (f : Z → ℝ) (z : ι → Z) (c : ι → ℝ) : ℝ :=
  U fun i => f (z i) * c i

/-- Feenstra, (8.2), p. 264: CES aggregate utility `∑ᵢ [f(zᵢ)cᵢ]^((σ−1)/σ)`. -/
noncomputable def qualityCESUtility (σ : ℝ) (f : Z → ℝ) (z : ι → Z) (c : ι → ℝ) : ℝ :=
  ∑ i, (f (z i) * c i) ^ ((σ - 1) / σ)

/-- Feenstra, p. 264: quality-adjusted prices `qᵢ = pᵢ/f(zᵢ)`. -/
noncomputable def qualityAdjustedPrice (f : Z → ℝ) (z : ι → Z) (p : ι → ℝ) (i : ι) : ℝ :=
  p i / f (z i)

/-- Feenstra, p. 265: effective (quality-adjusted) demand `dᵢ = f(zᵢ)cᵢ`. -/
def qualityEffective (f : Z → ℝ) (z : ι → Z) (c : ι → ℝ) (i : ι) : ℝ := f (z i) * c i

/-- Feenstra, p. 265: with `f > 0`, expenditure is the same in both forms, `∑ pᵢcᵢ = ∑ qᵢdᵢ`. -/
theorem quality_expenditure_eq {f : Z → ℝ} {z : ι → Z} (hf : ∀ i, f (z i) ≠ 0) (p c : ι → ℝ) :
    ∑ i, p i * c i = ∑ i, qualityAdjustedPrice f z p i * qualityEffective f z c i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold qualityAdjustedPrice qualityEffective
  field_simp [hf i]

/-- Feenstra, (8.3), p. 265: the consumer's Lagrangian rewritten in effective demands and
quality-adjusted prices. -/
theorem equation_8_3 {f : Z → ℝ} {z : ι → Z} (hf : ∀ i, f (z i) ≠ 0) (U : (ι → ℝ) → ℝ)
    (lam I : ℝ) (p c : ι → ℝ) :
    qualityUtility U f z c + lam * (I - ∑ i, p i * c i) =
      U (qualityEffective f z c) +
        lam * (I - ∑ i, qualityAdjustedPrice f z p i * qualityEffective f z c i) := by
  rw [quality_expenditure_eq hf]; rfl

/-- Feenstra, p. 265: the consumer problem in `c` (prices `p`) and in `d = f c` (prices `q`) are
the same problem: `c` is optimal in the budget set `{c ≥ 0, ∑ pc ≤ I}` iff `d = fc` is optimal in
`{d ≥ 0, ∑ qd ≤ I}`. -/
theorem equation_8_3_argmax {f : Z → ℝ} {z : ι → Z} (hf : ∀ i, 0 < f (z i))
    (U : (ι → ℝ) → ℝ) (I : ℝ) (p cstar : ι → ℝ) :
    ((0 ≤ cstar ∧ ∑ i, p i * cstar i ≤ I) ∧
        ∀ c, 0 ≤ c → ∑ i, p i * c i ≤ I → qualityUtility U f z c ≤ qualityUtility U f z cstar) ↔
      ((0 ≤ qualityEffective f z cstar ∧
          ∑ i, qualityAdjustedPrice f z p i * qualityEffective f z cstar i ≤ I) ∧
        ∀ d, 0 ≤ d → ∑ i, qualityAdjustedPrice f z p i * d i ≤ I →
          U d ≤ U (qualityEffective f z cstar)) := by
  have hf0 : ∀ i, f (z i) ≠ 0 := fun i => (hf i).ne'
  have hnn : ∀ c : ι → ℝ, 0 ≤ c ↔ 0 ≤ qualityEffective f z c := fun c =>
    ⟨fun h i => mul_nonneg (hf i).le (h i), fun h i =>
      nonneg_of_mul_nonneg_right (by simpa [qualityEffective, mul_comm] using h i) (hf i)⟩
  have hback : ∀ d : ι → ℝ, qualityEffective f z (fun i => d i / f (z i)) = d := fun d => by
    funext i; unfold qualityEffective; field_simp [hf0 i]
  rw [← hnn, ← quality_expenditure_eq hf0]
  refine and_congr Iff.rfl ⟨fun h d hd hb => ?_, fun h c hc hb => ?_⟩
  · have hd' : 0 ≤ fun i => d i / f (z i) := by rw [hnn, hback]; exact hd
    have hb' : ∑ i, p i * (d i / f (z i)) ≤ I := by
      rw [quality_expenditure_eq hf0, hback]; exact hb
    have := h _ hd' hb'
    unfold qualityUtility at this
    rwa [show (fun i => f (z i) * (d i / f (z i))) = d from hback d] at this
  · have := h (qualityEffective f z c) ((hnn c).1 hc) (by rwa [← quality_expenditure_eq hf0])
    exact this

/-- Feenstra, (8.4), left side, p. 265: profit `∑ᵢ (pᵢ − gᵢ(zᵢ))cᵢ` with `cᵢ = dᵢ(q)/f(zᵢ)` and
`q = p/f(z)`. -/
noncomputable def qualityProfitP (d : (ι → ℝ) → ι → ℝ) (f : Z → ℝ) (g : ι → Z → ℝ)
    (p : ι → ℝ) (z : ι → Z) : ℝ :=
  ∑ i, (p i - g i (z i)) * (d (qualityAdjustedPrice f z p) i / f (z i))

/-- Feenstra, (8.4), right side, p. 265: profit `∑ᵢ (qᵢ − gᵢ(zᵢ)/f(zᵢ))dᵢ(q)`. -/
noncomputable def qualityProfitQ (d : (ι → ℝ) → ι → ℝ) (f : Z → ℝ) (g : ι → Z → ℝ)
    (q : ι → ℝ) (z : ι → Z) : ℝ :=
  ∑ i, (q i - g i (z i) / f (z i)) * d q i

/-- Feenstra, (8.4), p. 265: the two profit expressions agree under the change of variables
`qᵢ = pᵢ/f(zᵢ)`. -/
theorem equation_8_4 {f : Z → ℝ} {z : ι → Z} (hf : ∀ i, f (z i) ≠ 0)
    (d : (ι → ℝ) → ι → ℝ) (g : ι → Z → ℝ) (p : ι → ℝ) :
    qualityProfitP d f g p z = qualityProfitQ d f g (qualityAdjustedPrice f z p) z := by
  unfold qualityProfitP qualityProfitQ
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold qualityAdjustedPrice
  field_simp [hf i]

/-- Feenstra, (8.4), p. 265: since prices and characteristics are chosen together, `(p, z)`
maximises the profit in `p`-form iff `(p/f(z), z)` maximises it in `q`-form. -/
theorem equation_8_4_argmax {f : Z → ℝ} (hf : ∀ x, f x ≠ 0) (d : (ι → ℝ) → ι → ℝ)
    (g : ι → Z → ℝ) (p : ι → ℝ) (z : ι → Z) :
    (∀ p' z', qualityProfitP d f g p' z' ≤ qualityProfitP d f g p z) ↔
      ∀ q' z', qualityProfitQ d f g q' z' ≤
        qualityProfitQ d f g (qualityAdjustedPrice f z p) z := by
  rw [← equation_8_4 (fun i => hf (z i))]
  constructor
  · intro h q' z'
    have hq : qualityAdjustedPrice f z' (fun i => q' i * f (z' i)) = q' := by
      funext i; unfold qualityAdjustedPrice; field_simp [hf (z' i)]
    have := h (fun i => q' i * f (z' i)) z'
    rwa [equation_8_4 (fun i => hf (z' i)), hq] at this
  · intro h p' z'
    rw [equation_8_4 (fun i => hf (z' i))]
    exact h _ _

/-- Feenstra, p. 265 (generic form of the characteristics argument): if profit is
`∑ᵢ (rᵢ(q) − κᵢ(zᵢ))dᵢ(q)`, demands depend on `z` only through `q`, `dᵢ(q) > 0`, and `z` is
optimal given `q`, then each `zᵢ` minimises `κᵢ`. -/
theorem quality_characteristics_min {d : (ι → ℝ) → ι → ℝ} {r : ι → (ι → ℝ) → ℝ}
    {κ : ι → Z → ℝ} {q : ι → ℝ} {z : ι → Z}
    (hmax : ∀ z' : ι → Z,
      ∑ i, (r i q - κ i (z' i)) * d q i ≤ ∑ i, (r i q - κ i (z i)) * d q i)
    (hd : ∀ i, 0 < d q i) (i : ι) (w : Z) : κ i (z i) ≤ κ i w := by
  classical
  have h := hmax (Function.update z i w)
  have e1 : ∑ j, (r j q - κ j (Function.update z i w j)) * d q j =
      (r i q - κ i w) * d q i + ∑ j ∈ univ.erase i, (r j q - κ j (z j)) * d q j := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [e1, ← Finset.add_sum_erase _ _ (mem_univ i)] at h
  have h2 : (r i q - κ i w) * d q i ≤ (r i q - κ i (z i)) * d q i := by linarith
  nlinarith [hd i]

/-- Feenstra, p. 265: at a joint optimum of (8.4) over `(q, z)` with positive demands, each
product's characteristics minimise unit cost per unit of quality `gᵢ/f`. -/
theorem equation_8_5_min {d : (ι → ℝ) → ι → ℝ} {f : Z → ℝ} {g : ι → Z → ℝ} {q : ι → ℝ}
    {z : ι → Z} (hmax : ∀ q' z', qualityProfitQ d f g q' z' ≤ qualityProfitQ d f g q z)
    (hd : ∀ i, 0 < d q i) (i : ι) (w : Z) : g i (z i) / f (z i) ≤ g i w / f w :=
  quality_characteristics_min (r := fun j q => q j) (κ := fun j x => g j x / f x)
    (fun z' => hmax q z') hd i w

/-- Feenstra, (8.5), p. 265: at an interior local minimum `z` of `g/f` (with `f, g > 0` and
derivatives `f'`, `g'`), relative marginal utility equals relative marginal cost:
`(1/f(z))·∂f/∂z = (1/g(z))·∂g/∂z`. -/
theorem equation_8_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {f' g' : StrongDual ℝ E} {z : E} (hmin : IsLocalMin (fun x => g x / f x) z)
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hfz : 0 < f z) (hgz : 0 < g z) :
    (1 / f z) • f' = (1 / g z) • g' := by
  set m := g z / f z with hm
  have hpos : ∀ᶠ x in nhds z, 0 < f x := hf.continuousAt.eventually (lt_mem_nhds hfz)
  have hloc : IsLocalMin (fun x => g x - m * f x) z := by
    filter_upwards [hmin, hpos] with x hx hfx
    have h1 : m ≤ g x / f x := hx
    rw [le_div_iff₀ hfx] at h1
    have h0 : g z - m * f z = 0 := by rw [hm]; field_simp; ring
    linarith
  have hd : HasFDerivAt (fun x => g x - m * f x) (g' - m • f') z := hg.sub (hf.const_mul m)
  have h0 := hloc.hasFDerivAt_eq_zero hd
  have hg' : g' = m • f' := sub_eq_zero.1 h0
  rw [hg', smul_smul, hm]
  congr 1
  field_simp

/-- Feenstra, (8.6), p. 266: the multiproduct first-order condition for `qᵢ`,
`dᵢ + ∑ⱼ (qⱼ − gⱼ/f)·∂dⱼ/∂qᵢ = 0`, with `κⱼ = gⱼ(zⱼ)/f(zⱼ)` and `ddⱼ = ∂dⱼ/∂qᵢ`. This is Tirole's
multiproduct monopoly condition (1.6) with constant marginal costs `κⱼ`. -/
theorem equation_8_6 [DecidableEq ι] {d : (ι → ℝ) → ι → ℝ} {κ q dd : ι → ℝ} {i : ι}
    (hopt : IsLocalMax
      (fun t => ∑ j, (Function.update q i t j - κ j) * d (Function.update q i t) j) (q i))
    (hd : ∀ j, HasDerivAt (fun t => d (Function.update q i t) j) (dd j) (q i)) :
    d q i + ∑ j, (q j - κ j) * dd j = 0 := by
  have hopt' : IsLocalMax (fun t => TIO.Monopoly.multiProfit (fun j p => d p j)
      (fun x => ∑ j, κ j * x j) (Function.update q i t)) (q i) := by
    refine hopt.congr (Filter.Eventually.of_forall fun t => ?_)
    unfold TIO.Monopoly.multiProfit
    simp only
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h := TIO.Monopoly.eq_1_6_separable (Cs := fun j x => κ j * x) (MC := κ) hopt' hd
    (fun j => by simpa using (hasDerivAt_id (d q j)).const_mul (κ j))
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  linarith

/-- Feenstra, (8.7), p. 266: with symmetric demand derivatives `∂dⱼ/∂qᵢ = ∂dᵢ/∂qⱼ` (CES), the
first-order condition (8.6) divided by `dᵢ` reads `1 + ∑ⱼ (1 − κⱼ/qⱼ)·∂ln dᵢ/∂ln qⱼ = 0`. Here
`dd i j = ∂dᵢ/∂qⱼ` and the elasticity is `dd i j · qⱼ/dᵢ`; `κⱼ/qⱼ = gⱼ/pⱼ`
(`quality_costPriceRatio`). -/
theorem equation_8_7 {dv κ q : ι → ℝ} {dd : ι → ι → ℝ} {i : ι}
    (hfoc : dv i + ∑ j, (q j - κ j) * dd j i = 0) (hsym : ∀ j, dd j i = dd i j)
    (hq : ∀ j, q j ≠ 0) (hdi : dv i ≠ 0) :
    1 + ∑ j, (1 - κ j / q j) * (dd i j * q j / dv i) = 0 := by
  have e : ∑ j, (1 - κ j / q j) * (dd i j * q j / dv i) =
      (∑ j, (q j - κ j) * dd j i) / dv i := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j]; field_simp [hq j]
  rw [e, show ∑ j, (q j - κ j) * dd j i = -dv i by linarith]
  field_simp; ring

/-- Feenstra, p. 266: the cost–price ratio is the same in nominal and quality-adjusted terms,
`(gⱼ/f)/(pⱼ/f) = gⱼ/pⱼ`. -/
theorem quality_costPriceRatio {g p fz : ℝ} (hf : fz ≠ 0) : (g / fz) / (p / fz) = g / p := by
  rcases eq_or_ne p 0 with hp | hp
  · simp [hp]
  · field_simp

/-- Feenstra, p. 266: the bracket in (8.7) with a markup `μ = p/g` is the Lerner index,
`(μ − 1)/μ = (p − g)/p`. -/
theorem quality_lerner {p g : ℝ} (hg : g ≠ 0) (hp : p ≠ 0) :
    (p / g - 1) / (p / g) = (p - g) / p := by
  field_simp

/-- Feenstra, (8.8), p. 266: if the price–cost ratio is a common `μ` (`κⱼ/qⱼ = 1/μ` for all
`j`), then (8.7) gives `(μ − 1)/μ = 1/(−∑ⱼ ∂ln dᵢ/∂ln qⱼ)`. Here `e j = ∂ln dᵢ/∂ln qⱼ`. -/
theorem equation_8_8 {κ q e : ι → ℝ} {μ : ℝ} (hμ : μ ≠ 0) (hcommon : ∀ j, κ j / q j = 1 / μ)
    (h87 : 1 + ∑ j, (1 - κ j / q j) * e j = 0) :
    (μ - 1) / μ = 1 / (-∑ j, e j) := by
  simp only [hcommon] at h87
  rw [← Finset.mul_sum] at h87
  have hs : ∑ j, e j ≠ 0 := by
    intro h; rw [h] at h87; simp at h87
  rw [eq_div_iff (neg_ne_zero.2 hs)]
  have : (1 - 1 / μ) = (μ - 1) / μ := by field_simp
  rw [this] at h87
  linarith

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# CES demands and multiproduct markups (Feenstra, Ch. 8, pp. 266–267; Problem 8.3)

CES utility `∑ᵢ aᵢcᵢ^θ`, `θ = (σ − 1)/σ` (Problem 8.3), has demands
`cᵢ = (aᵢ/pᵢ)^σ I / ∑ₖ (aₖ/pₖ)^σ pₖ` (`cesDemand`; `cesDemand_eq_book` rewrites it as
`aᵢ^σ pᵢ^(−σ) I / ∑ₖ aₖ^σ pₖ^(1−σ)`). With `aᵢ = 1`, prices `q` and demands `d` this is the
quality-adjusted system of (8.2)–(8.3).

* `cesDemand_budget`; `problem_8_3_a`: the demands exhaust the budget and maximise utility.
* `ces_deriv`: `∂cᵢ/∂pⱼ = −σ·[i = j]·cᵢ/pᵢ − (1 − σ)cᵢcⱼ/I`; `problem_8_3_b`: symmetry
  `∂cᵢ/∂pⱼ = ∂cⱼ/∂pᵢ`.
* `equation_8_9` (= `problem_8_3_c`, corrected): for a firm selling the goods `F ∋ i`,
  `−∑_{j∈F} ∂ln cᵢ/∂ln pⱼ = σ + (1 − σ)∑_{j∈F} pⱼcⱼ/I`;
  `problem_8_3_c_printed_false`: the printed right side `∑ⱼ pⱼcᵢ/I` is wrong.
* `ces_markup_exists`, `ces_markup_mono`: the markup `μ = ε/(ε − 1)` solving (8.8)–(8.9) exists
  when the firm's share is below one, and rises with the share (p. 267).
* `ces_markup_foc`: with `qⱼ = μκⱼ` for all of the firm's goods the derivative of the firm's
  profit `∑_{j∈F} (qⱼ − κⱼ)dⱼ(q)` in each own price is zero; `equation_8_10`: so the prices
  `pᵢ = μgᵢ(zᵢ)` satisfy the first-order conditions (8.6).
-/

namespace Feenstra.QuotasSubsidies

open Finset

variable {ι : Type*} [Fintype ι]

/-- Feenstra, Problem 8.3(a): the CES price aggregate `∑ₖ (aₖ/pₖ)^σ pₖ` (`= ∑ₖ aₖ^σ pₖ^(1−σ)`). -/
noncomputable def cesPriceSum (σ : ℝ) (a p : ι → ℝ) : ℝ := ∑ k, (a k / p k) ^ σ * p k

/-- Feenstra, Problem 8.3(a): CES demands `cᵢ = (aᵢ/pᵢ)^σ I / ∑ₖ (aₖ/pₖ)^σ pₖ`. -/
noncomputable def cesDemand (σ : ℝ) (a : ι → ℝ) (I : ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  (a i / p i) ^ σ * I / cesPriceSum σ a p

theorem cesPriceSum_pos [Nonempty ι] {σ : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) : 0 < cesPriceSum σ a p :=
  Finset.sum_pos (fun k _ => mul_pos (Real.rpow_pos_of_pos (div_pos (ha k) (hp k)) _) (hp k))
    univ_nonempty

/-- Feenstra, Problem 8.3(a): the demands in the book's form `aᵢ^σ pᵢ^(−σ) I/∑ₖ aₖ^σ pₖ^(1−σ)`. -/
theorem cesDemand_eq_book {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i)
    (i : ι) :
    cesDemand σ a I p i = a i ^ σ * p i ^ (-σ) * I / ∑ k, a k ^ σ * p k ^ (1 - σ) := by
  have hw : ∀ k, (a k / p k) ^ σ = a k ^ σ * p k ^ (-σ) := fun k => by
    rw [Real.div_rpow (ha k).le (hp k).le, Real.rpow_neg (hp k).le, div_eq_mul_inv]
  have hs : ∀ k, (a k / p k) ^ σ * p k = a k ^ σ * p k ^ (1 - σ) := fun k => by
    rw [hw, mul_assoc, sub_eq_add_neg, Real.rpow_add (hp k), Real.rpow_one, mul_comm (p k)]
  unfold cesDemand cesPriceSum
  rw [hw i]
  simp only [hs]

/-- Feenstra, Problem 8.3(a): the CES demands exhaust the budget, `∑ pᵢcᵢ = I`. -/
theorem cesDemand_budget [Nonempty ι] {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) : ∑ i, p i * cesDemand σ a I p i = I := by
  have hP := (cesPriceSum_pos (σ := σ) ha hp).ne'
  unfold cesDemand
  have : ∑ i, p i * ((a i / p i) ^ σ * I / cesPriceSum σ a p) =
      (∑ i, (a i / p i) ^ σ * p i) * I / cesPriceSum σ a p := by
    rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  unfold cesPriceSum at hP ⊢
  rw [mul_div_right_comm, div_self hP, one_mul]

/-- The tangent-line bound for `x ↦ x^θ`, `0 < θ < 1`: `c^θ ≤ c₀^θ + θc₀^(θ−1)(c − c₀)`. -/
theorem ces_rpow_tangent {θ c c0 : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 ≤ c) (hc0 : 0 < c0) :
    c ^ θ ≤ c0 ^ θ + θ * c0 ^ (θ - 1) * (c - c0) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hθ0.le (sub_nonneg.2 hθ1.le) hc hc0.le
    (by ring : θ + (1 - θ) = 1)
  have hpos : 0 < c0 ^ (1 - θ) := Real.rpow_pos_of_pos hc0 _
  have hinv : c0 ^ (1 - θ) * c0 ^ (θ - 1) = 1 := by
    rw [← Real.rpow_add hc0]; norm_num
  have hθ : c0 ^ θ = c0 * c0 ^ (θ - 1) := by
    conv_lhs => rw [show θ = 1 + (θ - 1) by ring]
    rw [Real.rpow_add hc0, Real.rpow_one]
  have hm : 0 < c0 ^ (θ - 1) := Real.rpow_pos_of_pos hc0 _
  have h2 := mul_le_mul_of_nonneg_right h hm.le
  rw [mul_assoc, hinv, mul_one] at h2
  rw [hθ]
  nlinarith

/-- Feenstra, Problem 8.3(a): with `σ > 1`, `aᵢ, pᵢ, I > 0`, the CES demands are nonnegative,
exhaust the budget, and maximise `∑ aᵢcᵢ^θ` (`θ = (σ − 1)/σ`) over the budget set. -/
theorem problem_8_3_a [Nonempty ι] {σ I : ℝ} {a p : ι → ℝ} (hσ : 1 < σ) (hI : 0 < I)
    (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) :
    (0 ≤ cesDemand σ a I p ∧ ∑ i, p i * cesDemand σ a I p i = I) ∧
      ∀ c : ι → ℝ, 0 ≤ c → ∑ i, p i * c i ≤ I →
        ∑ i, a i * c i ^ ((σ - 1) / σ) ≤ ∑ i, a i * cesDemand σ a I p i ^ ((σ - 1) / σ) := by
  have hP := cesPriceSum_pos (σ := σ) ha hp
  set J := I / cesPriceSum σ a p with hJ
  have hJpos : 0 < J := div_pos hI hP
  have hc0 : ∀ i, cesDemand σ a I p i = (a i / p i) ^ σ * J := fun i => by
    unfold cesDemand; rw [hJ]; ring
  have hc0pos : ∀ i, 0 < cesDemand σ a I p i := fun i => by
    rw [hc0]; exact mul_pos (Real.rpow_pos_of_pos (div_pos (ha i) (hp i)) _) hJpos
  refine ⟨⟨fun i => (hc0pos i).le, cesDemand_budget ha hp⟩, fun c hc hb => ?_⟩
  have hσ0 : σ ≠ 0 := by linarith
  set θ := (σ - 1) / σ with hθdef
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one (by linarith)]; linarith
  have hθm : θ - 1 = -(1 / σ) := by rw [hθdef]; field_simp; ring
  set K := J ^ (-(1 / σ)) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos hJpos _
  have hmarg : ∀ i, a i * cesDemand σ a I p i ^ (θ - 1) = p i * K := fun i => by
    have hap : 0 < a i / p i := div_pos (ha i) (hp i)
    rw [hc0, hθm, Real.mul_rpow (Real.rpow_pos_of_pos hap _).le hJpos.le, ← Real.rpow_mul hap.le,
      show σ * -(1 / σ) = -1 by field_simp, Real.rpow_neg_one, ← hK, inv_div]
    field_simp [(ha i).ne']
  have hterm : ∀ i, a i * c i ^ θ ≤ a i * cesDemand σ a I p i ^ θ +
      θ * K * (p i * c i - p i * cesDemand σ a I p i) := fun i => by
    have h := ces_rpow_tangent hθ0 hθ1 (hc i) (hc0pos i)
    have h2 := mul_le_mul_of_nonneg_left h (ha i).le
    have e : a i * (cesDemand σ a I p i ^ θ + θ * cesDemand σ a I p i ^ (θ - 1) *
        (c i - cesDemand σ a I p i)) = a i * cesDemand σ a I p i ^ θ +
        θ * (a i * cesDemand σ a I p i ^ (θ - 1)) * (c i - cesDemand σ a I p i) := by ring
    rw [e, hmarg] at h2
    linarith
  calc ∑ i, a i * c i ^ θ
      ≤ ∑ i, (a i * cesDemand σ a I p i ^ θ +
          θ * K * (p i * c i - p i * cesDemand σ a I p i)) := Finset.sum_le_sum fun i _ => hterm i
    _ = ∑ i, a i * cesDemand σ a I p i ^ θ +
          θ * K * (∑ i, p i * c i - ∑ i, p i * cesDemand σ a I p i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ i, a i * cesDemand σ a I p i ^ θ := by
        rw [cesDemand_budget ha hp]
        nlinarith [mul_pos hθ0 hK0]

/-- The derivative of a CES weight: `d/dt (a/t)^σ = −σ(a/t)^σ/t` for `a, t > 0`. -/
theorem ces_weight_hasDerivAt {σ a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun t => (a / t) ^ σ) (-σ * (a / t) ^ σ / t) t := by
  have h1 : HasDerivAt (fun t => a / t) (-(a / t ^ 2)) t := by
    have := (hasDerivAt_inv ht.ne').const_mul a
    convert this using 1
    · funext x; ring
    · ring
  have h2 := h1.rpow_const (p := σ) (Or.inl (div_pos ha ht).ne')
  convert h2 using 1
  rw [Real.rpow_sub_one (div_pos ha ht).ne']
  field_simp

theorem ces_priceSum_hasDerivAt [DecidableEq ι] {σ : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (j : ι) :
    HasDerivAt (fun t => cesPriceSum σ a (Function.update p j t))
      ((1 - σ) * (a j / p j) ^ σ) (p j) := by
  have e : (fun t => cesPriceSum σ a (Function.update p j t)) = fun t =>
      (a j / t) ^ σ * t + ∑ k ∈ univ \ {j}, (a k / p k) ^ σ * p k := by
    funext t
    unfold cesPriceSum
    have : ∀ k, (a k / Function.update p j t k) ^ σ * Function.update p j t k =
        Function.update (fun k => (a k / p k) ^ σ * p k) j ((a j / t) ^ σ * t) k := fun k =>
      Function.apply_update (fun k x => (a k / x) ^ σ * x) p j t k
    simp only [this]
    rw [Finset.sum_update_of_mem (mem_univ j)]
  rw [e]
  have h := ((ces_weight_hasDerivAt (σ := σ) (ha j) (hp j)).mul (hasDerivAt_id' (p j))).add_const
    (∑ k ∈ univ \ {j}, (a k / p k) ^ σ * p k)
  refine h.congr_deriv ?_
  field_simp [(hp j).ne']
  ring

/-- Feenstra, Problem 8.3(b)–(c): the CES demand derivatives
`∂cᵢ/∂pⱼ = −σ·[i = j]·cᵢ/pᵢ − (1 − σ)cᵢcⱼ/I` (for `aₖ, pₖ > 0`, `I ≠ 0`). -/
theorem ces_deriv [DecidableEq ι] {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hI : I ≠ 0) (i j : ι) :
    HasDerivAt (fun t => cesDemand σ a I (Function.update p j t) i)
      ((if i = j then -σ * cesDemand σ a I p i / p i else 0) -
        (1 - σ) * cesDemand σ a I p i * cesDemand σ a I p j / I) (p j) := by
  have : Nonempty ι := ⟨i⟩
  have hP := (cesPriceSum_pos (σ := σ) ha hp).ne'
  have hPd := ces_priceSum_hasDerivAt (σ := σ) ha hp j
  unfold cesDemand
  by_cases hij : i = j
  · subst hij
    have hN : HasDerivAt (fun t => (a i / Function.update p i t i) ^ σ * I)
        (-σ * (a i / p i) ^ σ / p i * I) (p i) := by
      simp only [Function.update_self]
      exact (ces_weight_hasDerivAt (ha i) (hp i)).mul_const I
    have h := hN.div hPd (by simpa using hP)
    simp only [Function.update_eq_self] at h
    convert h using 1
    rw [ite_eq_left rfl]
    field_simp
  · have hN : HasDerivAt (fun t => (a i / Function.update p j t i) ^ σ * I) 0 (p j) := by
      simp only [Function.update_of_ne hij]
      exact hasDerivAt_const _ _
    have h := hN.div hPd (by simpa using hP)
    simp only [Function.update_eq_self] at h
    convert h using 1
    rw [ite_eq_right hij]
    field_simp
    ring

/-- Feenstra, Problem 8.3(b): the CES Marshallian demands have symmetric cross-price derivatives,
`∂cᵢ/∂pⱼ = ∂cⱼ/∂pᵢ` (used for (8.7), p. 266). -/
theorem problem_8_3_b [DecidableEq ι] {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hI : I ≠ 0) {i j : ι} (hij : i ≠ j) {dij dji : ℝ}
    (h1 : HasDerivAt (fun t => cesDemand σ a I (Function.update p j t) i) dij (p j))
    (h2 : HasDerivAt (fun t => cesDemand σ a I (Function.update p i t) j) dji (p i)) :
    dij = dji := by
  rw [h1.unique (ces_deriv ha hp hI i j), h2.unique (ces_deriv ha hp hI j i), ite_eq_right hij,
    ite_eq_right (Ne.symm hij)]
  ring

/-- Feenstra, (8.9), p. 267 (and Problem 8.3(c), corrected): for a firm selling the goods
`F ∋ i`, the sum of own- and cross-price elasticities of `cᵢ` over the firm's goods is
`−∑_{j∈F} ∂ln cᵢ/∂ln pⱼ = σ + (1 − σ)∑_{j∈F} pⱼcⱼ/I`, the same for every `i ∈ F`. -/
theorem equation_8_9 [DecidableEq ι] {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hI : I ≠ 0) {F : Finset ι} {i : ι} (hi : i ∈ F) {dd : ι → ℝ}
    (hdd : ∀ j ∈ F, HasDerivAt (fun t => cesDemand σ a I (Function.update p j t) i) (dd j) (p j)) :
    -∑ j ∈ F, dd j * p j / cesDemand σ a I p i =
      σ + (1 - σ) * ∑ j ∈ F, p j * cesDemand σ a I p j / I := by
  have : Nonempty ι := ⟨i⟩
  have hci : cesDemand σ a I p i ≠ 0 := by
    unfold cesDemand
    exact div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (div_pos (ha i) (hp i)) _).ne' hI)
      (cesPriceSum_pos ha hp).ne'
  have e : ∀ j ∈ F, dd j * p j / cesDemand σ a I p i =
      (if i = j then -σ else 0) - (1 - σ) * (p j * cesDemand σ a I p j / I) := fun j hj => by
    rw [(hdd j hj).unique (ces_deriv ha hp hI i j)]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]; field_simp [(hp i).ne']
    · rw [ite_eq_right hij, ite_eq_right hij]; field_simp; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq F i, ite_eq_left hi,
    ← Finset.mul_sum]
  ring

/-- Feenstra, Problem 8.3(c) as stated in the problem: the same identity, `F` the firm's goods. -/
theorem problem_8_3_c [DecidableEq ι] {σ I : ℝ} {a p : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hp : ∀ i, 0 < p i) (hI : I ≠ 0) {F : Finset ι} {i : ι} (hi : i ∈ F) {dd : ι → ℝ}
    (hdd : ∀ j ∈ F, HasDerivAt (fun t => cesDemand σ a I (Function.update p j t) i) (dd j) (p j)) :
    -∑ j ∈ F, dd j * p j / cesDemand σ a I p i =
      σ + (1 - σ) * ∑ j ∈ F, p j * cesDemand σ a I p j / I :=
  equation_8_9 ha hp hI hi hdd

/-- Feenstra, Problem 8.3(c), p. 298, as printed: the right side `σ + (1 − σ)∑ⱼ pⱼcᵢ/I` is false.
Instance: two goods (both sold by the firm), `σ = 2`, `a = 1`, `p = (1, 2)`, `I = 1`; then
`c₁ = 2/3`, the elasticity sum is `1` and the printed right side is `0`. -/
theorem problem_8_3_c_printed_false :
    ¬ ∀ (σ I : ℝ) (a p dd : Fin 2 → ℝ), 0 < I → (∀ i, 0 < a i) → (∀ i, 0 < p i) →
      (∀ j, HasDerivAt (fun t => cesDemand σ a I (Function.update p j t) 0) (dd j) (p j)) →
        -∑ j, dd j * p j / cesDemand σ a I p 0 =
          σ + (1 - σ) * ∑ j, p j * cesDemand σ a I p 0 / I := by
  intro h
  set p : Fin 2 → ℝ := ![1, 2] with hpdef
  have hp : ∀ i, 0 < p i := fun i => by fin_cases i <;> simp [hpdef]
  have ha : ∀ i : Fin 2, 0 < (fun _ => (1 : ℝ)) i := fun _ => one_pos
  have hdd := fun j => ces_deriv (σ := 2) (I := 1) ha hp one_ne_zero 0 j
  have h1 := h 2 1 (fun _ => 1) p _ one_pos ha hp hdd
  have h2 := equation_8_9 (F := univ) ha hp one_ne_zero (mem_univ 0) (fun j _ => hdd j)
  rw [h2] at h1
  have hc : cesDemand 2 (fun _ => (1 : ℝ)) 1 p 0 = 2 / 3 := by
    unfold cesDemand cesPriceSum
    simp [hpdef, Fin.sum_univ_two]
    norm_num
  have hc1 : cesDemand 2 (fun _ => (1 : ℝ)) 1 p 1 = 1 / 6 := by
    unfold cesDemand cesPriceSum
    simp [hpdef, Fin.sum_univ_two]
    norm_num
  simp only [Fin.sum_univ_two, hc, hc1] at h1
  simp [hpdef] at h1
  norm_num at h1

/-- Feenstra, (8.8)–(8.9), p. 267: with `σ > 1` and firm share `S < 1`, the elasticity sum is
`ε = σ + (1 − σ)S > 1`, and `μ = ε/(ε − 1) > 1` solves `((μ − 1)/μ)·ε = 1`. -/
theorem ces_markup_exists {σ S : ℝ} (hσ : 1 < σ) (hS : S < 1) :
    1 < σ + (1 - σ) * S ∧
      ((σ + (1 - σ) * S) / (σ + (1 - σ) * S - 1) - 1) /
          ((σ + (1 - σ) * S) / (σ + (1 - σ) * S - 1)) * (σ + (1 - σ) * S) = 1 ∧
      1 < (σ + (1 - σ) * S) / (σ + (1 - σ) * S - 1) := by
  have hε : 1 < σ + (1 - σ) * S := by nlinarith
  have h1 : 0 < σ + (1 - σ) * S - 1 := by linarith
  refine ⟨hε, ?_, ?_⟩
  · field_simp; ring
  · rw [lt_div_iff₀ h1]; linarith

/-- Feenstra, p. 267: as the firm's market share `S` grows the elasticity sum falls and the
markup `μ = ε/(ε − 1)` rises. -/
theorem ces_markup_mono {σ S₁ S₂ : ℝ} (hσ : 1 < σ) (h12 : S₁ < S₂) (h2 : S₂ < 1) :
    σ + (1 - σ) * S₂ < σ + (1 - σ) * S₁ ∧
      (σ + (1 - σ) * S₁) / (σ + (1 - σ) * S₁ - 1) <
        (σ + (1 - σ) * S₂) / (σ + (1 - σ) * S₂ - 1) := by
  have hε1 : 0 < σ + (1 - σ) * S₁ - 1 := by nlinarith
  have hε2 : 0 < σ + (1 - σ) * S₂ - 1 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  rw [div_lt_div_iff₀ hε1 hε2]
  nlinarith

/-- Feenstra, (8.6)–(8.10), pp. 266–267 (CES case): if the firm selling the goods `F` sets
`qⱼ = μκⱼ` for all `j ∈ F`, with `μ` solving `((μ − 1)/μ)(σ + (1 − σ)S) = 1`, `S` the firm's
share `∑_{j∈F} qⱼdⱼ/I`, then the derivative of its profit `∑_{j∈F} (qⱼ − κⱼ)dⱼ(q)` in each own
price `qᵢ` is zero: the first-order conditions (8.6) hold. Demands `d` are CES (weights `a`). -/
theorem ces_markup_foc [DecidableEq ι] {σ I μ : ℝ} {a q κ : ι → ℝ} {F : Finset ι} {i : ι}
    (hi : i ∈ F) (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) (hI : I ≠ 0) (hμ0 : μ ≠ 0)
    (hμ : (μ - 1) / μ * (σ + (1 - σ) * ∑ j ∈ F, q j * cesDemand σ a I q j / I) = 1)
    (hprice : ∀ j ∈ F, q j = μ * κ j) :
    HasDerivAt
      (fun t => ∑ j ∈ F,
        (Function.update q i t j - κ j) * cesDemand σ a I (Function.update q i t) j)
      0 (q i) := by
  set d := cesDemand σ a I q with hd
  have hterm : ∀ j ∈ F, HasDerivAt
      (fun t => (Function.update q i t j - κ j) * cesDemand σ a I (Function.update q i t) j)
      ((if j = i then d i + (q i - κ i) * (-σ * d i / q i) else 0) -
        (1 - σ) * d i / I * ((q j - κ j) * d j)) (q i) := fun j _ => by
    have hD := ces_deriv (σ := σ) ha hq hI j i
    by_cases hji : j = i
    · subst hji
      have hu : HasDerivAt (fun t => Function.update q j t j - κ j) 1 (q j) := by
        simp only [Function.update_self]; exact (hasDerivAt_id _).sub_const _
      convert hu.mul hD using 1
      rw [ite_eq_left rfl, ite_eq_left rfl]
      simp only [Function.update_self, Function.update_eq_self, hd]
      ring
    · have hu : HasDerivAt (fun t => Function.update q i t j - κ j) 0 (q i) := by
        simp only [Function.update_of_ne hji]; exact hasDerivAt_const _ _
      convert hu.mul hD using 1
      rw [ite_eq_right hji, ite_eq_right hji]
      simp only [Function.update_of_ne hji, Function.update_eq_self, hd]
      ring
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' F i, ite_eq_left hi, ← Finset.mul_sum]
  have hκ : ∀ j ∈ F, κ j = q j / μ := fun j hj => by rw [hprice j hj]; field_simp
  have hs : ∑ j ∈ F, (q j - κ j) * d j = (μ - 1) / μ * ∑ j ∈ F, q j * d j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [hκ j hj]; field_simp
  have hqi : q i ≠ 0 := (hq i).ne'
  rw [hs, hκ i hi]
  have hμ' : (μ - 1) / μ * (σ + (1 - σ) * ((∑ j ∈ F, q j * d j) / I)) = 1 := by
    rw [Finset.sum_div]; exact hμ
  have e : d i + (q i - q i / μ) * (-σ * d i / q i) -
      (1 - σ) * d i / I * ((μ - 1) / μ * ∑ j ∈ F, q j * d j) =
      d i * (1 - (μ - 1) / μ * (σ + (1 - σ) * ((∑ j ∈ F, q j * d j) / I))) := by
    field_simp
    ring
  rw [e, hμ']
  ring

/-- Feenstra, (8.10), p. 267: in the CES case the prices `pᵢ = μgᵢ(zᵢ)` (common markup `μ` from
(8.8)–(8.9)) satisfy the multiproduct first-order conditions (8.6): with `qⱼ = pⱼ/f(zⱼ)` and
`κⱼ = gⱼ(zⱼ)/f(zⱼ)` the derivative of the firm's profit in each own price is zero. -/
theorem equation_8_10 [DecidableEq ι] {σ I μ : ℝ} {a p g fz : ι → ℝ} {F : Finset ι} {i : ι}
    (hi : i ∈ F) (ha : ∀ i, 0 < a i) (hfz : ∀ i, 0 < fz i) (hp : ∀ i, 0 < p i) (hI : I ≠ 0)
    (hμ0 : μ ≠ 0)
    (hμ : (μ - 1) / μ *
      (σ + (1 - σ) * ∑ j ∈ F, (p j / fz j) * cesDemand σ a I (fun k => p k / fz k) j / I) = 1)
    (hprice : ∀ j ∈ F, p j = μ * g j) :
    HasDerivAt
      (fun t => ∑ j ∈ F, (Function.update (fun k => p k / fz k) i t j - g j / fz j) *
        cesDemand σ a I (Function.update (fun k => p k / fz k) i t) j)
      0 (p i / fz i) :=
  ces_markup_foc (q := fun k => p k / fz k) hi ha (fun k => div_pos (hp k) (hfz k)) hI hμ0 hμ
    fun j hj => by rw [hprice j hj]; ring

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Quality choice under a voluntary export restraint (Feenstra, Ch. 8, pp. 267–271)

The foreign firm's exports are limited, `∑ᵢ cᵢ = ∑ᵢ dᵢ/f(zᵢ) ≤ X̄`, with multiplier `λ`.

* `verExports`, `equation_8_11`: the Lagrangian equals `∑ᵢ (qᵢ − (gᵢ + λ)/f(zᵢ))dᵢ + λX̄`.
* `equation_8_12_min`: optimal characteristics minimise `(gᵢ + λ)/f`; `equation_8_12`: the
  first-order condition `(1/f)∂f/∂z = (1/(gᵢ + λ))∂gᵢ/∂z`.
* `equation_8_13`: the linear system from totally differentiating (8.12),
  `H·dz/dλ = ∇g/(g + λ)²` with positive definite `H`, gives `dz/dλ = H⁻¹∇g/(g + λ)²`.
* `equation_8_14`: with `∇f = κ∇g` (`κ > 0`, from (8.12)) and `∇g ≠ 0`, `df/dλ = ∇f·dz/dλ > 0`;
  `equation_8_14_needs_gradient`: without `∂g/∂z ≠ 0` the inequality can fail (an instance where
  the optimal characteristics, hence quality, do not move with `λ`).
* `equation_8_4_prime`, `equation_8_4_prime_min`: under an ad valorem tariff the profit is
  `∑ (qᵢ/(1 + τ) − gᵢ/f)dᵢ` and optimal characteristics still minimise `gᵢ/f`, as in (8.5).
* `equation_8_15`: in the CES case the prices `pᵢ = μ(gᵢ + λ)` satisfy the first-order
  conditions of (8.11) (this is the content of Problem 8.4).
* `ver_priceRatio_falls`, `ver_washingtonApples`, `ver_adValorem_relative_unchanged`
  (pp. 269–270): the same dollar increase lowers the relative price of the dearer good, and with
  homothetic demand shifts demand towards it; an ad valorem tariff changes neither.
* `ver_envelope`, `equation_8_16`, `equation_8_16_smallest_for_highest`: by the envelope theorem
  `d ln qᵢ/dλ = d ln μ/dλ + μ/pᵢ`, smallest for the highest-priced products.
-/

namespace Feenstra.QuotasSubsidies

open Finset

variable {ι : Type*} [Fintype ι]

/-- Feenstra, p. 267: the firm's exports `∑ᵢ cᵢ = ∑ᵢ dᵢ/f(zᵢ)` (with `fz i = f(zᵢ)`). -/
noncomputable def verExports (dv fz : ι → ℝ) : ℝ := ∑ i, dv i / fz i

/-- Feenstra, (8.11), p. 268: the Lagrangian of the VER problem combines into
`∑ᵢ (qᵢ − (gᵢ + λ)/f(zᵢ))dᵢ + λX̄`. -/
theorem equation_8_11 (q gz fz dv : ι → ℝ) (lam Xbar : ℝ) :
    ∑ i, (q i - gz i / fz i) * dv i + lam * (Xbar - verExports dv fz) =
      ∑ i, (q i - (gz i + lam) / fz i) * dv i + lam * Xbar := by
  unfold verExports
  rw [mul_sub, Finset.mul_sum]
  have : ∑ i, (q i - (gz i + lam) / fz i) * dv i =
      ∑ i, (q i - gz i / fz i) * dv i - ∑ i, lam * (dv i / fz i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

/-- Feenstra, p. 268: maximising (8.11) over characteristics (with `q` chosen at the same time and
positive demands), each `zᵢ` minimises `(gᵢ(z) + λ)/f(z)`. -/
theorem equation_8_12_min {Z : Type*} {d : (ι → ℝ) → ι → ℝ} {f : Z → ℝ} {g : ι → Z → ℝ}
    {lam : ℝ} {q : ι → ℝ} {z : ι → Z}
    (hmax : ∀ z' : ι → Z, ∑ i, (q i - (g i (z' i) + lam) / f (z' i)) * d q i ≤
      ∑ i, (q i - (g i (z i) + lam) / f (z i)) * d q i)
    (hd : ∀ i, 0 < d q i) (i : ι) (w : Z) :
    (g i (z i) + lam) / f (z i) ≤ (g i w + lam) / f w :=
  quality_characteristics_min (r := fun j q => q j) (κ := fun j x => (g j x + lam) / f x)
    hmax hd i w

/-- Feenstra, (8.12), p. 268: at an interior minimum of `(g + λ)/f` (with `f > 0`, `g + λ > 0`),
`(1/f(z))·∂f/∂z = (1/(g(z) + λ))·∂g/∂z`. -/
theorem equation_8_12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {f' g' : StrongDual ℝ E} {z : E} {lam : ℝ}
    (hmin : IsLocalMin (fun x => (g x + lam) / f x) z)
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) (hfz : 0 < f z) (hgz : 0 < g z + lam) :
    (1 / f z) • f' = (1 / (g z + lam)) • g' :=
  equation_8_5 (g := fun x => g x + lam) hmin hf (hg.add_const lam) hfz hgz

/-- Feenstra, (8.13), p. 268: totally differentiating (8.12) gives the linear system
`H·(dz/dλ) = ∇g/(g + λ)²`, `H` the Hessian of `ln(g + λ) − ln f`; when `H` is positive definite
(second-order condition) `dz/dλ = H⁻¹∇g/(g + λ)²`. -/
theorem equation_8_13 {K : Type*} [Fintype K] [DecidableEq K] {H : Matrix K K ℝ}
    (hH : H.PosDef) {v gradg : K → ℝ} {gl : ℝ}
    (hsys : H.mulVec v = (1 / gl ^ 2) • gradg) :
    v = H⁻¹.mulVec ((1 / gl ^ 2) • gradg) := by
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).1 hH.isUnit
  rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hdet, Matrix.one_mulVec]

/-- Feenstra, (8.14), p. 268: if `H` is positive definite, `H·(dz/dλ) = ∇g/(g + λ)²` and, by
(8.12), `∇f = κ∇g` with `κ > 0`, then quality rises with the multiplier,
`df/dλ = ∇f·(dz/dλ) > 0`, provided `∇g ≠ 0`. -/
theorem equation_8_14 {K : Type*} [Fintype K] {H : Matrix K K ℝ} (hH : H.PosDef)
    {v gradf gradg : K → ℝ} {gl κ : ℝ} (hgl : gl ≠ 0) (hκ : 0 < κ)
    (hsys : H.mulVec v = (1 / gl ^ 2) • gradg) (hprop : gradf = κ • gradg) (hg : gradg ≠ 0) :
    0 < gradf ⬝ᵥ v := by
  have hc : 0 < 1 / gl ^ 2 := by positivity
  have hv : v ≠ 0 := by
    rintro rfl
    rw [Matrix.mulVec_zero] at hsys
    exact hg (by
      have := congrArg (fun w => (gl ^ 2) • w) hsys.symm
      simp only [smul_smul, smul_zero] at this
      rwa [show gl ^ 2 * (1 / gl ^ 2) = 1 by field_simp, one_smul] at this)
  have hq := hH.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hq
  have hg' : gradg = gl ^ 2 • H.mulVec v := by
    rw [hsys, smul_smul, show gl ^ 2 * (1 / gl ^ 2) = 1 by field_simp, one_smul]
  rw [hprop, hg', smul_dotProduct, smul_dotProduct, dotProduct_comm, smul_eq_mul, smul_eq_mul]
  positivity

/-- Feenstra, (8.14), p. 268: the strict inequality needs `∂g/∂z ≠ 0`. With `g(z) = 1 + (z − 1)²`
and `f(z) = 2 − (z − 1)²`, `z = 1` minimises `(g + λ)/f` for every `λ ≥ 0` (and the second-order
condition holds strictly), `g'(1) = 0`, so the optimal quality `f(1) = 2` does not change with
`λ`: `df/dλ = 0`. -/
theorem equation_8_14_needs_gradient :
    (∀ lam : ℝ, 0 ≤ lam → ∀ z : ℝ, 0 < 2 - (z - 1) ^ 2 →
      (1 + (1 - 1) ^ 2 + lam) / (2 - (1 - 1) ^ 2) ≤ (1 + (z - 1) ^ 2 + lam) / (2 - (z - 1) ^ 2)) ∧
      HasDerivAt (fun z : ℝ => 1 + (z - 1) ^ 2) 0 1 ∧
      HasDerivAt (fun _ : ℝ => (2 : ℝ) - (1 - 1) ^ 2) 0 0 := by
  refine ⟨fun lam hlam z hz => ?_, ?_, hasDerivAt_const _ _⟩
  · rw [div_le_div_iff₀ (by norm_num) hz]
    nlinarith [sq_nonneg (z - 1), mul_nonneg hlam (sq_nonneg (z - 1))]
  · have := ((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2 |>.const_add 1
    convert this using 1 <;> norm_num

/-- Feenstra, (8.4′), p. 269: with an ad valorem tariff `τ` the profit
`∑ (pᵢ/(1 + τ) − gᵢ)cᵢ` equals `∑ (qᵢ/(1 + τ) − gᵢ/f(zᵢ))dᵢ`. -/
theorem equation_8_4_prime (p gz fz dv : ι → ℝ) (τ : ℝ) (hf : ∀ i, fz i ≠ 0) :
    ∑ i, (p i / (1 + τ) - gz i) * (dv i / fz i) =
      ∑ i, ((p i / fz i) / (1 + τ) - gz i / fz i) * dv i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne (1 + τ) 0 with h | h
  · simp [h]; field_simp [hf i]
  · field_simp [hf i]

/-- Feenstra, p. 269: under an ad valorem tariff the characteristics condition (8.5) is
unchanged: optimal characteristics minimise `gᵢ/f` whatever `τ`. -/
theorem equation_8_4_prime_min {Z : Type*} {d : (ι → ℝ) → ι → ℝ} {f : Z → ℝ}
    {g : ι → Z → ℝ} {τ : ℝ} {q : ι → ℝ} {z : ι → Z}
    (hmax : ∀ z' : ι → Z, ∑ i, (q i / (1 + τ) - g i (z' i) / f (z' i)) * d q i ≤
      ∑ i, (q i / (1 + τ) - g i (z i) / f (z i)) * d q i)
    (hd : ∀ i, 0 < d q i) (i : ι) (w : Z) : g i (z i) / f (z i) ≤ g i w / f w :=
  quality_characteristics_min (r := fun j q => q j / (1 + τ)) (κ := fun j x => g j x / f x)
    hmax hd i w

/-- Feenstra, (8.15), p. 269 (Problem 8.4): with CES demands, the prices `pᵢ = μ(gᵢ(zᵢ) + λ)`,
with `μ` the markup from (8.8)–(8.9), satisfy the first-order conditions of the Lagrangian (8.11):
its derivative in each own quality-adjusted price `qᵢ = pᵢ/f(zᵢ)` is zero. -/
theorem equation_8_15 [DecidableEq ι] {σ I μ lam Xbar : ℝ} {a p gz fz : ι → ℝ} {F : Finset ι}
    {i : ι} (hi : i ∈ F) (ha : ∀ i, 0 < a i) (hfz : ∀ i, 0 < fz i) (hp : ∀ i, 0 < p i)
    (hI : I ≠ 0) (hμ0 : μ ≠ 0)
    (hμ : (μ - 1) / μ *
      (σ + (1 - σ) * ∑ j ∈ F, (p j / fz j) * cesDemand σ a I (fun k => p k / fz k) j / I) = 1)
    (hprice : ∀ j ∈ F, p j = μ * (gz j + lam)) :
    HasDerivAt
      (fun t => ∑ j ∈ F, (Function.update (fun k => p k / fz k) i t j - (gz j + lam) / fz j) *
        cesDemand σ a I (Function.update (fun k => p k / fz k) i t) j + lam * Xbar)
      0 (p i / fz i) := by
  have h := equation_8_10 (g := fun j => gz j + lam) hi ha hfz hp hI hμ0 hμ hprice
  simpa using h.add_const (lam * Xbar)

/-- Feenstra, p. 269: with `g₁ > g₂ > 0` and `λ > 0`, the specific increase lowers the relative
price of the dearer good: `μ'(g₁ + λ)/(μ'(g₂ + λ)) < μg₁/(μg₂)` for any markups `μ, μ' > 0`. -/
theorem ver_priceRatio_falls {g1 g2 lam μ μ' : ℝ} (h2 : 0 < g2) (h12 : g2 < g1) (hlam : 0 < lam)
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    μ' * (g1 + lam) / (μ' * (g2 + lam)) < μ * g1 / (μ * g2) := by
  rw [mul_div_mul_left _ _ hμ'.ne', mul_div_mul_left _ _ hμ.ne',
    div_lt_div_iff₀ (by linarith) h2]
  nlinarith

/-- Feenstra, "Washington apples", p. 270: with two goods and homothetic utility, relative demand
`d₁/d₂ = h(q₁/q₂)` with `h` decreasing. Holding characteristics fixed, the VER prices
`μ'(gᵢ + λ)` lower `q₁/q₂` and so raise `d₁/d₂`: demand shifts to the higher-quality good. -/
theorem ver_washingtonApples {h : ℝ → ℝ} (hh : StrictAnti h) {g1 g2 f1 f2 lam μ μ' : ℝ}
    (h2 : 0 < g2) (h12 : g2 < g1) (hlam : 0 < lam) (hμ : 0 < μ) (hμ' : 0 < μ') (hf1 : 0 < f1)
    (hf2 : 0 < f2) :
    h ((μ * g1 / f1) / (μ * g2 / f2)) < h ((μ' * (g1 + lam) / f1) / (μ' * (g2 + lam) / f2)) := by
  apply hh
  have e : ∀ x y : ℝ, (x / f1) / (y / f2) = (x / y) * (f2 / f1) := fun x y => by
    field_simp
  rw [e, e]
  exact mul_lt_mul_of_pos_right (ver_priceRatio_falls h2 h12 hlam hμ hμ') (div_pos hf2 hf1)

/-- Feenstra, p. 270: an ad valorem tariff scales both prices by `1 + τ`, leaving the relative
price, and so relative demand `h(q₁/q₂)`, unchanged. -/
theorem ver_adValorem_relative_unchanged (h : ℝ → ℝ) {q1 q2 τ : ℝ} (hτ : 1 + τ ≠ 0) :
    h ((1 + τ) * q1 / ((1 + τ) * q2)) = h (q1 / q2) := by
  rw [mul_div_mul_left _ _ hτ]

/-- Feenstra, envelope theorem, p. 270: if `m(λ) = min_z (g(z) + λ)/f(z)` is attained at `z₀` when
`λ = λ₀` (so `m(λ) ≤ (g(z₀) + λ)/f(z₀)` for all `λ`, with equality at `λ₀`) and `m` is
differentiable at `λ₀`, then `m'(λ₀) = 1/f(z₀)`: the characteristics can be held fixed. -/
theorem ver_envelope {m : ℝ → ℝ} {gz fz lam0 m' : ℝ} (hmin : ∀ lam, m lam ≤ (gz + lam) / fz)
    (heq : m lam0 = (gz + lam0) / fz) (hm : HasDerivAt m m' lam0) : m' = 1 / fz := by
  have hloc : IsLocalMin (fun lam => (gz + lam) / fz - m lam) lam0 :=
    Filter.Eventually.of_forall fun lam => by
      simp only [heq, sub_self, sub_nonneg]; exact hmin lam
  have hd : HasDerivAt (fun lam => (gz + lam) / fz - m lam) (1 / fz - m') lam0 := by
    have := ((hasDerivAt_id lam0).const_add gz).div_const fz
    exact this.sub hm
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- Feenstra, (8.16), p. 270: with `qᵢ(λ) = μ(λ)·m(λ)` (from (8.15)), `m` the minimised
`(gᵢ + λ)/f` and `m'(λ₀) = 1/f(zᵢ)` (`ver_envelope`),
`d ln qᵢ/dλ = d ln μ/dλ + 1/(gᵢ + λ) = d ln μ/dλ + μ/pᵢ`, where `pᵢ = μ(gᵢ + λ)`. -/
theorem equation_8_16 {μ m : ℝ → ℝ} {gz fz lam0 μ' : ℝ} (hfz : 0 < fz) (hgl : 0 < gz + lam0)
    (hμpos : 0 < μ lam0) (hμ : HasDerivAt μ μ' lam0) (hmin : ∀ lam, m lam ≤ (gz + lam) / fz)
    (heq : m lam0 = (gz + lam0) / fz) {m' : ℝ} (hm : HasDerivAt m m' lam0) :
    HasDerivAt (fun lam => Real.log (μ lam * m lam))
      (μ' / μ lam0 + μ lam0 / (μ lam0 * (gz + lam0))) lam0 := by
  have hm' := ver_envelope hmin heq hm
  have hmpos : 0 < m lam0 := by rw [heq]; positivity
  have h := (hμ.mul hm).log (mul_pos hμpos hmpos).ne'
  convert h using 1
  rw [Pi.mul_apply, hm', heq]
  field_simp

/-- Feenstra, p. 271: the second term `μ/pᵢ` of (8.16) is smallest for the highest-priced
products. -/
theorem equation_8_16_smallest_for_highest {μ p1 p2 : ℝ} (hμ : 0 < μ) (h2 : 0 < p2)
    (h12 : p2 < p1) : μ / p1 < μ / p2 :=
  div_lt_div_of_pos_left hμ h2 h12

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Measuring quality upgrading: hedonic regressions (Feenstra, Ch. 8, pp. 271–281)

Marginal costs are `ln gᵢ(z) = β·z + ξ` (`hedonicCost`). The hedonic specifications are the
first-order conditions (8.10) and (8.15) in logs and levels.

* `equation_8_17`: `pᵢ = μgᵢ` gives `ln pᵢ = α + β·zᵢ + ξᵢ`, `α = ln μ`.
* `equation_8_18`: `pᵢ = μ(gᵢ + λ)` gives `pᵢ = exp(α + β·zᵢ + ξᵢ) + s`, `s = μλ`.
* `hedonicError`, `equation_8_19`: `ε = exp(α + β·z + ξ) − exp(α + β·z) = (e^ξ − 1)exp(α + β·z)`.
* `equation_8_20`: `pᵢ = exp(α + β·zᵢ) + s + εᵢ`.
* `equation_8_21`: for trucks under an ad valorem tariff, `p* = (1 + τ)μ*g*` is again log-linear,
  with the tariff absorbed into `α* = ln μ* + ln(1 + τ)`.
* `hedonic_fn17_variance`: `Var(ε) = exp(α + β·z)²·Var(e^ξ)` (fn 17; the book writes `ω`).
* `hedonic_width_coefficient`, `hedonic_horsepower_coefficient` (p. 273): `exp(0.36) ≈ 1.43`,
  `exp(0.69) ≈ 2`.
* `hedonic_table_8_3` (p. 278): the cumulative changes `(8153 − 5175)/5175 ≈ 57.5%` and
  `(6130 − 4473)/4473 ≈ 37%`, the 1980–81 unit-value change `≈ 20%`, and the quota rents
  `$1000 × 2.2 million = $2.2 billion` (p. 276).
* `hedonic_table_8_2` (p. 272): the difference column and footnote a of Table 8.2;
  `table_8_2_footnote_b_printed_false`: footnote b's total "2.106 million" is not the limit
  2,016,000 shown in the table (transposed digits).
* `hedonic_fn19_passThrough` (fn 19): `0.16/0.21 ≈ 0.76` (the book rounds to 0.75).
-/

namespace Feenstra.QuotasSubsidies

open ProbabilityTheory MeasureTheory

variable {K : Type*} [Fintype K]

/-- Feenstra, p. 271: marginal costs `gᵢ(z) = exp(β·z + ξ)`, i.e. `ln g = β·z + ξ`. -/
noncomputable def hedonicCost (β z : K → ℝ) (ξ : ℝ) : ℝ := Real.exp (β ⬝ᵥ z + ξ)

/-- Feenstra, (8.17), p. 271: with `pᵢ = μgᵢ` (8.10), `ln pᵢ = α + β·zᵢ + ξᵢ`, `α = ln μ`. -/
theorem equation_8_17 {β z : K → ℝ} {ξ μ p : ℝ} (hμ : 0 < μ) (hp : p = μ * hedonicCost β z ξ) :
    Real.log p = Real.log μ + β ⬝ᵥ z + ξ := by
  rw [hp, hedonicCost, Real.log_mul hμ.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Feenstra, (8.18), p. 272: with `pᵢ = μ(gᵢ + λ)` (8.15),
`pᵢ = exp(α + β·zᵢ + ξᵢ) + s` with `α = ln μ` and `s = μλ`. -/
theorem equation_8_18 {β z : K → ℝ} {ξ μ lam p : ℝ} (hμ : 0 < μ)
    (hp : p = μ * (hedonicCost β z ξ + lam)) :
    p = Real.exp (Real.log μ + β ⬝ᵥ z + ξ) + μ * lam := by
  rw [hp, add_assoc, Real.exp_add, Real.exp_log hμ, hedonicCost]; ring

/-- Feenstra, (8.19), p. 273: the additive error `ε = exp(α + β·z + ξ) − exp(α + β·z)`. -/
noncomputable def hedonicError (α : ℝ) (β z : K → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (α + β ⬝ᵥ z + ξ) - Real.exp (α + β ⬝ᵥ z)

/-- Feenstra, (8.19), p. 273: `ε = (e^ξ − 1)·exp(α + β·z)`. -/
theorem equation_8_19 (α : ℝ) (β z : K → ℝ) (ξ : ℝ) :
    hedonicError α β z ξ = (Real.exp ξ - 1) * Real.exp (α + β ⬝ᵥ z) := by
  unfold hedonicError; rw [Real.exp_add (α + β ⬝ᵥ z)]; ring

/-- Feenstra, (8.20), p. 273: `pᵢ = exp(α + β·zᵢ) + s + εᵢ`. -/
theorem equation_8_20 {β z : K → ℝ} {ξ μ lam p : ℝ} (hμ : 0 < μ)
    (hp : p = μ * (hedonicCost β z ξ + lam)) :
    p = Real.exp (Real.log μ + β ⬝ᵥ z) + μ * lam + hedonicError (Real.log μ) β z ξ := by
  rw [equation_8_18 hμ hp, hedonicError]; ring

/-- Feenstra, (8.21), p. 276: Japanese trucks faced an ad valorem tariff `τ` rather than the
VER; with `p* = (1 + τ)μ*g*` the hedonic equation stays log-linear,
`ln p* = α* + β*·z* + ξ*` with `α* = ln μ* + ln(1 + τ)` and no specific term. -/
theorem equation_8_21 {β z : K → ℝ} {ξ μ τ p : ℝ} (hμ : 0 < μ) (hτ : 0 < 1 + τ)
    (hp : p = (1 + τ) * (μ * hedonicCost β z ξ)) :
    Real.log p = (Real.log μ + Real.log (1 + τ)) + β ⬝ᵥ z + ξ := by
  have hg : 0 < μ * hedonicCost β z ξ := mul_pos hμ (Real.exp_pos _)
  rw [hp, Real.log_mul hτ.ne' hg.ne', equation_8_17 hμ rfl]; ring

/-- Feenstra, fn 17, p. 273: if the errors `ξ` are random, the additive error
`ε = (e^ξ − 1)exp(α + β·z)` of (8.19) has variance `exp(α + β·z)²·Var(e^ξ)`, proportional to
`exp(α + β·z)²` (the book calls it `ω`; it is `ε`). -/
theorem hedonic_fn17_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : AEStronglyMeasurable (fun ω => Real.exp (ξ ω)) P)
    (α : ℝ) (β z : K → ℝ) :
    variance (fun ω => hedonicError α β z (ξ ω)) P =
      Real.exp (α + β ⬝ᵥ z) ^ 2 * variance (fun ω => Real.exp (ξ ω)) P := by
  simp only [equation_8_19]
  rw [variance_mul_const, variance_sub_const hξ]
  ring

/-- Feenstra, p. 273: one more foot of width multiplies the price by `exp(0.36) ≈ 1.43`. -/
theorem hedonic_width_coefficient :
    (1.43 : ℝ) < Real.exp 0.36 ∧ Real.exp 0.36 < (1.44 : ℝ) := by
  have h := Real.exp_bound (x := 0.36) (by norm_num [abs_of_pos]) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial, abs_of_pos] at h
  constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]

/-- Feenstra, p. 273: 100 more horsepower multiplies the price by `exp(0.69) ≈ 2`. -/
theorem hedonic_horsepower_coefficient :
    (1.99 : ℝ) < Real.exp 0.69 ∧ Real.exp 0.69 < (2 : ℝ) := by
  have h := Real.exp_bound (x := 0.69) (by norm_num [abs_of_pos]) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial, abs_of_pos] at h
  constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]

/-- Feenstra, Table 8.3 and pp. 273–278: the cumulative 1980–85 rise of the unit-value
`(8153 − 5175)/5175 ≈ 57.5%` and of the unit-quality `(6130 − 4473)/4473 ≈ 37%`, the
1980–81 unit-value rise `6211/5175 − 1 ≈ 20%`, and (p. 276) quota rents of about
`$1000 × 2.2` million `= $2.2` billion. -/
theorem hedonic_table_8_3 :
    (0.575 : ℝ) < (8153 - 5175) / 5175 ∧ (8153 - 5175) / 5175 < (0.576 : ℝ) ∧
      (0.370 : ℝ) < (6130 - 4473) / 4473 ∧ (6130 - 4473) / 4473 < (0.371 : ℝ) ∧
      (0.200 : ℝ) < 6211 / 5175 - 1 ∧ 6211 / 5175 - 1 < (0.201 : ℝ) ∧
      (1000 : ℝ) * 2.2e6 = 2.2e9 := by
  norm_num

/-- Feenstra, Table 8.2, p. 272: the difference column (imports − VER limit) is the arithmetic
difference in every year with a limit, and footnote a's components sum to the 1981–82 limit
`1.68M + 82,500 + 70,000 = 1,832,500`. -/
theorem hedonic_table_8_2 :
    (1833313 : ℤ) - 1832500 = 813 ∧ (1831198 : ℤ) - 1832500 = -1302 ∧
      (1851694 : ℤ) - 1832500 = 19194 ∧ (2031250 : ℤ) - 2016000 = 15250 ∧
      (2605407 : ℤ) - 2506000 = 99407 ∧ (2518707 : ℤ) - 2506000 = 12707 ∧
      (2377383 : ℤ) - 2506000 = -128617 ∧ (2115304 : ℤ) - 2506000 = -390696 ∧
      (2015920 : ℤ) - 2506000 = -490080 ∧ (1911828 : ℤ) - 2506000 = -594172 ∧
      (1728446 : ℤ) - 2506000 = -777554 ∧ (1637519 : ℤ) - 1650000 = -12481 ∧
      (1549587 : ℤ) - 1650000 = -100413 ∧ (1680000 : ℤ) + 82500 + 70000 = 1832500 := by
  norm_num

/-- Feenstra, Table 8.2, footnote b, p. 272: the printed total "2.106 million" differs from the
limit 2,016,000 in the table (and from "2.02 million" on p. 271); it should read 2.016 million. -/
theorem table_8_2_footnote_b_printed_false : (2106000 : ℤ) ≠ 2016000 := by norm_num

/-- Feenstra, fn 19, p. 276: a 16% retail increase from the 21-point tariff increase is a
pass-through of `0.16/0.21 ≈ 0.76` (printed "0.75"). -/
theorem hedonic_fn19_passThrough : (0.76 : ℝ) < 0.16 / 0.21 ∧ 0.16 / 0.21 < (0.77 : ℝ) := by
  norm_num

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems 8.1 and 8.2: VERs under Cournot and Bertrand duopoly (Feenstra, Ch. 8, pp. 297–298)

Problem 8.1 (Cournot, fn 6, p. 261). Linear instance: inverse demand `P = a − x − y`, zero costs;
the foreign firm (exports `x`) faces the VER `x ≤ x̄`.
* `verCournotIsNash`; `problem_8_1_freeTrade`: without the VER the unique Nash equilibrium is
  `x = y = a/3`.
* `verCournot_nash_iff`: for `0 ≤ x̄ ≤ a/3` the unique equilibrium under the VER is
  `x = x̄`, `y = (a − x̄)/2` (the home firm moves along its reaction curve).
* `problem_8_1_a`: a VER at the free-trade quantity leaves the equilibrium unchanged.
* `problem_8_1_b`: below it, foreign sales fall to `x̄`, and home output, the price and home
  profit all rise.

Problem 8.2 (Bertrand, fn 9, p. 263), in the linear model of `Nonequivalence`:
* `problem_8_2_profit_falls`: with `x̄ = 1/3 < 2/3` the home firm leads along the kinked foreign
  reaction curve to `S = (10/9, 8/9)`; home profit rises (`16/27 > 4/9`) but foreign profit falls
  (`10/27 < 4/9`).
* `problem_8_2_profit_rises`: with `x̄ = 3/5 < 2/3`, `S = (4/5, 4/5)` and both profits rise
  (`12/25 > 4/9`): the effect on foreign profit is ambiguous, as fn 9 says.
-/

namespace Feenstra.QuotasSubsidies

/-- Feenstra, Problem 8.1: foreign profit `x(a − x − y)` (zero costs). -/
def verCournotForeignProfit (a x y : ℝ) : ℝ := x * (a - x - y)

/-- Feenstra, Problem 8.1: home profit `y(a − x − y)` (zero costs). -/
def verCournotHomeProfit (a x y : ℝ) : ℝ := y * (a - x - y)

/-- Feenstra, Problem 8.1: `(x, y)` is a Cournot–Nash equilibrium when the foreign firm is limited
to `0 ≤ x ≤ x̄`. -/
def verCournotIsNash (a xbar x y : ℝ) : Prop :=
  (0 ≤ x ∧ x ≤ xbar) ∧
    (∀ x', 0 ≤ x' → x' ≤ xbar → verCournotForeignProfit a x' y ≤ verCournotForeignProfit a x y) ∧
    ∀ y', verCournotHomeProfit a x y' ≤ verCournotHomeProfit a x y

/-- Feenstra, Problem 8.1 (free trade): the unique Cournot–Nash equilibrium is `x = y = a/3`. -/
theorem problem_8_1_freeTrade (a x y : ℝ) :
    ((∀ x', verCournotForeignProfit a x' y ≤ verCournotForeignProfit a x y) ∧
        ∀ y', verCournotHomeProfit a x y' ≤ verCournotHomeProfit a x y) ↔
      x = a / 3 ∧ y = a / 3 := by
  unfold verCournotForeignProfit verCournotHomeProfit
  constructor
  · rintro ⟨hx, hy⟩
    have h1 := hx ((a - y) / 2)
    have h2 := hy ((a - x) / 2)
    have e1 : x = (a - y) / 2 := by nlinarith [sq_nonneg (x - (a - y) / 2)]
    have e2 : y = (a - x) / 2 := by nlinarith [sq_nonneg (y - (a - x) / 2)]
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun x' => by nlinarith [sq_nonneg (x' - a / 3)],
      fun y' => by nlinarith [sq_nonneg (y' - a / 3)]⟩

/-- Feenstra, Problem 8.1: with the VER `0 ≤ x̄ ≤ a/3` (at or below the free-trade quantity) the
unique equilibrium is `x = x̄`, `y = (a − x̄)/2`, on the home reaction curve `y = (a − x)/2`. -/
theorem verCournot_nash_iff {a xbar x y : ℝ} (h0 : 0 ≤ xbar) (h3 : 3 * xbar ≤ a) :
    verCournotIsNash a xbar x y ↔ x = xbar ∧ y = (a - xbar) / 2 := by
  unfold verCournotIsNash verCournotForeignProfit verCournotHomeProfit
  constructor
  · rintro ⟨⟨hx0, hxb⟩, hx, hy⟩
    have h2 := hy ((a - x) / 2)
    have ey : y = (a - x) / 2 := by nlinarith [sq_nonneg (y - (a - x) / 2)]
    have ex : x = xbar := by
      by_contra hne
      have hlt : x < xbar := lt_of_le_of_ne hxb hne
      have hpos : 0 < a - 3 * x := by linarith
      set ε := min (xbar - x) ((a - 3 * x) / 4) with hε
      have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
      have hε1 : ε ≤ xbar - x := min_le_left _ _
      have hε2 : ε ≤ (a - 3 * x) / 4 := min_le_right _ _
      have h := hx (x + ε) (by linarith) (by linarith)
      rw [ey] at h
      nlinarith
    exact ⟨ex, by rw [ey, ex]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨h0, le_rfl⟩, fun x' hx0 hxb => ?_, fun y' => ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hxb) (show 0 ≤ (a - x) / 2 - x' by linarith)]
    · nlinarith [sq_nonneg (y' - (a - x) / 2)]

/-- Feenstra, Problem 8.1(a): a VER at the free-trade quantity `x̄ = a/3` (`a ≥ 0`) leaves the
equilibrium unchanged, `x = y = a/3`. -/
theorem problem_8_1_a {a x y : ℝ} (ha : 0 ≤ a) :
    verCournotIsNash a (a / 3) x y ↔ x = a / 3 ∧ y = a / 3 := by
  rw [verCournot_nash_iff (by positivity) (by linarith)]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> linarith

/-- Feenstra, Problem 8.1(b): a VER below the free-trade quantity (`0 ≤ x̄ < a/3`) gives the
equilibrium `x = x̄`, `y = (a − x̄)/2`: foreign sales fall, home output and the price
`a − x − y = (a − x̄)/2` rise above `a/3`, and home profit rises above `(a/3)²`. -/
theorem problem_8_1_b {a xbar : ℝ} (h0 : 0 ≤ xbar) (h3 : 3 * xbar < a) :
    verCournotIsNash a xbar xbar ((a - xbar) / 2) ∧ xbar < a / 3 ∧ a / 3 < (a - xbar) / 2 ∧
      a / 3 < a - xbar - (a - xbar) / 2 ∧
      verCournotHomeProfit a (a / 3) (a / 3) < verCournotHomeProfit a xbar ((a - xbar) / 2) := by
  refine ⟨(verCournot_nash_iff h0 h3.le).2 ⟨rfl, rfl⟩, by linarith, by linarith, by linarith, ?_⟩
  unfold verCournotHomeProfit
  nlinarith

/-- Feenstra, Problem 8.2: with the VER `x̄ = 1/3`, below the free-trade exports `2/3`, the home
firm's optimum along the foreign constrained reaction curve is `S = (p, q) = (10/9, 8/9)`; home
profit rises to `16/27 > 4/9` while foreign profit falls to `10/27 < 4/9`. -/
theorem problem_8_2_profit_falls :
    verForeignReaction (1 / 3) (8 / 9) = 10 / 9 ∧
      (∀ q, verHomeProfit (verForeignReaction (1 / 3) q) q ≤
        verHomeProfit (verForeignReaction (1 / 3) (8 / 9)) (8 / 9)) ∧
      verForeignDemand (10 / 9) (8 / 9) = 1 / 3 ∧
      verHomeProfit (10 / 9) (8 / 9) = 16 / 27 ∧ verForeignProfit (10 / 9) (8 / 9) = 10 / 27 ∧
      (4 / 9 : ℝ) < 16 / 27 ∧ (10 / 27 : ℝ) < 4 / 9 := by
  have hS : verForeignReaction (1 / 3) (8 / 9) = 10 / 9 := by
    unfold verForeignReaction; rw [max_eq_right (by norm_num)]; norm_num
  refine ⟨hS, fun q => ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [hS]
    unfold verHomeProfit verHomeDemand verForeignReaction
    rcases max_choice ((1 + q / 2) / 2) (1 - 1 / 3 + q / 2) with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (q - 8 / 9), sq_nonneg (q - 5 / 7)]
  all_goals simp only [verForeignDemand, verHomeProfit, verHomeDemand, verForeignProfit]
  all_goals norm_num

/-- Feenstra, Problem 8.2: with the VER `x̄ = 3/5`, also below `2/3`, the optimum is
`S = (4/5, 4/5)` and both profits rise: `π_S = π*_S = 12/25 > 4/9`. With
`problem_8_2_profit_falls`, the effect of a tighter VER on foreign profit is ambiguous. -/
theorem problem_8_2_profit_rises :
    verForeignReaction (3 / 5) (4 / 5) = 4 / 5 ∧
      (∀ q, verHomeProfit (verForeignReaction (3 / 5) q) q ≤
        verHomeProfit (verForeignReaction (3 / 5) (4 / 5)) (4 / 5)) ∧
      verForeignDemand (4 / 5) (4 / 5) = 3 / 5 ∧
      verHomeProfit (4 / 5) (4 / 5) = 12 / 25 ∧ verForeignProfit (4 / 5) (4 / 5) = 12 / 25 ∧
      (4 / 9 : ℝ) < 12 / 25 := by
  have hS : verForeignReaction (3 / 5) (4 / 5) = 4 / 5 := by
    unfold verForeignReaction; rw [max_eq_right (by norm_num)]; norm_num
  refine ⟨hS, fun q => ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [hS]
    unfold verHomeProfit verHomeDemand verForeignReaction
    rcases max_choice ((1 + q / 2) / 2) (1 - 3 / 5 + q / 2) with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (q - 4 / 5), sq_nonneg (q - 5 / 7)]
  all_goals simp only [verForeignDemand, verHomeProfit, verHomeDemand, verForeignProfit]
  all_goals norm_num

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-! # Export subsidies under perfect competition

Feenstra, Chapter 8, "Export Subsidies: Perfect Competition" and "Many Goods", pp. 281–284,
Figures 8.6–8.7.

Home has demand `D` and supply `S` for the export good; exports are `X = S - D`. A specific
export subsidy `s` raises the domestic price from the world price `p*` to `p₁` (`= p* + s` for a
small country, `= p' + s` for a large country whose world price falls to `p'`). The areas of
Figure 8.6 are written as integrals of `D` and `S` over the price band `[p*, p₁]`:
`a = (p₁ - p*) c₁`, `b = ∫ D - (p₁ - p*) c₁`, `c = ∫ (S - D)`, `d = (p₁ - p*) y₁ - ∫ S`,
and the terms-of-trade rectangle of Figure 8.7 is `e = (p* - p') x₁`.

* `exportSubsidy_areas`: consumer-surplus loss `= a + b`, producer-surplus gain `= a + b + c`,
  cost of a subsidy `p₁ - p*` per unit `= b + c + d`.
* `exportSubsidy_small_welfare`: small country, `-(a + b) + (a + b + c) - (b + c + d) = -(b + d)`;
  `exportSubsidy_small_loss`: with `D` decreasing and `S` increasing, `b, d ≥ 0`, so welfare falls;
  `exportSubsidy_deadweight_triangle`: `b + d` is the area between the line `x₁` and the export
  supply curve `X` (panel (b)).
* `exportSubsidy_large_price`: with `X` strictly increasing and foreign demand `D*` strictly
  decreasing, the world price falls, `p' < p* < p' + s`.
* `exportSubsidy_large_welfare`, `exportSubsidy_large_loss`: large country,
  welfare change `= -(b + d) - e ≤ 0`.
* `exportSubsidy_linear_areas`: linear demand and supply, `b = βσ²/2`, `d = δσ²/2`.
* `exportSubsidy_feenstra1986`: the many-goods terms-of-trade accounting behind Feenstra (1986):
  the first-order terms-of-trade effect `Σ xᵢ Δpᵢ` is positive when the price rise of a
  complementary export outweighs the fall in the subsidised good's price, with an instance
  `exportSubsidy_feenstra1986_instance`. The three-good general-equilibrium model itself is
  asserted, not derived, in the book and is not formalised.
-/

namespace Feenstra.QuotasSubsidies

open MeasureTheory intervalIntegral Set

/-- Area `a` of Figure 8.6, p. 282: the rectangle `(p₁ - p*) c₁` with `c₁ = D(p₁)`. -/
noncomputable def exportSubsidyAreaA (D : ℝ → ℝ) (p0 p1 : ℝ) : ℝ := (p1 - p0) * D p1

/-- Area `b` of Figure 8.6: the triangle between `c₁` and the demand curve,
`∫_{p*}^{p₁} D - (p₁ - p*) c₁`. -/
noncomputable def exportSubsidyAreaB (D : ℝ → ℝ) (p0 p1 : ℝ) : ℝ :=
  (∫ p in p0..p1, D p) - (p1 - p0) * D p1

/-- Area `c` of Figure 8.6: the region between the demand and supply curves in the price band,
`∫_{p*}^{p₁} (S - D)`. -/
noncomputable def exportSubsidyAreaC (D S : ℝ → ℝ) (p0 p1 : ℝ) : ℝ :=
  ∫ p in p0..p1, (S p - D p)

/-- Area `d` of Figure 8.6: the triangle between the supply curve and `y₁ = S(p₁)`,
`(p₁ - p*) y₁ - ∫_{p*}^{p₁} S`. -/
noncomputable def exportSubsidyAreaD (S : ℝ → ℝ) (p0 p1 : ℝ) : ℝ :=
  (p1 - p0) * S p1 - ∫ p in p0..p1, S p

/-- The terms-of-trade rectangle `e` of Figure 8.7, p. 283: `(p* - p') x₁`. -/
def exportSubsidyAreaE (pstar pprime x1 : ℝ) : ℝ := (pstar - pprime) * x1

/-- The welfare change from an export subsidy (Feenstra pp. 282–283): consumer-surplus change
`-∫_{p*}^{p₁} D`, producer-surplus change `∫_{p*}^{p₁} S`, minus the subsidy `s` on exports
`x₁ = S(p₁) - D(p₁)`. -/
noncomputable def exportSubsidyWelfareChange (D S : ℝ → ℝ) (pstar p1 s : ℝ) : ℝ :=
  -(∫ p in pstar..p1, D p) + (∫ p in pstar..p1, S p) - s * (S p1 - D p1)

/-- Feenstra p. 283, the three surplus areas: the consumer-surplus loss is `a + b`, the
producer-surplus gain is `a + b + c`, and a subsidy of `p₁ - p*` per unit exported costs
`b + c + d`. -/
theorem exportSubsidy_areas {D S : ℝ → ℝ} {p0 p1 : ℝ} (hD : IntervalIntegrable D volume p0 p1)
    (hS : IntervalIntegrable S volume p0 p1) :
    (∫ p in p0..p1, D p) = exportSubsidyAreaA D p0 p1 + exportSubsidyAreaB D p0 p1 ∧
      (∫ p in p0..p1, S p) = exportSubsidyAreaA D p0 p1 + exportSubsidyAreaB D p0 p1 +
        exportSubsidyAreaC D S p0 p1 ∧
      (p1 - p0) * (S p1 - D p1) = exportSubsidyAreaB D p0 p1 + exportSubsidyAreaC D S p0 p1 +
        exportSubsidyAreaD S p0 p1 := by
  have hc : exportSubsidyAreaC D S p0 p1 = (∫ p in p0..p1, S p) - ∫ p in p0..p1, D p :=
    integral_sub hS hD
  unfold exportSubsidyAreaA exportSubsidyAreaB exportSubsidyAreaD
  rw [hc]
  refine ⟨by ring, by ring, by ring⟩

/-- Feenstra p. 283, small country (Figure 8.6): with the domestic price `p* + s`, the welfare
change is `-(a + b) + (a + b + c) - (b + c + d) = -(b + d)`. -/
theorem exportSubsidy_small_welfare {D S : ℝ → ℝ} {pstar s : ℝ}
    (hD : IntervalIntegrable D volume pstar (pstar + s))
    (hS : IntervalIntegrable S volume pstar (pstar + s)) :
    exportSubsidyWelfareChange D S pstar (pstar + s) s =
        -(exportSubsidyAreaA D pstar (pstar + s) + exportSubsidyAreaB D pstar (pstar + s)) +
          (exportSubsidyAreaA D pstar (pstar + s) + exportSubsidyAreaB D pstar (pstar + s) +
            exportSubsidyAreaC D S pstar (pstar + s)) -
          (exportSubsidyAreaB D pstar (pstar + s) + exportSubsidyAreaC D S pstar (pstar + s) +
            exportSubsidyAreaD S pstar (pstar + s)) ∧
      exportSubsidyWelfareChange D S pstar (pstar + s) s =
        -(exportSubsidyAreaB D pstar (pstar + s) + exportSubsidyAreaD S pstar (pstar + s)) := by
  obtain ⟨h1, h2, h3⟩ := exportSubsidy_areas hD hS
  have hs : pstar + s - pstar = s := by ring
  rw [hs] at h3
  unfold exportSubsidyWelfareChange
  rw [h1, h2, h3]
  exact ⟨by ring, by ring⟩

/-- The triangle `b` is nonnegative when demand is decreasing on the price band. -/
theorem exportSubsidy_areaB_nonneg {D : ℝ → ℝ} {p0 p1 : ℝ} (h01 : p0 ≤ p1)
    (hD : AntitoneOn D (Icc p0 p1)) : 0 ≤ exportSubsidyAreaB D p0 p1 := by
  have hint : IntervalIntegrable D volume p0 p1 :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le h01])
  have hmono : (∫ _ in p0..p1, D p1) ≤ ∫ p in p0..p1, D p :=
    integral_mono_on h01 intervalIntegrable_const hint
      (fun x hx => hD hx (right_mem_Icc.2 h01) hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  unfold exportSubsidyAreaB
  linarith

/-- The triangle `d` is nonnegative when supply is increasing on the price band. -/
theorem exportSubsidy_areaD_nonneg {S : ℝ → ℝ} {p0 p1 : ℝ} (h01 : p0 ≤ p1)
    (hS : MonotoneOn S (Icc p0 p1)) : 0 ≤ exportSubsidyAreaD S p0 p1 := by
  have hint : IntervalIntegrable S volume p0 p1 :=
    MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le h01])
  have hmono : (∫ p in p0..p1, S p) ≤ ∫ _ in p0..p1, S p1 :=
    integral_mono_on h01 hint intervalIntegrable_const
      (fun x hx => hS hx (right_mem_Icc.2 h01) hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  unfold exportSubsidyAreaD
  linarith

/-- Feenstra p. 283: "the small country also loses due to an export subsidy". With demand
decreasing and supply increasing and `s ≥ 0`, the deadweight loss `b + d` is nonnegative and the
welfare change `-(b + d)` is nonpositive. -/
theorem exportSubsidy_small_loss {D S : ℝ → ℝ} {pstar s : ℝ} (hs : 0 ≤ s)
    (hD : AntitoneOn D (Icc pstar (pstar + s))) (hS : MonotoneOn S (Icc pstar (pstar + s))) :
    0 ≤ exportSubsidyAreaB D pstar (pstar + s) + exportSubsidyAreaD S pstar (pstar + s) ∧
      exportSubsidyWelfareChange D S pstar (pstar + s) s ≤ 0 := by
  have h01 : pstar ≤ pstar + s := by linarith
  have hb := exportSubsidy_areaB_nonneg h01 hD
  have hd := exportSubsidy_areaD_nonneg h01 hS
  have hDi : IntervalIntegrable D volume pstar (pstar + s) :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le h01])
  have hSi : IntervalIntegrable S volume pstar (pstar + s) :=
    MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le h01])
  rw [(exportSubsidy_small_welfare hDi hSi).2]
  exact ⟨by linarith, by linarith⟩

/-- Feenstra p. 283, panel (b) of Figure 8.6: the deadweight loss `b + d` is the area between
the line at exports `x₁ = X(p₁)` and the export supply curve `X = S - D`:
`b + d = (p₁ - p*) X(p₁) - ∫_{p*}^{p₁} X`. -/
theorem exportSubsidy_deadweight_triangle {D S : ℝ → ℝ} {p0 p1 : ℝ}
    (hD : IntervalIntegrable D volume p0 p1) (hS : IntervalIntegrable S volume p0 p1) :
    exportSubsidyAreaB D p0 p1 + exportSubsidyAreaD S p0 p1 =
      (p1 - p0) * (S p1 - D p1) - ∫ p in p0..p1, (S p - D p) := by
  rw [integral_sub hS hD]
  unfold exportSubsidyAreaB exportSubsidyAreaD
  ring

/-- Feenstra p. 283, large country: if the export supply `X` is strictly increasing, foreign
import demand `D*` strictly decreasing, `X(p*) = D*(p*)` in free trade and `X(p' + s) = D*(p')`
with the subsidy `s > 0`, then the world price falls and the domestic price rises:
`p' < p* < p' + s`. -/
theorem exportSubsidy_large_price {X Dstar : ℝ → ℝ} {pstar pprime s : ℝ} (hs : 0 < s)
    (hX : StrictMono X) (hDs : StrictAnti Dstar) (h0 : X pstar = Dstar pstar)
    (h1 : X (pprime + s) = Dstar pprime) : pprime < pstar ∧ pstar < pprime + s := by
  constructor
  · by_contra h
    push Not at h
    have h2 : Dstar pprime ≤ Dstar pstar := hDs.antitone h
    have h3 : X pstar < X (pprime + s) := hX (by linarith)
    linarith
  · by_contra h
    push Not at h
    have h4 : pprime < pstar := by linarith
    have h2 : Dstar pstar < Dstar pprime := hDs h4
    have h3 : X (pprime + s) ≤ X pstar := hX.monotone h
    linarith

/-- Feenstra p. 283, large country (Figure 8.7): with the world price falling to `p'` and the
domestic price `p₁ = p' + s`, the welfare change is the deadweight loss plus the terms-of-trade
loss, `-(b + d) - e`, where `a, b, c, d` are measured over the band `[p*, p₁]` and
`e = (p* - p') x₁`. -/
theorem exportSubsidy_large_welfare {D S : ℝ → ℝ} {pstar pprime s : ℝ}
    (hD : IntervalIntegrable D volume pstar (pprime + s))
    (hS : IntervalIntegrable S volume pstar (pprime + s)) :
    exportSubsidyWelfareChange D S pstar (pprime + s) s =
      -(exportSubsidyAreaB D pstar (pprime + s) + exportSubsidyAreaD S pstar (pprime + s)) -
        exportSubsidyAreaE pstar pprime (S (pprime + s) - D (pprime + s)) := by
  obtain ⟨h1, h2, h3⟩ := exportSubsidy_areas hD hS
  unfold exportSubsidyWelfareChange exportSubsidyAreaE
  have hsplit : s * (S (pprime + s) - D (pprime + s)) =
      (pprime + s - pstar) * (S (pprime + s) - D (pprime + s)) +
        (pstar - pprime) * (S (pprime + s) - D (pprime + s)) := by ring
  rw [hsplit, h1, h2, h3]
  ring

/-- Feenstra p. 283: "the export subsidy leads to an unambiguous welfare loss" for a large
country. With `D` decreasing, `S` increasing, `p' ≤ p* ≤ p' + s` and nonnegative exports `x₁`,
the welfare change `-(b + d) - e` is nonpositive. -/
theorem exportSubsidy_large_loss {D S : ℝ → ℝ} {pstar pprime s : ℝ} (hp : pprime ≤ pstar)
    (hp1 : pstar ≤ pprime + s) (hD : AntitoneOn D (Icc pstar (pprime + s)))
    (hS : MonotoneOn S (Icc pstar (pprime + s))) (hx : 0 ≤ S (pprime + s) - D (pprime + s)) :
    0 ≤ exportSubsidyAreaE pstar pprime (S (pprime + s) - D (pprime + s)) ∧
      exportSubsidyWelfareChange D S pstar (pprime + s) s ≤ 0 := by
  have hb := exportSubsidy_areaB_nonneg hp1 hD
  have hd := exportSubsidy_areaD_nonneg hp1 hS
  have hDi : IntervalIntegrable D volume pstar (pprime + s) :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le hp1])
  have hSi : IntervalIntegrable S volume pstar (pprime + s) :=
    MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le hp1])
  have he : 0 ≤ exportSubsidyAreaE pstar pprime (S (pprime + s) - D (pprime + s)) :=
    mul_nonneg (by linarith) hx
  rw [exportSubsidy_large_welfare hDi hSi]
  exact ⟨he, by linarith⟩

/-- Linear demand `D(p) = α - βp` and supply `S(p) = γ + δp`: over a price band of width
`σ = p₁ - p₀` the deadweight triangles of Figure 8.6 are `b = βσ²/2` and `d = δσ²/2`. -/
theorem exportSubsidy_linear_areas (α β γ δ p0 p1 : ℝ) :
    exportSubsidyAreaB (fun p => α - β * p) p0 p1 = β * (p1 - p0) ^ 2 / 2 ∧
      exportSubsidyAreaD (fun p => γ + δ * p) p0 p1 = δ * (p1 - p0) ^ 2 / 2 := by
  unfold exportSubsidyAreaB exportSubsidyAreaD
  have hD : (∫ p in p0..p1, (α - β * p)) = (p1 - p0) * α - β * ((p1 ^ 2 - p0 ^ 2) / 2) := by
    rw [integral_sub intervalIntegrable_const (intervalIntegrable_id.const_mul β),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id,
      smul_eq_mul]
  have hS : (∫ p in p0..p1, (γ + δ * p)) = (p1 - p0) * γ + δ * ((p1 ^ 2 - p0 ^ 2) / 2) := by
    rw [integral_add intervalIntegrable_const (intervalIntegrable_id.const_mul δ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id,
      smul_eq_mul]
  rw [hD, hS]
  exact ⟨by ring, by ring⟩

/-- Feenstra p. 284, many goods (Feenstra 1986): to first order the terms-of-trade effect of a
policy on a country exporting `xᵢ` of goods `i` is `Σᵢ xᵢ Δpᵢ`. Even though the subsidised good's
price falls (`Δp₀ < 0`), this effect is positive when the other exports' price gains outweigh it,
`x₀(-Δp₀) < Σ_{i ≠ 0} xᵢ Δpᵢ` (the "sufficiently strong complements" case). -/
theorem exportSubsidy_feenstra1986 {n : ℕ} (x dp : Fin (n + 1) → ℝ)
    (h : x 0 * (-dp 0) < ∑ i : Fin n, x i.succ * dp i.succ) :
    0 < ∑ i, x i * dp i := by
  rw [Fin.sum_univ_succ]
  linarith

/-- An instance of the Feenstra (1986) case: a subsidised good whose price falls by 1 on exports
of 1, and a complementary export of 2 whose price rises by 1, give a positive terms-of-trade
effect `1·(-1) + 2·1 = 1`. -/
theorem exportSubsidy_feenstra1986_instance :
    ∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * (![-1, 1] : Fin 2 → ℝ) i = 1 ∧
      (![-1, 1] : Fin 2 → ℝ) 0 < 0 := by
  simp [Fin.sum_univ_two]
  norm_num

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-! # Itoh–Kiyono: export subsidies in the Ricardian continuum

Feenstra, Chapter 8, "Many Goods", pp. 284–285, (8.23) and footnote 25, in the
Dornbusch–Fischer–Samuelson continuum (reused from Obstfeld–Rogoff `DFSStatic`: the schedule
`A(z) = a*(z)/a(z)` is `relProductivity a aS`, decreasing in `z`, Home exporting `[0, z̄)`).

* `equation_8_23`: the subsidised border condition `w a(z₁) - s = w* a*(z₁)` is equivalent to
  `w/w* - s/(w* a(z₁)) = a*(z₁)/a(z₁)`; `itohKiyono_direct_effect`: with `s > 0` the relative wage
  exceeds `A(z₁)`.
* `itohKiyono_afterTax_relWage`: the left side of (8.23) is the after-tax relative wage
  `(w - s/a(z₁))/w*`; `itohKiyono_afterTax_strictAnti`: it is strictly decreasing in `z₁`;
  `itohKiyono_uniform_lowers_afterTax`: a uniform subsidy that extends exports from `[0, z̄)` to
  `[0, z₁)`, `z₁ > z̄`, lowers the after-tax relative wage below its free-trade value `A(z̄)`.
* Targeted subsidy, with the minimal per-unit subsidy `itohKiyonoMinSubsidy` that keeps good `z`
  exported at Home's (raised) wage: `itohKiyono_noSubsidy_below` (no subsidy is needed on
  `[0, z₀]`, where `A(z₀) = w/w*`); `itohKiyono_gap` (footnote 25: goods with `A(z) < w/w*`,
  including those just below `z̄`, need a subsidy); `itohKiyono_targeted_price_gain` (unsubsidised
  exports gain `(w - w₀) a(z)` per unit, first order in the wage rise); and
  `itohKiyono_targeted_cost_secondOrder`: if `A` has slopes in `[-M, -m]`, `m > 0`, and the
  band `[z₀, z₁]` is chosen with `z₁ - z̄ ≤ (w - w₀)/w*`, the revenue cost
  `∫_{z₀}^{z₁} s(z) q(z) dz` is at most a constant times `(w - w₀)²`;
  `itohKiyono_linear_instance`: the slope hypotheses hold for `a = 1`, `a* = 2 - z`.

What is derived is the cost/benefit order of the targeted policy for a given rise in Home's
wage. That the general equilibrium wage indeed rises, and the welfare comparison itself (Itoh and
Kiyono 1987), are not derived in the book and are not formalised.
-/

namespace Feenstra.QuotasSubsidies

open Set MeasureTheory intervalIntegral ObstfeldRogoff.RealExchangeRate.DFSStatic

/-- Feenstra (8.23), p. 285: with `a(z₁) > 0` and `w* > 0`, the subsidised border condition
`[w a(z₁) - s] = w* a*(z₁)` is equivalent to `w/w* - s/(w* a(z₁)) = a*(z₁)/a(z₁)`. -/
theorem equation_8_23 {a1 aS1 w wS s : ℝ} (ha : 0 < a1) (hwS : 0 < wS) :
    w * a1 - s = wS * aS1 ↔ w / wS - s / (wS * a1) = aS1 / a1 := by
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- Feenstra p. 285: "the direct effect of an export subsidy is to raise the relative home
wage": under (8.23) with `s > 0`, `w/w* > a*(z₁)/a(z₁)`. -/
theorem itohKiyono_direct_effect {a1 aS1 w wS s : ℝ} (ha : 0 < a1) (hwS : 0 < wS) (hs : 0 < s)
    (h : w * a1 - s = wS * aS1) : aS1 / a1 < w / wS := by
  rw [(equation_8_23 ha hwS).1 h |>.symm]
  have : 0 < s / (wS * a1) := by positivity
  linarith

/-- Feenstra p. 285: the left side of (8.23) is the after-tax relative wage: with the subsidy
financed by a tax on labour, Home labour earns `w - s/a(z₁)`, and
`(w - s/a(z₁))/w* = a*(z₁)/a(z₁)`. -/
theorem itohKiyono_afterTax_relWage {a1 aS1 w wS s : ℝ} (ha : 0 < a1) (hwS : 0 < wS)
    (h : w * a1 - s = wS * aS1) : (w - s / a1) / wS = aS1 / a1 := by
  rw [← (equation_8_23 ha hwS).1 h]
  field_simp

/-- Feenstra p. 285: since the right side of (8.23) is decreasing in `z₁`, so is the after-tax
relative wage: as a function of the new border good, it is the schedule `A(z₁)`. -/
theorem itohKiyono_afterTax_strictAnti {a aS : ℝ → ℝ} (ha : StrictMonoOn a (Icc 0 1))
    (haS : StrictAntiOn aS (Icc 0 1)) (hapos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < a z)
    (haSpos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < aS z) :
    StrictAntiOn (relProductivity a aS) (Icc 0 1) :=
  relProductivity_strictAntiOn ha haS hapos haSpos

/-- Feenstra p. 285, the uniform subsidy: in free trade the border good `z̄` has
`w₀ a(z̄) = w₀* a*(z̄)`; a uniform subsidy `s` moves the border to `z₁ > z̄` with
`w₁ a(z₁) - s = w₁* a*(z₁)`. If `A = a*/a` is strictly decreasing, the after-tax relative wage
falls: `(w₁ - s/a(z₁))/w₁* < w₀/w₀*`. -/
theorem itohKiyono_uniform_lowers_afterTax {a aS : ℝ → ℝ} {zbar z1 w0 wS0 w1 wS1 s : ℝ}
    (hA : StrictAntiOn (relProductivity a aS) (Icc 0 1)) (hzbar : zbar ∈ Icc (0 : ℝ) 1)
    (hz1 : z1 ∈ Icc (0 : ℝ) 1) (hlt : zbar < z1) (ha0 : 0 < a zbar) (ha1 : 0 < a z1)
    (hwS0 : 0 < wS0) (hwS1 : 0 < wS1) (h0 : w0 * a zbar = wS0 * aS zbar)
    (h1 : w1 * a z1 - s = wS1 * aS z1) : (w1 - s / a z1) / wS1 < w0 / wS0 := by
  rw [itohKiyono_afterTax_relWage ha1 hwS1 h1]
  have h0' : w0 / wS0 = aS zbar / a zbar := by
    rw [div_eq_div_iff hwS0.ne' ha0.ne']
    linarith
  rw [h0']
  exact hA hzbar hz1 hlt

/-- The minimal per-unit export subsidy that lets good `z` be exported at Home wage `w` against
the foreign cost `w* a*(z)`: `max 0 (w a(z) - w* a*(z))`. -/
noncomputable def itohKiyonoMinSubsidy (a aS : ℝ → ℝ) (w wS z : ℝ) : ℝ :=
  max 0 (w * a z - wS * aS z)

/-- Feenstra p. 285, targeted subsidy: after Home's wage rises to `w`, goods with
`A(z) ≥ w/w*` (all of `[0, z₀]` when `A(z₀) = w/w*` and `A` is decreasing) are still exported
without any subsidy. -/
theorem itohKiyono_noSubsidy_below {a aS : ℝ → ℝ} {w wS z z0 : ℝ}
    (hA : AntitoneOn (relProductivity a aS) (Icc 0 1)) (hz : z ∈ Icc (0 : ℝ) 1)
    (hz0 : z0 ∈ Icc (0 : ℝ) 1) (hle : z ≤ z0) (ha : 0 < a z) (hwS : 0 < wS)
    (hA0 : relProductivity a aS z0 = w / wS) : itohKiyonoMinSubsidy a aS w wS z = 0 := by
  have h1 : w / wS ≤ aS z / a z := by
    have := hA hz hz0 hle
    unfold relProductivity at this hA0
    rw [← hA0]
    exact this
  have h2 : w * a z ≤ wS * aS z := by
    rw [div_le_div_iff₀ hwS ha] at h1
    linarith
  unfold itohKiyonoMinSubsidy
  exact max_eq_left (by linarith)

/-- Feenstra footnote 25, p. 285: goods with `A(z) < w/w*` (with the wage rise, the goods just
below the old border `z̄`) would no longer be exported without a subsidy: their minimal subsidy is
positive, so the targeted band must start below `z̄` to avoid "gaps". -/
theorem itohKiyono_gap {a aS : ℝ → ℝ} {w wS z : ℝ} (ha : 0 < a z) (hwS : 0 < wS)
    (hlt : relProductivity a aS z < w / wS) :
    wS * aS z < w * a z ∧ 0 < itohKiyonoMinSubsidy a aS w wS z := by
  unfold relProductivity at hlt
  rw [div_lt_div_iff₀ ha hwS] at hlt
  have h : wS * aS z < w * a z := by linarith
  refine ⟨h, ?_⟩
  unfold itohKiyonoMinSubsidy
  exact lt_max_of_lt_right (by linarith)

/-- Feenstra p. 285: the terms-of-trade gain on an unsubsidised export `z` is first order in the
wage rise: its price rises from `w₀ a(z)` to `w a(z)`, by `(w - w₀) a(z)`, which is at least
`(w - w₀) a_min` if `a(z) ≥ a_min`. -/
theorem itohKiyono_targeted_price_gain {az amin w w0 : ℝ} (hw : w0 ≤ w) (ha : amin ≤ az) :
    w * az - w0 * az = (w - w0) * az ∧ (w - w0) * amin ≤ w * az - w0 * az := by
  refine ⟨by ring, ?_⟩
  have : 0 ≤ w - w0 := by linarith
  nlinarith

/-- Feenstra p. 285, "the revenue cost of the subsidy is of the second order of smalls": suppose
`A = a*/a` has slopes between `-M` and `-m` (`m > 0`, `M ≥ 0`) on `[0,1]`, the free-trade wage is
`w₀ = w* A(z̄)`, Home's wage rises to `w ≥ w₀`, the subsidy band `[z₀, z₁] ∋ z̄` has
`A(z₀) = w/w*` and `z₁ - z̄ ≤ (w - w₀)/w*`, `a ≤ ā` and the quantities exported satisfy
`0 ≤ q ≤ Q` on the band. Then the revenue cost of the minimal subsidies,
`∫_{z₀}^{z₁} s(z) q(z) dz`, is at most `Q ā (1 + M)(1/m + 1)/w* · (w - w₀)²`. -/
theorem itohKiyono_targeted_cost_secondOrder {a aS q : ℝ → ℝ}
    {m M w wS w0 zbar z0 z1 abar Q : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hapos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < a z)
    (hA : ∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1, z ≤ z' →
      m * (z' - z) ≤ relProductivity a aS z - relProductivity a aS z' ∧
        relProductivity a aS z - relProductivity a aS z' ≤ M * (z' - z))
    (hwS : 0 < wS) (hw0 : w0 = wS * relProductivity a aS zbar) (hw : w0 ≤ w)
    (hz0 : z0 ∈ Icc (0 : ℝ) 1) (hz1 : z1 ∈ Icc (0 : ℝ) 1) (h0b : z0 ≤ zbar) (hb1 : zbar ≤ z1)
    (hA0 : relProductivity a aS z0 = w / wS) (hz1w : z1 - zbar ≤ (w - w0) / wS)
    (habar : ∀ z ∈ Icc z0 z1, a z ≤ abar) (hq : ∀ z ∈ Icc z0 z1, 0 ≤ q z ∧ q z ≤ Q)
    (hint : IntervalIntegrable (fun z => itohKiyonoMinSubsidy a aS w wS z * q z) volume z0 z1) :
    (∫ z in z0..z1, itohKiyonoMinSubsidy a aS w wS z * q z) ≤
      Q * abar * (1 + M) * (1 / m + 1) / wS * (w - w0) ^ 2 := by
  set δ := w - w0 with hδ
  have hδ0 : 0 ≤ δ := by linarith
  have hzbar : zbar ∈ Icc (0 : ℝ) 1 := ⟨le_trans hz0.1 h0b, le_trans hb1 hz1.2⟩
  have hsub : ∀ z ∈ Icc z0 z1, z ∈ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨le_trans hz0.1 hz.1, le_trans hz.2 hz1.2⟩
  -- the band is short: `z̄ - z₀ ≤ δ/(m w*)`
  have hlen0 : zbar - z0 ≤ δ / (m * wS) := by
    have h := (hA z0 hz0 zbar hzbar h0b).1
    rw [hA0] at h
    have hwz : w0 / wS = relProductivity a aS zbar := by
      rw [hw0]
      field_simp
    have h' : m * (zbar - z0) ≤ δ / wS := by
      rw [hδ, sub_div, hwz]
      linarith
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hwS] at h'
    linarith
  have hlen : z1 - z0 ≤ (1 / m + 1) / wS * δ := by
    have e1 : δ / (m * wS) = 1 / m / wS * δ := by field_simp
    have e2 : (1 / m + 1) / wS * δ = 1 / m / wS * δ + δ / wS := by field_simp
    rw [e2]
    rw [e1] at hlen0
    linarith
  -- pointwise bound on the minimal subsidy
  have hpt : ∀ z ∈ Icc z0 z1, itohKiyonoMinSubsidy a aS w wS z ≤ abar * (1 + M) * δ := by
    intro z hz
    have hz01 := hsub z hz
    have haz := hapos z hz01
    have hrel : wS * aS z = a z * (wS * relProductivity a aS z) := by
      unfold relProductivity
      field_simp
    have hgap : w - wS * relProductivity a aS z ≤ (1 + M) * δ := by
      rcases le_total z zbar with hzz | hzz
      · have h := (hA z hz01 zbar hzbar hzz).1
        have : 0 ≤ m * (zbar - z) := mul_nonneg hm.le (by linarith)
        have h2 : wS * relProductivity a aS zbar ≤ wS * relProductivity a aS z := by
          nlinarith
        nlinarith
      · have h := (hA zbar hzbar z hz01 hzz).2
        have hzb : z - zbar ≤ δ / wS := le_trans (by linarith [hz.2]) hz1w
        have h3 : M * (z - zbar) ≤ M * (δ / wS) := mul_le_mul_of_nonneg_left hzb hM
        have h4 : wS * (M * (δ / wS)) = M * δ := by field_simp
        have h5 : wS * (relProductivity a aS zbar - relProductivity a aS z) ≤ M * δ := by
          rw [← h4]
          exact mul_le_mul_of_nonneg_left (le_trans h h3) hwS.le
        nlinarith
    have hbound : w * a z - wS * aS z ≤ abar * (1 + M) * δ := by
      rw [hrel]
      have e : w * a z - a z * (wS * relProductivity a aS z) =
          a z * (w - wS * relProductivity a aS z) := by ring
      rw [e]
      have h1 : a z * (w - wS * relProductivity a aS z) ≤ a z * ((1 + M) * δ) :=
        mul_le_mul_of_nonneg_left hgap haz.le
      have h2 : a z * ((1 + M) * δ) ≤ abar * ((1 + M) * δ) :=
        mul_le_mul_of_nonneg_right (habar z hz) (by positivity)
      nlinarith
    have hnn : 0 ≤ abar * (1 + M) * δ := by
      have := habar z hz
      have : 0 ≤ abar := le_trans haz.le this
      positivity
    unfold itohKiyonoMinSubsidy
    exact max_le hnn hbound
  have hpt2 : ∀ z ∈ Icc z0 z1, itohKiyonoMinSubsidy a aS w wS z * q z ≤
      abar * (1 + M) * δ * Q := by
    intro z hz
    have hs0 : 0 ≤ itohKiyonoMinSubsidy a aS w wS z := le_max_left _ _
    obtain ⟨hq0, hqQ⟩ := hq z hz
    have hnn : 0 ≤ abar * (1 + M) * δ := le_trans hs0 (hpt z hz)
    calc itohKiyonoMinSubsidy a aS w wS z * q z ≤ abar * (1 + M) * δ * q z :=
          mul_le_mul_of_nonneg_right (hpt z hz) hq0
      _ ≤ abar * (1 + M) * δ * Q := mul_le_mul_of_nonneg_left hqQ hnn
  have h01 : z0 ≤ z1 := le_trans h0b hb1
  have hI := integral_mono_on h01 hint intervalIntegrable_const hpt2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI
  have hQ : 0 ≤ Q := le_trans (hq z0 ⟨le_rfl, h01⟩).1 (hq z0 ⟨le_rfl, h01⟩).2
  have habar0 : 0 ≤ abar := le_trans (hapos z0 hz0).le (habar z0 ⟨le_rfl, h01⟩)
  have hK : 0 ≤ abar * (1 + M) * δ * Q := by positivity
  have hfin : (z1 - z0) * (abar * (1 + M) * δ * Q) ≤
      (1 / m + 1) / wS * δ * (abar * (1 + M) * δ * Q) :=
    mul_le_mul_of_nonneg_right hlen hK
  calc (∫ z in z0..z1, itohKiyonoMinSubsidy a aS w wS z * q z)
      ≤ (z1 - z0) * (abar * (1 + M) * δ * Q) := hI
    _ ≤ (1 / m + 1) / wS * δ * (abar * (1 + M) * δ * Q) := hfin
    _ = Q * abar * (1 + M) * (1 / m + 1) / wS * δ ^ 2 := by ring

/-- An instance of the slope hypotheses of `itohKiyono_targeted_cost_secondOrder`: with
`a(z) = 1` and `a*(z) = 2 - z`, `A(z) = 2 - z` has slope exactly `-1` (so `m = M = 1`), is
positive, and is strictly decreasing. -/
theorem itohKiyono_linear_instance :
    (∀ z ∈ Icc (0 : ℝ) 1, 0 < (fun _ : ℝ => (1 : ℝ)) z) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1, z ≤ z' →
        1 * (z' - z) ≤ relProductivity (fun _ => 1) (fun x => 2 - x) z -
            relProductivity (fun _ => 1) (fun x => 2 - x) z' ∧
          relProductivity (fun _ => 1) (fun x => 2 - x) z -
            relProductivity (fun _ => 1) (fun x => 2 - x) z' ≤ 1 * (z' - z)) ∧
      StrictAntiOn (relProductivity (fun _ => 1) (fun x => 2 - x)) (Icc 0 1) := by
  refine ⟨fun _ _ => one_pos, fun z _ z' _ _ => ?_, fun x _ y _ hxy => ?_⟩
  · unfold relProductivity
    constructor <;> linarith
  · unfold relProductivity
    simp only [div_one]
    linarith

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-! # Export subsidies with a Cournot duopoly in a third market

Feenstra, Chapter 8, "Subsidies with Imperfect Competition: Cournot Duopoly", pp. 286–288,
(8.24)–(8.28), Figures 8.8–8.9 (Brander and Spencer 1985).

A home firm selling `x` and a foreign firm selling `x*` compete in quantities in a third market,
with home inverse demand `p(x, x*)` and home cost `C(x)`; the home firm receives a specific export
subsidy `s`.

* `thirdMarketCournotProfit` (8.24)/(8.26); `equation_8_25_8_27`: the first-order condition
  `p + s + x pₓ - C' = 0` at a local profit maximum.
* `thirdMarketCournot_dx_ds`: totally differentiating (8.27) along the home reaction curve,
  `dx/ds = -1/πₓₓ > 0` (the reaction curve shifts right).
* `equation_8_28`: welfare `W = [p + s]x - C - sx = p x - C`, the un-subsidised profit.
* `thirdMarketCournot_equilibrium_dx_ds`: at the equilibrium (both firms on their reaction
  curves), `dx/ds = -1/(πₓₓ(1 - r' r*'))`, positive under the second-order condition and
  stability `r' r*' < 1` (Feenstra's "RR cuts R*R* from above").
* `thirdMarketCournot_welfare_hasDerivAt`: `dW/ds = π_{x*} r*' dx/ds` at `s = 0`.
* `branderSpencer_cournot`: part (a) of the theorem on p. 291 with the slope conditions the text
  states on pp. 286–287 (downward-sloping reaction curves, stability, `p_{x*} < 0`): a small
  subsidy raises home welfare.
* `thirdMarketCournot_optimalSubsidy_iff_stackelberg`: if every home output can be induced by
  some subsidy, a subsidy is optimal iff it induces the Stackelberg leader's output (Tirole's
  `IsStackelbergSPE`); `thirdMarketCournot_tangency`: at an interior Stackelberg point the
  iso-welfare contour is tangent to the foreign reaction curve.
* Linear instance `p = α - x - x*`, cost `cx`, `A = α - c > 0`:
  `thirdMarketCournotLin_nash` (equilibrium `x = (A + 2s)/3`, `x* = (A - s)/3`),
  `thirdMarketCournotLin_welfare`, `thirdMarketCournotLin_optimal` (`s = A/4` is optimal, welfare
  `A²/8 > A²/9`), `thirdMarketCournotLin_stackelberg`, and `branderSpencer_cournot_instance`
  (the hypotheses of `branderSpencer_cournot` hold).

The helper `thirdMarket_local_increase` turns a positive derivative into a strict local increase.
-/

namespace Feenstra.QuotasSubsidies

open Filter Topology

/-- A positive derivative at `x₀` gives a strict local increase on both sides of `x₀`. -/
theorem thirdMarket_local_increase {f : ℝ → ℝ} {f' x0 : ℝ} (hf : HasDerivAt f f' x0)
    (hpos : 0 < f') :
    ∃ ε > 0, (∀ s, x0 < s → s < x0 + ε → f x0 < f s) ∧
      (∀ s, x0 - ε < s → s < x0 → f s < f x0) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hf
  have hev : ∀ᶠ y in 𝓝[≠] x0, 0 < slope f x0 y := ht.eventually (eventually_gt_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, h⟩ := hev
  refine ⟨ε, hε, fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · have hd : dist s x0 < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have := h hd (ne_of_gt h1)
    rw [slope_def_field] at this
    have hden : 0 < s - x0 := by linarith
    have := (div_pos_iff_of_pos_right hden).1 this
    linarith
  · have hd : dist s x0 < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    have := h hd (ne_of_lt h2)
    rw [slope_def_field] at this
    have hden : s - x0 < 0 := by linarith
    have := (div_pos_iff.1 this)
    rcases this with ⟨_, h3⟩ | ⟨h3, _⟩
    · linarith
    · linarith

/-- A negative derivative at `x₀` gives a strict local decrease on both sides of `x₀`. -/
theorem thirdMarket_local_decrease {f : ℝ → ℝ} {f' x0 : ℝ} (hf : HasDerivAt f f' x0)
    (hneg : f' < 0) :
    ∃ ε > 0, (∀ s, x0 < s → s < x0 + ε → f s < f x0) ∧
      (∀ s, x0 - ε < s → s < x0 → f x0 < f s) := by
  obtain ⟨ε, hε, h1, h2⟩ := thirdMarket_local_increase hf.neg (by linarith)
  refine ⟨ε, hε, fun s a b => ?_, fun s a b => ?_⟩
  · have := h1 s a b
    simp only [Pi.neg_apply] at this
    linarith
  · have := h2 s a b
    simp only [Pi.neg_apply] at this
    linarith

/-- Home profit from exports to the third market with a specific subsidy `s`, Feenstra (8.26),
p. 287: `π = [p(x, x*) + s] x - C(x)`; `s = 0` is (8.24). -/
def thirdMarketCournotProfit (p : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s x xs : ℝ) : ℝ :=
  (p x xs + s) * x - C x

/-- Home welfare, Feenstra (8.28), p. 288: subsidised profit minus the subsidy cost `s x`. -/
def thirdMarketCournotWelfare (p : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s x xs : ℝ) : ℝ :=
  thirdMarketCournotProfit p C s x xs - s * x

/-- Feenstra (8.25) and (8.27), pp. 286–287: at a local maximum of the (subsidised) profit in `x`,
`πₓ = p(x, x*) + s + x pₓ - C'(x) = 0`; `s = 0` is (8.25). -/
theorem equation_8_25_8_27 {p : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {s xs x0 px c' : ℝ}
    (hmax : IsLocalMax (fun x => thirdMarketCournotProfit p C s x xs) x0)
    (hp : HasDerivAt (fun x => p x xs) px x0) (hC : HasDerivAt C c' x0) :
    p x0 xs + s + x0 * px - c' = 0 := by
  have hd : HasDerivAt (fun x => thirdMarketCournotProfit p C s x xs)
      (px * x0 + (p x0 xs + s) * 1 - c') x0 :=
    (((hp.add_const s).mul (hasDerivAt_id x0)).sub hC)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- Feenstra p. 287, `dx/ds = -1/πₓₓ > 0`: along the home reaction curve `x = r(x*, s)` (foreign
sales fixed), the first-order condition (8.27) reads `φ(x(s)) + s = 0` with `φ` the un-subsidised
marginal profit (the subsidy enters `πₓ` additively), and `πₓₓ = φ'`. Differentiating gives
`dx/ds = -1/πₓₓ`, positive under the second-order condition `πₓₓ < 0`. -/
theorem thirdMarketCournot_dx_ds {φ x : ℝ → ℝ} {s0 x' πxx : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 s0, φ (x s) + s = 0) (hx : HasDerivAt x x' s0)
    (hφ : HasDerivAt φ πxx (x s0)) (hsoc : πxx < 0) : x' = -1 / πxx ∧ 0 < x' := by
  have hg : HasDerivAt (fun s => φ (x s) + s) (πxx * x' + 1) s0 :=
    (hφ.comp s0 hx).add (hasDerivAt_id s0)
  have h0 : HasDerivAt (fun s => φ (x s) + s) 0 s0 :=
    (hasDerivAt_const s0 (0 : ℝ)).congr_of_eventuallyEq hfoc
  have he := hg.unique h0
  have hx' : x' = -1 / πxx := by
    rw [eq_div_iff hsoc.ne]
    linarith
  refine ⟨hx', ?_⟩
  rw [hx']
  exact div_pos_of_neg_of_neg (by norm_num) hsoc

/-- The value of a linear map on `ℝ × ℝ` in terms of its partials. -/
theorem thirdMarket_clm_apply (L : ℝ × ℝ →L[ℝ] ℝ) (u v : ℝ) :
    L (u, v) = u * L (1, 0) + v * L (0, 1) := by
  have h : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The equilibrium path `s ↦ (x(s), r*(x(s)))` has derivative `(x', r*' x')`. -/
theorem thirdMarket_path_hasDerivAt {x xs rs : ℝ → ℝ} {x' rs' : ℝ}
    (hreact : ∀ s, xs s = rs (x s)) (hx : HasDerivAt x x' 0) (hrs : HasDerivAt rs rs' (x 0)) :
    HasDerivAt (fun s => (x s, xs s)) (x', rs' * x') 0 := by
  have hxs : HasDerivAt xs (rs' * x') 0 := by
    have h : xs = rs ∘ x := funext hreact
    rw [h]
    exact hrs.comp 0 hx
  exact hx.prodMk hxs

/-- Feenstra pp. 286–287, the equilibrium response to the subsidy. The home first-order
condition (8.27) is `Φ(x, x*) + s = 0` (`Φ` the un-subsidised marginal profit, with partials
`πₓₓ = Φ'(1,0)` and `π_{xx*} = Φ'(0,1)`), the foreign firm stays on its reaction curve
`x* = r*(x)`, and the home reaction slope is `r' = -π_{xx*}/πₓₓ`. Then
`dx/ds = -1/(πₓₓ(1 - r' r*'))`, which is positive when `πₓₓ < 0` and `r' r*' < 1`. -/
theorem thirdMarketCournot_equilibrium_dx_ds {Φ : ℝ × ℝ → ℝ} {Φ' : ℝ × ℝ →L[ℝ] ℝ}
    {x xs rs : ℝ → ℝ} {x' rs' : ℝ} (hfoc : ∀ᶠ s in 𝓝 0, Φ (x s, xs s) + s = 0)
    (hreact : ∀ s, xs s = rs (x s)) (hx : HasDerivAt x x' 0) (hrs : HasDerivAt rs rs' (x 0))
    (hΦ : HasFDerivAt Φ Φ' (x 0, xs 0)) (hsoc : Φ' (1, 0) < 0)
    (hstab : -Φ' (0, 1) / Φ' (1, 0) * rs' < 1) :
    x' = -1 / (Φ' (1, 0) * (1 - -Φ' (0, 1) / Φ' (1, 0) * rs')) ∧ 0 < x' := by
  have hc := thirdMarket_path_hasDerivAt hreact hx hrs
  have hg : HasDerivAt (fun s => Φ (x s, xs s) + s) (Φ' (x', rs' * x') + 1) 0 :=
    (hΦ.comp_hasDerivAt (x := 0) (f := fun s => (x s, xs s)) hc).add (hasDerivAt_id 0)
  have h0 : HasDerivAt (fun s => Φ (x s, xs s) + s) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hfoc
  have he := hg.unique h0
  rw [thirdMarket_clm_apply] at he
  have hne : Φ' (1, 0) ≠ 0 := hsoc.ne
  have hbr : Φ' (1, 0) * (1 - -Φ' (0, 1) / Φ' (1, 0) * rs') = Φ' (1, 0) + Φ' (0, 1) * rs' := by
    field_simp
    ring
  have hneg : Φ' (1, 0) * (1 - -Φ' (0, 1) / Φ' (1, 0) * rs') < 0 :=
    mul_neg_of_neg_of_pos hsoc (by linarith)
  have hx' : x' = -1 / (Φ' (1, 0) * (1 - -Φ' (0, 1) / Φ' (1, 0) * rs')) := by
    rw [eq_div_iff hneg.ne, hbr]
    linarith
  refine ⟨hx', ?_⟩
  rw [hx']
  exact div_pos_of_neg_of_neg (by norm_num) hneg

/-- Feenstra (8.28), p. 288: welfare equals the un-subsidised profit (8.24),
`[p(x, x*) + s] x - C(x) - s x = p(x, x*) x - C(x)`. -/
theorem equation_8_28 (p : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s x xs : ℝ) :
    thirdMarketCournotWelfare p C s x xs = thirdMarketCournotProfit p C 0 x xs := by
  unfold thirdMarketCournotWelfare thirdMarketCournotProfit
  ring

/-- Feenstra p. 288: along the equilibrium path, with the home first-order condition (8.25)
`πₓ = 0` holding at `s = 0`, the welfare derivative is the strategic effect alone:
`dW/ds = π_{x*} r*' dx/ds`. -/
theorem thirdMarketCournot_welfare_hasDerivAt {π : ℝ × ℝ → ℝ} {π' : ℝ × ℝ →L[ℝ] ℝ}
    {x xs rs : ℝ → ℝ} {x' rs' : ℝ} (hπ : HasFDerivAt π π' (x 0, xs 0)) (hfoc0 : π' (1, 0) = 0)
    (hreact : ∀ s, xs s = rs (x s)) (hx : HasDerivAt x x' 0) (hrs : HasDerivAt rs rs' (x 0)) :
    HasDerivAt (fun s => π (x s, xs s)) (π' (0, 1) * rs' * x') 0 := by
  have hc := thirdMarket_path_hasDerivAt hreact hx hrs
  have h := hπ.comp_hasDerivAt (x := 0) (f := fun s => (x s, xs s)) hc
  rw [thirdMarket_clm_apply, hfoc0] at h
  have heq : π' (0, 1) * rs' * x' = x' * 0 + rs' * x' * π' (0, 1) := by ring
  rw [heq]
  exact h

/-- **Theorem (Brander and Spencer 1985), part (a)**, Feenstra p. 291, with the conditions of
pp. 286–287 that the statement omits. Cournot duopoly in a third market; `x(s)`, `x*(s)` the
equilibrium sales under subsidy `s`, the foreign firm on its reaction curve `x* = r*(x)` with
`r*' < 0` (downward sloping); the home first-order condition (8.27) `Φ(x, x*) + s = 0`, with `Φ`
the marginal un-subsidised profit (`Φ = ∂π/∂x`, so `π'(1,0) = Φ` at the free-trade point); the
second-order condition `πₓₓ < 0`; stability `r' r*' < 1`; and `π_{x*} = x p_{x*} < 0`. Then a
small subsidy raises home welfare (8.28): there is `ε > 0` with `W(0) < W(s)` for `0 < s < ε`. -/
theorem branderSpencer_cournot {p : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {Φ : ℝ × ℝ → ℝ}
    {Φ' π' : ℝ × ℝ →L[ℝ] ℝ} {x xs rs : ℝ → ℝ} {x' rs' : ℝ}
    (hπ : HasFDerivAt (fun v : ℝ × ℝ => p v.1 v.2 * v.1 - C v.1) π' (x 0, xs 0))
    (hpartial : π' (1, 0) = Φ (x 0, xs 0)) (hfoc : ∀ᶠ s in 𝓝 0, Φ (x s, xs s) + s = 0)
    (hreact : ∀ s, xs s = rs (x s)) (hx : HasDerivAt x x' 0) (hrs : HasDerivAt rs rs' (x 0))
    (hΦ : HasFDerivAt Φ Φ' (x 0, xs 0)) (hsoc : Φ' (1, 0) < 0)
    (hstab : -Φ' (0, 1) / Φ' (1, 0) * rs' < 1) (hdown : rs' < 0) (hstrat : π' (0, 1) < 0) :
    0 < x' ∧ ∃ ε > 0, ∀ s, 0 < s → s < ε →
      thirdMarketCournotWelfare p C 0 (x 0) (xs 0) <
        thirdMarketCournotWelfare p C s (x s) (xs s) := by
  have hx' := (thirdMarketCournot_equilibrium_dx_ds hfoc hreact hx hrs hΦ hsoc hstab).2
  have hfoc0 : π' (1, 0) = 0 := by
    rw [hpartial]
    have := hfoc.self_of_nhds
    simpa using this
  have hW := thirdMarketCournot_welfare_hasDerivAt hπ hfoc0 hreact hx hrs
  have hpos : 0 < π' (0, 1) * rs' * x' := mul_pos (mul_pos_of_neg_of_neg hstrat hdown) hx'
  obtain ⟨ε, hε, h1, -⟩ := thirdMarket_local_increase hW hpos
  refine ⟨hx', ε, hε, fun s hs hsε => ?_⟩
  have := h1 s hs (by linarith)
  simp only [equation_8_28, thirdMarketCournotProfit]
  simpa using this

/-- Feenstra p. 288, "an optimal subsidy … tangent to the foreign reaction curve" (Figure 8.9),
as a global statement. Let `r*` be the foreign best response, `x(s)` the home output induced by
subsidy `s` in equilibrium, and welfare `W(s) = π(x(s), r*(x(s)))` (by (8.28), `π` is the
un-subsidised home profit). If every home output is induced by some subsidy, then `s₀` is an
optimal subsidy iff `x(s₀)` is the Stackelberg leader's output (Tirole's `IsStackelbergSPE`,
home as leader). -/
theorem thirdMarketCournot_optimalSubsidy_iff_stackelberg {π πF : ℝ → ℝ → ℝ} {rs x : ℝ → ℝ}
    (hbr : ∀ k k', πF k k' ≤ πF k (rs k)) (hsurj : Function.Surjective x) (s0 : ℝ) :
    (∀ s, π (x s) (rs (x s)) ≤ π (x s0) (rs (x s0))) ↔
      TIO.EntryAccommodationExit.IsStackelbergSPE π πF (x s0) rs := by
  constructor
  · intro h
    refine ⟨hbr, fun k => ?_⟩
    obtain ⟨s, rfl⟩ := hsurj k
    exact h s
  · rintro ⟨-, h⟩ s
    exact h (x s)

/-- Feenstra p. 288, Figure 8.9, the tangency: at an interior maximum `x̂` of the leader's
welfare along the foreign reaction curve, `L(x) = π(x, r*(x))`, the first-order condition is
`πₓ + π_{x*} r*' = 0`, so the slope of the iso-welfare contour, `-πₓ/π_{x*}`, equals the slope
`r*'` of the foreign reaction curve. -/
theorem thirdMarketCournot_tangency {π : ℝ × ℝ → ℝ} {π' : ℝ × ℝ →L[ℝ] ℝ} {rs : ℝ → ℝ}
    {xh rs' : ℝ} (hmax : IsLocalMax (fun x => π (x, rs x)) xh)
    (hπ : HasFDerivAt π π' (xh, rs xh)) (hrs : HasDerivAt rs rs' xh) (hne : π' (0, 1) ≠ 0) :
    π' (1, 0) + π' (0, 1) * rs' = 0 ∧ -π' (1, 0) / π' (0, 1) = rs' := by
  have hc : HasDerivAt (fun x => (x, rs x)) (1, rs') xh := (hasDerivAt_id xh).prodMk hrs
  have h := hπ.comp_hasDerivAt (x := xh) (f := fun x => (x, rs x)) hc
  have h0 := hmax.hasDerivAt_eq_zero h
  rw [thirdMarket_clm_apply] at h0
  have h1 : π' (1, 0) + π' (0, 1) * rs' = 0 := by linarith
  refine ⟨h1, ?_⟩
  field_simp
  linarith

/-- Linear third-market demand `p(x, x*) = α - x - x*`. -/
def thirdMarketCournotLinP (α : ℝ) (x xs : ℝ) : ℝ := α - x - xs

/-- Linear instance, Nash equilibrium with subsidy `s` (`A = α - c`): `x = (A + 2s)/3` maximises
home subsidised profit against `x* = (A - s)/3`, which maximises foreign profit
`(α - x - x* - c)x*` against `x`. -/
theorem thirdMarketCournotLin_nash (α c s : ℝ) :
    (∀ y, thirdMarketCournotProfit (thirdMarketCournotLinP α) (fun q => c * q) s y
        ((α - c - s) / 3) ≤
      thirdMarketCournotProfit (thirdMarketCournotLinP α) (fun q => c * q) s
        ((α - c + 2 * s) / 3) ((α - c - s) / 3)) ∧
      ∀ y, (thirdMarketCournotLinP α ((α - c + 2 * s) / 3) y - c) * y ≤
        (thirdMarketCournotLinP α ((α - c + 2 * s) / 3) ((α - c - s) / 3) - c) *
          ((α - c - s) / 3) := by
  unfold thirdMarketCournotProfit thirdMarketCournotLinP
  refine ⟨fun y => ?_, fun y => ?_⟩
  · nlinarith [sq_nonneg (y - (α - c + 2 * s) / 3)]
  · nlinarith [sq_nonneg (y - (α - c - s) / 3)]

/-- Linear instance, welfare (8.28) at the equilibrium: `W(s) = (A - s)(A + 2s)/9`. -/
theorem thirdMarketCournotLin_welfare (α c s : ℝ) :
    thirdMarketCournotWelfare (thirdMarketCournotLinP α) (fun q => c * q) s
        ((α - c + 2 * s) / 3) ((α - c - s) / 3) = (α - c - s) * (α - c + 2 * s) / 9 := by
  unfold thirdMarketCournotWelfare thirdMarketCournotProfit thirdMarketCournotLinP
  ring

/-- Linear instance: the subsidy `s = A/4` is optimal, with welfare `A²/8`, above the free-trade
welfare `A²/9` when `A ≠ 0`. -/
theorem thirdMarketCournotLin_optimal {A : ℝ} (hA : A ≠ 0) :
    (∀ s, (A - s) * (A + 2 * s) / 9 ≤ (A - A / 4) * (A + 2 * (A / 4)) / 9) ∧
      (A - A / 4) * (A + 2 * (A / 4)) / 9 = A ^ 2 / 8 ∧
      (A - 0) * (A + 2 * 0) / 9 < A ^ 2 / 8 := by
  refine ⟨fun s => by nlinarith [sq_nonneg (A - 4 * s)], by ring, ?_⟩
  have := pow_pos (abs_pos.2 hA) 2
  rw [sq_abs] at this
  nlinarith

/-- Linear instance, the optimal subsidy is the Stackelberg point: with profits
`π(x, x*) = (A - x - x*)x`, `π*(x, x*) = (A - x - x*)x*` and foreign best response
`r*(x) = (A - x)/2`, home output `x(A/4) = A/2` is the Stackelberg leader's output. -/
theorem thirdMarketCournotLin_stackelberg (A : ℝ) :
    TIO.EntryAccommodationExit.IsStackelbergSPE (fun x xs => (A - x - xs) * x)
      (fun x xs => (A - x - xs) * xs) ((A + 2 * (A / 4)) / 3) (fun x => (A - x) / 2) ∧
      (A + 2 * (A / 4)) / 3 = A / 2 := by
  refine ⟨⟨fun k k' => ?_, fun k => ?_⟩, by ring⟩
  · nlinarith [sq_nonneg (k' - (A - k) / 2)]
  · nlinarith [sq_nonneg (k - A / 2)]

/-- The hypotheses of `branderSpencer_cournot` hold in the linear instance with `A = α - c > 0`:
`x(s) = (A + 2s)/3`, `x*(s) = (A - s)/3 = r*(x(s))`, `Φ(x, x*) = A - 2x - x*`. -/
theorem branderSpencer_cournot_instance {α c : ℝ} (hA : 0 < α - c) :
    0 < (2 : ℝ) / 3 ∧ ∃ ε > 0, ∀ s, 0 < s → s < ε →
      thirdMarketCournotWelfare (thirdMarketCournotLinP α) (fun q => c * q) 0
          ((α - c + 2 * 0) / 3) ((α - c - 0) / 3) <
        thirdMarketCournotWelfare (thirdMarketCournotLinP α) (fun q => c * q) s
          ((α - c + 2 * s) / 3) ((α - c - s) / 3) := by
  set A := α - c with hAdef
  have hx : HasDerivAt (fun s : ℝ => (A + 2 * s) / 3) (2 / 3) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add A).div_const 3
    simpa using this
  have hrs : HasDerivAt (fun x : ℝ => (A - x) / 2) (-1 / 2) ((A + 2 * 0) / 3) := by
    have := ((hasDerivAt_id ((A + 2 * 0) / 3)).const_sub A).div_const 2
    simpa [neg_div] using this
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((A + 2 * 0) / 3, (A - 0) / 3))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((A + 2 * 0) / 3, (A - 0) / 3))
  have hΦ : HasFDerivAt (fun v : ℝ × ℝ => A - 2 * v.1 - v.2)
      (-(2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((A + 2 * 0) / 3, (A - 0) / 3) := by
    have := ((hasFDerivAt_const A _).sub (hfst.const_smul (2 : ℝ))).sub hsnd
    convert this using 1
    ext <;> simp
  have hπ : HasFDerivAt (fun v : ℝ × ℝ => thirdMarketCournotLinP α v.1 v.2 * v.1 - c * v.1)
      (((A - 2 * ((A + 2 * 0) / 3) - (A - 0) / 3)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        ((A + 2 * 0) / 3) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((A + 2 * 0) / 3, (A - 0) / 3) := by
    have hlin : HasFDerivAt (fun v : ℝ × ℝ => A - v.1 - v.2)
        (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((A + 2 * 0) / 3, (A - 0) / 3) := by
      have := ((hasFDerivAt_const A _).sub hfst).sub hsnd
      convert this using 1
      ext <;> simp
    have h := hlin.mul hfst
    convert h using 1
    · funext v
      simp only [Pi.mul_apply, thirdMarketCournotLinP, hAdef]
      ring
    · ext
      · simp
        ring
      · simp
  have key := branderSpencer_cournot (p := thirdMarketCournotLinP α) (C := fun q => c * q)
    (Φ := fun v : ℝ × ℝ => A - 2 * v.1 - v.2) (x := fun s => (A + 2 * s) / 3)
    (xs := fun s => (A - s) / 3) (rs := fun x => (A - x) / 2) hπ
    (by simp) (Eventually.of_forall (fun s => by ring)) (fun s => by ring) hx hrs hΦ
    (by simp) (by simp; norm_num) (by norm_num)
    (by simp; linarith)
  exact key
end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-! # Export subsidies with a Bertrand duopoly in a third market; the Brander–Spencer /
Eaton–Grossman theorem

Feenstra, Chapter 8, "Bertrand Duopoly", pp. 289–291, (8.29)–(8.32), Figures 8.10–8.11, and the
Theorem (Brander and Spencer 1985; Eaton and Grossman 1986), p. 291.

The home firm sets price `p`, the foreign firm `p*`; home sales are `x(p, p*)`, cost `C(x)`, and the
home firm receives `p + s` per unit.

* `thirdMarketBertrandProfit` (8.29); `equation_8_30`: the first-order condition
  `x + (p + s)x_p - C'(x)x_p = 0` at a local profit maximum.
* `equation_8_31`: along the home reaction curve, `dp/ds = -x_p/π_pp < 0`.
* `equation_8_32`: welfare `W = (p + s)x - C - sx = px - C`.
* `thirdMarketBertrand_stability_of_elasticities`: the book's reaction-curve conditions
  `r_{p*} p*/p < 1` and `r*_p p/p* < 1` (p. 289) give stability `r' r*' < 1`.
* `thirdMarketBertrand_equilibrium_dp_ds`: at the equilibrium, `dp/ds = -x_p/(π_pp(1 - r' r*'))`,
  negative under `x_p < 0`, `π_pp < 0` and stability.
* `eatonGrossman_bertrand`: part (b) of the theorem, with upward-sloping foreign reaction curve,
  stability and `π_{p*} = (p - C')x_{p*} > 0`: a small subsidy lowers welfare and a small export
  tax raises it.
* `branderSpencerEatonGrossman`: the theorem of p. 291, (a) and (b) together, with the
  slope conditions that the printed statement omits.
* Linear instance `x = a - p + d p*` with cost `cx`: `eatonGrossman_bertrand_instance` checks the
  hypotheses of `eatonGrossman_bertrand` and draws its conclusion.
-/

namespace Feenstra.QuotasSubsidies

open Filter Topology

/-- Home profit from exports to the third market under Bertrand competition with a specific
subsidy `s`, Feenstra (8.29), p. 289: `π = (p + s)x(p, p*) - C[x(p, p*)]`. -/
def thirdMarketBertrandProfit (x : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s p ps : ℝ) : ℝ :=
  (p + s) * x p ps - C (x p ps)

/-- Home welfare, Feenstra (8.32), p. 290: subsidised profit minus the subsidy cost `s x`. -/
def thirdMarketBertrandWelfare (x : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s p ps : ℝ) : ℝ :=
  thirdMarketBertrandProfit x C s p ps - s * x p ps

/-- Feenstra (8.30), p. 289: at a local maximum of profit (8.29) in `p`,
`π_p = x(p, p*) + (p + s)x_p - C'(x)x_p = 0`. -/
theorem equation_8_30 {x : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {s ps p0 xp c' : ℝ}
    (hmax : IsLocalMax (fun p => thirdMarketBertrandProfit x C s p ps) p0)
    (hx : HasDerivAt (fun p => x p ps) xp p0) (hC : HasDerivAt C c' (x p0 ps)) :
    x p0 ps + (p0 + s) * xp - c' * xp = 0 := by
  have hd : HasDerivAt (fun p => thirdMarketBertrandProfit x C s p ps)
      (1 * x p0 ps + (p0 + s) * xp - c' * xp) p0 :=
    (((hasDerivAt_id p0).add_const s).mul hx).sub (hC.comp p0 hx)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- Feenstra (8.31), p. 290: along the home reaction curve `p = r(p*, s)` (foreign price fixed)
the first-order condition (8.30) reads `φ(p(s)) + s ψ(p(s)) = 0`, where `φ` is the un-subsidised
marginal profit and `ψ = x_p`. With `π_pp = φ' + s ψ'` (the derivative of (8.30) in `p`),
`dp/ds = -x_p/π_pp`, negative when `x_p < 0` and `π_pp < 0`. -/
theorem equation_8_31 {φ ψ p : ℝ → ℝ} {s0 p' φ' ψ' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 s0, φ (p s) + s * ψ (p s) = 0) (hp : HasDerivAt p p' s0)
    (hφ : HasDerivAt φ φ' (p s0)) (hψ : HasDerivAt ψ ψ' (p s0))
    (hxp : ψ (p s0) < 0) (hsoc : φ' + s0 * ψ' < 0) :
    p' = -ψ (p s0) / (φ' + s0 * ψ') ∧ p' < 0 := by
  have hg : HasDerivAt (fun s => φ (p s) + s * ψ (p s))
      (φ' * p' + (1 * ψ (p s0) + s0 * (ψ' * p'))) s0 :=
    (hφ.comp s0 hp).add ((hasDerivAt_id s0).mul (hψ.comp s0 hp))
  have h0 : HasDerivAt (fun s => φ (p s) + s * ψ (p s)) 0 s0 :=
    (hasDerivAt_const s0 (0 : ℝ)).congr_of_eventuallyEq hfoc
  have he := hg.unique h0
  have hp' : p' = -ψ (p s0) / (φ' + s0 * ψ') := by
    rw [eq_div_iff hsoc.ne]
    linarith
  refine ⟨hp', ?_⟩
  rw [hp']
  exact div_neg_of_pos_of_neg (by linarith) hsoc

/-- Feenstra (8.32), p. 290: welfare equals the un-subsidised profit,
`(p + s)x - C(x) - sx = px - C(x)`. -/
theorem equation_8_32 (x : ℝ → ℝ → ℝ) (C : ℝ → ℝ) (s p ps : ℝ) :
    thirdMarketBertrandWelfare x C s p ps = thirdMarketBertrandProfit x C 0 p ps := by
  unfold thirdMarketBertrandWelfare thirdMarketBertrandProfit
  ring

/-- Feenstra p. 289: the reaction-curve conditions `r_{p*}·p*/p < 1` and `r*_p·p/p* < 1`, with
both curves upward sloping, imply the stability condition `r' r*' < 1`. -/
theorem thirdMarketBertrand_stability_of_elasticities {p ps r' rs' : ℝ} (hp : 0 < p)
    (hps : 0 < ps) (hr : 0 < r') (hrs : 0 < rs') (he : r' * ps / p < 1) (hes : rs' * p / ps < 1) :
    r' * rs' < 1 := by
  have h1 : 0 < r' * ps / p := by positivity
  have h2 : 0 < rs' * p / ps := by positivity
  have hprod : r' * ps / p * (rs' * p / ps) = r' * rs' := by
    field_simp
  have : r' * ps / p * (rs' * p / ps) < 1 := by nlinarith
  linarith

/-- Feenstra pp. 289–290, the equilibrium response to the subsidy. The home first-order condition
(8.30) is `Ψ(p, p*) + s X(p, p*) = 0` (`Ψ` the un-subsidised marginal profit, `X = x_p`), with
`π_pp = Ψ'(1,0)` and home reaction slope `r' = -Ψ'(0,1)/Ψ'(1,0)`; the foreign firm stays on its
reaction curve `p* = r*(p)`. Then at `s = 0`, `dp/ds = -x_p/(π_pp(1 - r' r*'))`, negative when
`x_p < 0`, `π_pp < 0` and `r' r*' < 1`. -/
theorem thirdMarketBertrand_equilibrium_dp_ds {Ψ X : ℝ × ℝ → ℝ} {Ψ' X' : ℝ × ℝ →L[ℝ] ℝ}
    {p ps rs : ℝ → ℝ} {p' rs' : ℝ}
    (hfoc : ∀ᶠ s in 𝓝 0, Ψ (p s, ps s) + s * X (p s, ps s) = 0)
    (hreact : ∀ s, ps s = rs (p s)) (hp : HasDerivAt p p' 0) (hrs : HasDerivAt rs rs' (p 0))
    (hΨ : HasFDerivAt Ψ Ψ' (p 0, ps 0)) (hX : HasFDerivAt X X' (p 0, ps 0))
    (hxp : X (p 0, ps 0) < 0) (hsoc : Ψ' (1, 0) < 0)
    (hstab : -Ψ' (0, 1) / Ψ' (1, 0) * rs' < 1) :
    p' = -X (p 0, ps 0) / (Ψ' (1, 0) * (1 - -Ψ' (0, 1) / Ψ' (1, 0) * rs')) ∧ p' < 0 := by
  have hc := thirdMarket_path_hasDerivAt hreact hp hrs
  have hΨc := hΨ.comp_hasDerivAt (x := 0) (f := fun s => (p s, ps s)) hc
  have hXc := hX.comp_hasDerivAt (x := 0) (f := fun s => (p s, ps s)) hc
  have hg : HasDerivAt (fun s => Ψ (p s, ps s) + s * X (p s, ps s))
      (Ψ' (p', rs' * p') + (1 * X (p 0, ps 0) + 0 * X' (p', rs' * p'))) 0 :=
    hΨc.add ((hasDerivAt_id (0 : ℝ)).mul hXc)
  have h0 : HasDerivAt (fun s => Ψ (p s, ps s) + s * X (p s, ps s)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hfoc
  have he := hg.unique h0
  rw [thirdMarket_clm_apply] at he
  have hne : Ψ' (1, 0) ≠ 0 := hsoc.ne
  have hbr : Ψ' (1, 0) * (1 - -Ψ' (0, 1) / Ψ' (1, 0) * rs') = Ψ' (1, 0) + Ψ' (0, 1) * rs' := by
    field_simp
    ring
  have hneg : Ψ' (1, 0) * (1 - -Ψ' (0, 1) / Ψ' (1, 0) * rs') < 0 :=
    mul_neg_of_neg_of_pos hsoc (by linarith)
  have hp' : p' = -X (p 0, ps 0) / (Ψ' (1, 0) * (1 - -Ψ' (0, 1) / Ψ' (1, 0) * rs')) := by
    rw [eq_div_iff hneg.ne, hbr]
    linarith
  refine ⟨hp', ?_⟩
  rw [hp']
  exact div_neg_of_pos_of_neg (by linarith) hneg

/-- **Theorem (Eaton and Grossman 1986), part (b)**, Feenstra p. 291, with the conditions of
pp. 289–290: Bertrand duopoly in a third market; `p(s)`, `p*(s)` the equilibrium prices, the
foreign firm on its reaction curve `p* = r*(p)` with `r*' > 0` (upward sloping); the home
first-order condition (8.30) `Ψ(p, p*) + s x_p = 0` with `Ψ = ∂π/∂p` (so `π'(1,0) = Ψ` at the
free-trade point); `x_p < 0`; `π_pp < 0`; stability `r' r*' < 1`; and
`π_{p*} = (p - C')x_{p*} > 0`. Then welfare (8.32) falls with a small subsidy and rises with a
small export tax: there is `ε > 0` with `W(s) < W(0)` for `0 < s < ε` and `W(0) < W(s)` for
`-ε < s < 0`. -/
theorem eatonGrossman_bertrand {x : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {Ψ X : ℝ × ℝ → ℝ}
    {Ψ' X' π' : ℝ × ℝ →L[ℝ] ℝ} {p ps rs : ℝ → ℝ} {p' rs' : ℝ}
    (hπ : HasFDerivAt (fun v : ℝ × ℝ => v.1 * x v.1 v.2 - C (x v.1 v.2)) π' (p 0, ps 0))
    (hpartial : π' (1, 0) = Ψ (p 0, ps 0))
    (hfoc : ∀ᶠ s in 𝓝 0, Ψ (p s, ps s) + s * X (p s, ps s) = 0)
    (hreact : ∀ s, ps s = rs (p s)) (hp : HasDerivAt p p' 0) (hrs : HasDerivAt rs rs' (p 0))
    (hΨ : HasFDerivAt Ψ Ψ' (p 0, ps 0)) (hX : HasFDerivAt X X' (p 0, ps 0))
    (hxp : X (p 0, ps 0) < 0) (hsoc : Ψ' (1, 0) < 0)
    (hstab : -Ψ' (0, 1) / Ψ' (1, 0) * rs' < 1) (hup : 0 < rs') (hstrat : 0 < π' (0, 1)) :
    p' < 0 ∧ ∃ ε > 0,
      (∀ s, 0 < s → s < ε → thirdMarketBertrandWelfare x C s (p s) (ps s) <
        thirdMarketBertrandWelfare x C 0 (p 0) (ps 0)) ∧
      (∀ s, -ε < s → s < 0 → thirdMarketBertrandWelfare x C 0 (p 0) (ps 0) <
        thirdMarketBertrandWelfare x C s (p s) (ps s)) := by
  have hp' := (thirdMarketBertrand_equilibrium_dp_ds hfoc hreact hp hrs hΨ hX hxp hsoc hstab).2
  have hfoc0 : π' (1, 0) = 0 := by
    rw [hpartial]
    have := hfoc.self_of_nhds
    simpa using this
  have hW := thirdMarketCournot_welfare_hasDerivAt hπ hfoc0 hreact hp hrs
  have hneg : π' (0, 1) * rs' * p' < 0 := mul_neg_of_pos_of_neg (mul_pos hstrat hup) hp'
  obtain ⟨ε, hε, h1, h2⟩ := thirdMarket_local_decrease hW hneg
  refine ⟨hp', ε, hε, fun s hs hsε => ?_, fun s hs hs0 => ?_⟩
  · have := h1 s hs (by linarith)
    simp only [equation_8_32, thirdMarketBertrandProfit]
    simpa using this
  · have := h2 s (by linarith) hs0
    simp only [equation_8_32, thirdMarketBertrandProfit]
    simpa using this

/-- **Theorem (Brander and Spencer 1985; Eaton and Grossman 1986)**, Feenstra p. 291, stated with
the reaction-curve slope conditions that the printed statement omits (they are given in the text
on pp. 286–290). (a) Under Cournot duopoly with downward-sloping reaction curves, stability,
the second-order condition and `p_{x*} < 0`, a small export subsidy raises home welfare.
(b) Under Bertrand duopoly with upward-sloping reaction curves, stability, `x_p < 0`, the
second-order condition and `π_{p*} > 0`, a small export tax raises home welfare. -/
theorem branderSpencerEatonGrossman
    -- Cournot data
    {p : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {Φ : ℝ × ℝ → ℝ} {Φ' π' : ℝ × ℝ →L[ℝ] ℝ}
    {x xs rs : ℝ → ℝ} {x' rs' : ℝ}
    (hπ : HasFDerivAt (fun v : ℝ × ℝ => p v.1 v.2 * v.1 - C v.1) π' (x 0, xs 0))
    (hpartial : π' (1, 0) = Φ (x 0, xs 0)) (hfoc : ∀ᶠ s in 𝓝 0, Φ (x s, xs s) + s = 0)
    (hreact : ∀ s, xs s = rs (x s)) (hx : HasDerivAt x x' 0) (hrs : HasDerivAt rs rs' (x 0))
    (hΦ : HasFDerivAt Φ Φ' (x 0, xs 0)) (hsoc : Φ' (1, 0) < 0)
    (hstab : -Φ' (0, 1) / Φ' (1, 0) * rs' < 1) (hdown : rs' < 0) (hstrat : π' (0, 1) < 0)
    -- Bertrand data
    {xB : ℝ → ℝ → ℝ} {CB : ℝ → ℝ} {Ψ X : ℝ × ℝ → ℝ} {Ψ' X' πB' : ℝ × ℝ →L[ℝ] ℝ}
    {pB psB rsB : ℝ → ℝ} {pB' rsB' : ℝ}
    (hπB : HasFDerivAt (fun v : ℝ × ℝ => v.1 * xB v.1 v.2 - CB (xB v.1 v.2)) πB' (pB 0, psB 0))
    (hpartialB : πB' (1, 0) = Ψ (pB 0, psB 0))
    (hfocB : ∀ᶠ s in 𝓝 0, Ψ (pB s, psB s) + s * X (pB s, psB s) = 0)
    (hreactB : ∀ s, psB s = rsB (pB s)) (hpB : HasDerivAt pB pB' 0)
    (hrsB : HasDerivAt rsB rsB' (pB 0)) (hΨ : HasFDerivAt Ψ Ψ' (pB 0, psB 0))
    (hX : HasFDerivAt X X' (pB 0, psB 0)) (hxp : X (pB 0, psB 0) < 0) (hsocB : Ψ' (1, 0) < 0)
    (hstabB : -Ψ' (0, 1) / Ψ' (1, 0) * rsB' < 1) (hup : 0 < rsB') (hstratB : 0 < πB' (0, 1)) :
    (∃ ε > 0, ∀ s, 0 < s → s < ε →
      thirdMarketCournotWelfare p C 0 (x 0) (xs 0) <
        thirdMarketCournotWelfare p C s (x s) (xs s)) ∧
    (∃ ε > 0, ∀ s, -ε < s → s < 0 → thirdMarketBertrandWelfare xB CB 0 (pB 0) (psB 0) <
        thirdMarketBertrandWelfare xB CB s (pB s) (psB s)) := by
  refine ⟨(branderSpencer_cournot hπ hpartial hfoc hreact hx hrs hΦ hsoc hstab hdown hstrat).2,
    ?_⟩
  obtain ⟨-, ε, hε, -, h2⟩ := eatonGrossman_bertrand hπB hpartialB hfocB hreactB hpB hrsB hΨ hX
    hxp hsocB hstabB hup hstratB
  exact ⟨ε, hε, h2⟩

/-- Linear third-market demand for the home good under Bertrand competition,
`x(p, p*) = a - p + d p*`. -/
def thirdMarketBertrandLinX (a d : ℝ) (p ps : ℝ) : ℝ := a - p + d * ps

/-- Linear instance of `eatonGrossman_bertrand`: demand `x = a - p + d p*`, cost `cx`, symmetric
foreign reaction `r*(p) = (a + c + dp)/2`, with `0 < d < 1` and `0 ≤ c < a`. The equilibrium
home price is `p(s) = ((2 + d)(a + c) - 2s)/(4 - d²)`, the hypotheses of
`eatonGrossman_bertrand` hold, and so a small export tax raises home welfare. -/
theorem eatonGrossman_bertrand_instance {a c d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hc : 0 ≤ c)
    (hca : c < a) :
    ∃ ε > 0, ∀ s, -ε < s → s < 0 →
      thirdMarketBertrandWelfare (thirdMarketBertrandLinX a d) (fun q => c * q) 0
          (((2 + d) * (a + c) - 2 * 0) / (4 - d ^ 2))
          ((a + c + d * (((2 + d) * (a + c) - 2 * 0) / (4 - d ^ 2))) / 2) <
        thirdMarketBertrandWelfare (thirdMarketBertrandLinX a d) (fun q => c * q) s
          (((2 + d) * (a + c) - 2 * s) / (4 - d ^ 2))
          ((a + c + d * (((2 + d) * (a + c) - 2 * s) / (4 - d ^ 2))) / 2) := by
  set K := a + c with hK
  have h4 : 0 < 4 - d ^ 2 := by nlinarith
  set pf : ℝ → ℝ := fun s => ((2 + d) * K - 2 * s) / (4 - d ^ 2) with hpf
  set rf : ℝ → ℝ := fun q => (K + d * q) / 2 with hrf
  set P0 : ℝ × ℝ := (pf 0, rf (pf 0)) with hP0
  have hp : HasDerivAt pf (-2 / (4 - d ^ 2)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub ((2 + d) * K)).div_const
      (4 - d ^ 2)
    simpa [hpf, neg_div] using this
  have hrs : HasDerivAt rf (d / 2) (pf 0) := by
    have := (((hasDerivAt_id (pf 0)).const_mul d).const_add K).div_const 2
    simpa [hrf] using this
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := P0)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := P0)
  have hΨ : HasFDerivAt (fun v : ℝ × ℝ => a - 2 * v.1 + d * v.2 + c)
      (-(2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) P0 := by
    have := (((hasFDerivAt_const a _).sub (hfst.const_smul (2 : ℝ))).add
      (hsnd.const_smul d)).add_const c
    convert this using 1
    ext
    · simp
    · simp
  have hX : HasFDerivAt (fun _ : ℝ × ℝ => (-1 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) P0 :=
    hasFDerivAt_const _ _
  have hlin : HasFDerivAt (fun v : ℝ × ℝ => a - v.1 + d * v.2)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) P0 := by
    have := ((hasFDerivAt_const a _).sub hfst).add (hsnd.const_smul d)
    convert this using 1
    ext
    · simp
    · simp
  have hπ : HasFDerivAt (fun v : ℝ × ℝ => v.1 * thirdMarketBertrandLinX a d v.1 v.2 -
        c * thirdMarketBertrandLinX a d v.1 v.2)
      ((a - P0.1 + d * P0.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (P0.1 - c) • (-ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) P0 := by
    have h := (hfst.sub_const c).mul hlin
    convert h using 1
    · funext v
      simp only [Pi.mul_apply, thirdMarketBertrandLinX]
      ring
    · ext
      · simp
        ring
      · simp
  have hfoc : ∀ᶠ s in 𝓝 (0 : ℝ),
      (fun v : ℝ × ℝ => a - 2 * v.1 + d * v.2 + c) (pf s, rf (pf s)) +
        s * (fun _ : ℝ × ℝ => (-1 : ℝ)) (pf s, rf (pf s)) = 0 := by
    refine Eventually.of_forall (fun s => ?_)
    simp only [hpf, hrf]
    field_simp
    rw [hK]
    ring
  have hstrat : 0 < ((a - P0.1 + d * P0.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (P0.1 - c) • (-ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (0, 1) := by
    have hp0 : pf 0 = K / (2 - d) := by
      simp only [hpf]
      have h2 : (2 : ℝ) - d ≠ 0 := by linarith
      field_simp
      ring
    simp only [hP0, hp0, add_apply, smul_apply, neg_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    have h2 : 0 < 2 - d := by linarith
    have : c < K / (2 - d) := by
      rw [lt_div_iff₀ h2, hK]
      nlinarith
    have : 0 < K / (2 - d) - c := by linarith
    nlinarith
  obtain ⟨-, ε, hε, -, h2⟩ := eatonGrossman_bertrand (x := thirdMarketBertrandLinX a d)
    (C := fun q => c * q) (p := pf) (ps := fun s => rf (pf s)) (rs := rf) hπ
    (by simp [hP0]; ring) hfoc (fun _ => rfl) hp hrs hΨ hX
    (by norm_num) (by simp) (by simp; nlinarith) (by linarith) hstrat
  exact ⟨ε, hε, fun s hs hs0 => h2 s hs hs0⟩

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-! # Subsidies to commercial aircraft: logit and nested-logit demand, multiproduct pricing

Feenstra, Chapter 8, "Subsidies to Commercial Aircraft", pp. 293–296, (8.33)–(8.37) (Irwin and
Pavcnik 2001), reusing Appendix B (`FeenstraDiscreteChoice`) and Tirole's multiproduct
first-order condition (`TIO.Monopoly.eq_1_6_separable`).

Quality-adjusted prices are `q_j = αp_j - β'z_j - ξ_j` (`aircraftQualityAdjPrice`), so the mean
utility of product `j` is `-q_j`.

* `equation_8_33`: with the outside good `0` (utility normalised to `q_0 = 0`) included, the
  logit share of product `i` is `e^{-q_i}/(1 + Σ_{j=1}^N e^{-q_j})`.
* `equation_8_34`: `ln s_i - ln s_0 = β'z_i - αp_i + ξ_i`.
* `equation_8_33_printed_sum_one`, `equation_8_34_printed_false`: correction. As printed, the
  denominator of (8.33) runs over `j = 1, …, N` only; the shares then sum to one, the outside
  share `1 - Σ sⱼ` is zero, and (8.34) fails.
* `equation_8_35`: the nested logit, `ln s_i - ln s_0 = β'z_i - αp_i + ρ ln s_{i|g} + ξ_i`
  (Appendix B, (B.19)); `aircraft_rho_estimate_admissible`: the estimate `ρ = 0.41` lies in
  `[0, 1)`.
* `aircraftProfit` (8.36) and `equation_8_37`: the multiproduct Bertrand first-order conditions
  `s_i + Σ_j (p_j - g_j) ∂s_j/∂p_i = 0`.

The estimates, the A-380 simulations and the 1992 agreement are empirical and not formalised.
-/

namespace Feenstra.QuotasSubsidies

open Real Finset Feenstra.DiscreteChoice

variable {ι : Type*}

/-- Quality-adjusted prices, Feenstra p. 294: `q_j = αp_j - β'z_j - ξ_j`. -/
def aircraftQualityAdjPrice {m : ℕ} (α : ℝ) (β : Fin m → ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ)
    (j : ι) : ℝ :=
  α * p j - ∑ l, β l * z j l - ξ j

/-- Mean utilities with the outside good `none` (`q_0 = 0`) and products `some j` with utility
`-q_j`. -/
def aircraftUtility {m : ℕ} (α : ℝ) (β : Fin m → ℝ) (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) :
    Option ι → ℝ
  | none => 0
  | some j => -aircraftQualityAdjPrice α β z p ξ j

/-- Feenstra (8.33), p. 294, with the outside good included in the denominator: the logit share
of product `i` is `e^{-q_i}/(1 + Σ_{j=1}^N e^{-q_j})`. -/
theorem equation_8_33 [Fintype ι] {m : ℕ} (α : ℝ) (β : Fin m → ℝ) (z : ι → Fin m → ℝ)
    (p ξ : ι → ℝ) (i : ι) :
    logitShare (aircraftUtility α β z p ξ) (some i) =
      exp (-aircraftQualityAdjPrice α β z p ξ i) /
        (1 + ∑ j, exp (-aircraftQualityAdjPrice α β z p ξ j)) := by
  unfold logitShare
  rw [Fintype.sum_option]
  simp [aircraftUtility]

/-- Feenstra (8.34), p. 294: differencing log shares against the outside good,
`ln s_i - ln s_0 = β'z_i - αp_i + ξ_i`. -/
theorem equation_8_34 [Fintype ι] {m : ℕ} (α : ℝ) (β : Fin m → ℝ) (z : ι → Fin m → ℝ)
    (p ξ : ι → ℝ) (i : ι) :
    log (logitShare (aircraftUtility α β z p ξ) (some i)) -
        log (logitShare (aircraftUtility α β z p ξ) none) =
      ∑ l, β l * z i l - α * p i + ξ i := by
  rw [logit_log_share, logit_log_share]
  simp only [aircraftUtility, aircraftQualityAdjPrice]
  ring

/-- Correction to (8.33) as printed: with the denominator summed over the products `j = 1, …, N`
only, the shares already sum to one, so no share is left for an outside good. -/
theorem equation_8_33_printed_sum_one [Fintype ι] [Nonempty ι] (q : ι → ℝ) :
    ∑ j, logitShare (fun k => -q k) j = 1 :=
  logitShare_sum_one _

/-- Correction to (8.33)–(8.34) as printed: with the printed denominator `Σ_{j=1}^N e^{-q_j}`,
taking the outside share to be the remainder `1 - Σ_j s_j` (which is `0`), (8.34)
`ln s_i - ln s_0 = -q_i` fails, for example with two products and `q = 0`. -/
theorem equation_8_34_printed_false :
    ¬ ∀ (q : Fin 2 → ℝ) (i : Fin 2), log (logitShare (fun k => -q k) i) -
        log (1 - ∑ j, logitShare (fun k => -q k) j) = -q i := by
  intro h
  have h0 := h (fun _ => 0) 0
  rw [equation_8_33_printed_sum_one, sub_self, log_zero, sub_zero] at h0
  have hs : logitShare (fun k : Fin 2 => -(fun _ => (0 : ℝ)) k) 0 = 1 / 2 := by
    simp [logitShare]
  rw [hs] at h0
  have : log (1 / 2 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
  simp at h0
  linarith [log_inv (2 : ℝ), this]

/-- Feenstra (8.35), p. 295, from Appendix B (B.19): products are grouped (`grp`), the outside
good `o` is alone in its group with utility `0`, and `ρ_g ∈ [0, 1)`. Then
`ln s_i - ln s_0 = β'z_i - αp_i + ρ_g ln s_{i|g} + ξ_i`. -/
theorem equation_8_35 {Γ : Type*} [Fintype ι] [Fintype Γ] [DecidableEq Γ] {m : ℕ}
    (grp : ι → Γ) {ρ : Γ → ℝ} (hρ : ∀ g, 0 ≤ ρ g ∧ ρ g < 1) (β : Fin m → ℝ) (α : ℝ)
    (z : ι → Fin m → ℝ) (p ξ : ι → ℝ) (u : ι → ℝ) {o : ι} (ho : ∀ k, grp k = grp o → k = o)
    (hu0 : u o = 0) (i : ι) (hu : u i = ∑ l, β l * z i l - α * p i + ξ i) :
    log (nestedLogitShare grp ρ u i) - log (nestedLogitShare grp ρ u o) =
      ∑ l, β l * z i l - α * p i + ρ (grp i) * log (nestedLogitCondShare grp ρ u i) + ξ i :=
  equation_B_19 grp hρ β α z p ξ u ho hu0 i hu

/-- Feenstra p. 295: the Irwin–Pavcnik estimate `ρ = 0.41` satisfies the restriction
`0 ≤ ρ < 1` under which (8.35) is a nested logit. -/
theorem aircraft_rho_estimate_admissible : 0 ≤ (0.41 : ℝ) ∧ (0.41 : ℝ) < 1 := by
  norm_num

/-- The multiproduct firm's profit, Feenstra (8.36), p. 295: `Σ_{i=1}^M [p_i - g_i] s_i H`, with
shares `s_i(p)` (prices of other firms held fixed), marginal costs `g_i` and total demand `H`. -/
def aircraftProfit [Fintype ι] (s : ι → (ι → ℝ) → ℝ) (g : ι → ℝ) (H : ℝ) (p : ι → ℝ) : ℝ :=
  ∑ j, (p j - g j) * s j p * H

/-- Feenstra (8.37), p. 295: if prices `p` maximise (8.36) locally in `p_i`, the shares are
differentiable in `p_i` with `∂s_j/∂p_i = ds_j` and `H > 0`, then
`s_i + Σ_j (p_j - g_j) ∂s_j/∂p_i = 0`. Derived from Tirole's (1.6) with demands `s_j H` and costs
`g_j s_j H`. -/
theorem equation_8_37 [Fintype ι] [DecidableEq ι] {s : ι → (ι → ℝ) → ℝ} {g : ι → ℝ} {H : ℝ}
    {p : ι → ℝ} {i : ι} {ds : ι → ℝ} (hH : 0 < H)
    (hmax : IsLocalMax (fun t => aircraftProfit s g H (Function.update p i t)) (p i))
    (hs : ∀ j, HasDerivAt (fun t => s j (Function.update p i t)) (ds j) (p i)) :
    s i p + ∑ j, (p j - g j) * ds j = 0 := by
  have hprof : (fun t => aircraftProfit s g H (Function.update p i t)) =
      fun t => TIO.Monopoly.multiProfit (fun j q => s j q * H) (fun q => ∑ j, g j * q j)
        (Function.update p i t) := by
    funext t
    unfold aircraftProfit TIO.Monopoly.multiProfit
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hprof] at hmax
  have h := TIO.Monopoly.eq_1_6_separable (D := fun j q => s j q * H)
    (Cs := fun j y => g j * y) (dD := fun j => ds j * H) (MC := g) hmax
    (fun j => (hs j).mul_const H) (fun j => (hasDerivAt_id _).const_mul (g j) |>.congr_deriv
      (by simp))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h2 : (s i p + ((p i - g i) * ds i + ∑ j ∈ univ.erase i, (p j - g j) * ds j)) * H = 0 := by
    rw [add_mul, add_mul, Finset.sum_mul]
    have : ∑ j ∈ univ.erase i, (p j - g j) * ds j * H =
        ∑ j ∈ univ.erase i, (p j - g j) * (ds j * H) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]
    linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

end Feenstra.QuotasSubsidies

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-! # Problems 8.4 and 8.5

Feenstra, Chapter 8, Problems 8.4 and 8.5, p. 298.

**Problem 8.4** (VER prices (8.15)). The firm maximises the Lagrangian (8.11),
`Σ_i [q_i - (g_i + λ)/f_i] d_i(q) + λX̄`, over quality-adjusted prices `q`, with `f_i = f(z_i)` and
`p_i = q_i f_i`.
* `problem_8_4_foc`: the first-order conditions (the analogue of (8.6)),
  `d_i + Σ_j [q_j - (g_j + λ)/f_j] ∂d_j/∂q_i = 0` (from Tirole's (1.6)).
* `problem_8_4`: with symmetric demand derivatives (the CES property used for (8.7)) and a sum of
  elasticities `Σ_j ∂ln d_i/∂ln q_j = -E` that is the same for every `i` (as (8.9) gives for CES),
  `E > 1`, and `µ = E/(E - 1)` (so `(µ - 1)/µ = 1/E`, (8.8)), the prices `p_i = µ(g_i + λ)` of
  (8.15) solve the first-order conditions; and if the derivative matrix is nonsingular they are
  the only solution. `problem_8_4_instance`: the hypotheses hold for a two-product example.

**Problem 8.5** (subsidy war), linear Cournot duopoly `p = α - x - x*`, unit cost `c`,
`A = α - c`, both governments subsidising (`s` home, `s*` foreign).
* `problem_8_5_equilibrium`: given `(s, s*)`, the Cournot equilibrium is
  `x = (A + 2s - s*)/3`, `x* = (A + 2s* - s)/3`, and home welfare (8.28) is
  `(A - s - s*)(A + 2s - s*)/9`.
* `problem_8_5_bestResponse`: each government's best subsidy is `(A - s_other)/4`.
* `problem_8_5`: the Nash equilibrium in subsidies is `s = s* = A/5`; each country's welfare is
  then `2A²/25`, below the free-trade `A²/9`, while third-market output rises from `2A/3` to
  `4A/5` (the importing country gains).
-/

namespace Feenstra.QuotasSubsidies

open Finset

variable {ι : Type*}

/-- Feenstra Problem 8.4, first-order conditions of the VER Lagrangian (8.11) in the
quality-adjusted prices: at a local maximum in `q_i`, with `∂d_j/∂q_i = dd_j`,
`d_i + Σ_j [q_j - (g_j + λ)/f_j] dd_j = 0`. -/
theorem problem_8_4_foc [Fintype ι] [DecidableEq ι] {d : ι → (ι → ℝ) → ℝ} {g f : ι → ℝ}
    {lam : ℝ} {q : ι → ℝ} {i : ι} {dd : ι → ℝ}
    (hmax : IsLocalMax (fun t => ∑ j, (Function.update q i t j - (g j + lam) / f j) *
      d j (Function.update q i t)) (q i))
    (hd : ∀ j, HasDerivAt (fun t => d j (Function.update q i t)) (dd j) (q i)) :
    d i q + ∑ j, (q j - (g j + lam) / f j) * dd j = 0 := by
  have hprof : (fun t => ∑ j, (Function.update q i t j - (g j + lam) / f j) *
      d j (Function.update q i t)) = fun t => TIO.Monopoly.multiProfit d
        (fun y => ∑ j, (g j + lam) / f j * y j) (Function.update q i t) := by
    funext t
    unfold TIO.Monopoly.multiProfit
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hprof] at hmax
  have h := TIO.Monopoly.eq_1_6_separable (D := d) (Cs := fun j y => (g j + lam) / f j * y)
    (dD := dd) (MC := fun j => (g j + lam) / f j) hmax hd
    (fun j => ((hasDerivAt_id _).const_mul _).congr_deriv (by simp))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  linarith

/-- **Feenstra Problem 8.4**, p. 298: the VER prices (8.15). Let `Dq i j = ∂d_i/∂q_j` be
symmetric, let the sum of elasticities be `Σ_j (∂d_i/∂q_j) q_j = -E d_i` for every product `i`,
with `E > 1`, `f_j > 0`, and `µ = E/(E - 1)`. Then `(µ - 1)/µ = 1/E` ((8.8)), and the prices
`p_j = q_j f_j = µ(g_j + λ)` satisfy the first-order conditions
`d_i + Σ_j [q_j - (g_j + λ)/f_j] ∂d_j/∂q_i = 0`. Conversely, if `Dq` is nonsingular, every
solution of the first-order conditions has `p_j = µ(g_j + λ)`. -/
theorem problem_8_4 [Fintype ι] {d q g f : ι → ℝ} {Dq : ι → ι → ℝ} {lam E : ℝ}
    (hsym : ∀ i j, Dq i j = Dq j i) (hE1 : 1 < E) (hf : ∀ j, 0 < f j)
    (hE : ∀ i, ∑ j, Dq i j * q j = -E * d i) :
    (E / (E - 1) - 1) / (E / (E - 1)) = 1 / E ∧
      ((∀ j, q j * f j = E / (E - 1) * (g j + lam)) →
        ∀ i, d i + ∑ j, (q j - (g j + lam) / f j) * Dq j i = 0) ∧
      ((∀ v : ι → ℝ, (∀ i, ∑ j, Dq i j * v j = 0) → v = 0) →
        (∀ i, d i + ∑ j, (q j - (g j + lam) / f j) * Dq j i = 0) →
        ∀ j, q j * f j = E / (E - 1) * (g j + lam)) := by
  have hE0 : 0 < E := by linarith
  have hE1' : E - 1 ≠ 0 := by linarith
  refine ⟨by field_simp; ring, fun hp i => ?_, fun hinj hfoc j => ?_⟩
  · have hc : ∀ j, q j - (g j + lam) / f j = q j / E := by
      intro j
      have hfj := (hf j).ne'
      have hpj := hp j
      field_simp
      field_simp at hpj
      linarith
    have : ∑ j, (q j - (g j + lam) / f j) * Dq j i = (∑ j, Dq i j * q j) / E := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by rw [hc j, hsym i j]; ring)
    rw [this, hE i]
    field_simp
    ring
  · set v : ι → ℝ := fun j => (q j - (g j + lam) / f j) - q j / E with hv
    have h0 : ∀ i, ∑ j, Dq i j * v j = 0 := by
      intro i
      have e : ∑ j, Dq i j * v j =
          ∑ j, (q j - (g j + lam) / f j) * Dq j i - (∑ j, Dq i j * q j) / E := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun k _ => by rw [hv, hsym i k]; ring)
      rw [e, hE i]
      have := hfoc i
      field_simp
      linarith
    have hvj : v j = 0 := congrFun (hinj v h0) j
    simp only [hv] at hvj
    have hfj := (hf j).ne'
    field_simp at hvj
    field_simp
    linarith

/-- Problem 8.4, an instance of the hypotheses: two products with `q = (1, 1)`, `d = (1, 1)`,
symmetric derivatives `∂d_i/∂q_j = -3` (own) and `1` (cross), so the elasticity sum is
`-E = -2`; the derivative matrix is nonsingular (determinant 8). -/
theorem problem_8_4_instance :
    let Dq : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then -3 else 1
    (∀ i j, Dq i j = Dq j i) ∧ (∀ i, ∑ j, Dq i j * (fun _ => (1 : ℝ)) j = -2 * 1) ∧
      ∀ v : Fin 2 → ℝ, (∀ i, ∑ j, Dq i j * v j = 0) → v = 0 := by
  intro Dq
  refine ⟨fun i j => ?_, fun i => ?_, fun v hv => ?_⟩
  · simp only [Dq]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · fin_cases i <;> simp [Dq, Fin.sum_univ_two] <;> norm_num
  · have h0 := hv 0
    have h1 := hv 1
    simp [Dq, Fin.sum_univ_two] at h0 h1
    funext k
    fin_cases k
    · simp
      linarith
    · simp
      linarith

/-- Feenstra Problem 8.5, the quantity stage: with subsidies `s` (home) and `s*` (foreign) and
`A = α - c`, `x = (A + 2s - s*)/3` is a best response of the home firm to
`x* = (A + 2s* - s)/3` and vice versa; home welfare (8.28) at this equilibrium is
`(A - s - s*)(A + 2s - s*)/9`. -/
theorem problem_8_5_equilibrium (α c s ss : ℝ) :
    (∀ y, thirdMarketCournotProfit (thirdMarketCournotLinP α) (fun q => c * q) s y
        ((α - c + 2 * ss - s) / 3) ≤
      thirdMarketCournotProfit (thirdMarketCournotLinP α) (fun q => c * q) s
        ((α - c + 2 * s - ss) / 3) ((α - c + 2 * ss - s) / 3)) ∧
      (∀ y, thirdMarketCournotProfit (fun xs x => thirdMarketCournotLinP α x xs)
          (fun q => c * q) ss y ((α - c + 2 * s - ss) / 3) ≤
        thirdMarketCournotProfit (fun xs x => thirdMarketCournotLinP α x xs) (fun q => c * q) ss
          ((α - c + 2 * ss - s) / 3) ((α - c + 2 * s - ss) / 3)) ∧
      thirdMarketCournotWelfare (thirdMarketCournotLinP α) (fun q => c * q) s
          ((α - c + 2 * s - ss) / 3) ((α - c + 2 * ss - s) / 3) =
        (α - c - s - ss) * (α - c + 2 * s - ss) / 9 := by
  unfold thirdMarketCournotWelfare thirdMarketCournotProfit thirdMarketCournotLinP
  refine ⟨fun y => ?_, fun y => ?_, by ring⟩
  · nlinarith [sq_nonneg (y - (α - c + 2 * s - ss) / 3)]
  · nlinarith [sq_nonneg (y - (α - c + 2 * ss - s) / 3)]

/-- Feenstra Problem 8.5, the subsidy stage: against a foreign subsidy `s*`, the home
government's welfare `(A - s - s*)(A + 2s - s*)/9` is maximised by `s = (A - s*)/4`. -/
theorem problem_8_5_bestResponse (A ss s : ℝ) :
    (A - s - ss) * (A + 2 * s - ss) / 9 ≤
      (A - (A - ss) / 4 - ss) * (A + 2 * ((A - ss) / 4) - ss) / 9 := by
  nlinarith [sq_nonneg (s - (A - ss) / 4)]

/-- **Feenstra Problem 8.5**, p. 298, the subsidy war: `s = s* = A/5` is a Nash equilibrium in
subsidies (each is a best response to the other); at it each country's welfare is `2A²/25`,
below its free-trade welfare `A²/9` when `A ≠ 0`, and total sales to the third market rise from
the free-trade `2A/3` to `4A/5`, so the importing country gains. -/
theorem problem_8_5 {A : ℝ} (hA : 0 < A) :
    (∀ s, (A - s - A / 5) * (A + 2 * s - A / 5) / 9 ≤
      (A - A / 5 - A / 5) * (A + 2 * (A / 5) - A / 5) / 9) ∧
      (A - A / 5 - A / 5) * (A + 2 * (A / 5) - A / 5) / 9 = 2 * A ^ 2 / 25 ∧
      2 * A ^ 2 / 25 < (A - 0 - 0) * (A + 2 * 0 - 0) / 9 ∧
      (A + 2 * 0 - 0) / 3 + (A + 2 * 0 - 0) / 3 <
        (A + 2 * (A / 5) - A / 5) / 3 + (A + 2 * (A / 5) - A / 5) / 3 ∧
      (A + 2 * (A / 5) - A / 5) / 3 + (A + 2 * (A / 5) - A / 5) / 3 = 4 * A / 5 := by
  refine ⟨fun s => ?_, by ring, by nlinarith, by linarith, by ring⟩
  have := problem_8_5_bestResponse A (A / 5) s
  have e : (A - A / 5) / 4 = A / 5 := by ring
  rw [e] at this
  exact this

end Feenstra.QuotasSubsidies

set_option linter.style.longLine false
#print axioms Feenstra.QuotasSubsidies.quotaImportDemand
#print axioms Feenstra.QuotasSubsidies.quotaPrice_unique
#print axioms Feenstra.QuotasSubsidies.quota_binding_iff
#print axioms Feenstra.QuotasSubsidies.tariffQuotaEquivalence
#print axioms Feenstra.QuotasSubsidies.tariffQuotaEquivalence_converse
#print axioms Feenstra.QuotasSubsidies.quotaConsumerLoss
#print axioms Feenstra.QuotasSubsidies.quotaProducerGain
#print axioms Feenstra.QuotasSubsidies.quotaRent
#print axioms Feenstra.QuotasSubsidies.quotaAreaB
#print axioms Feenstra.QuotasSubsidies.quotaAreaD
#print axioms Feenstra.QuotasSubsidies.quotaDeadweight
#print axioms Feenstra.QuotasSubsidies.quotaDeadweight_eq_add
#print axioms Feenstra.QuotasSubsidies.quotaDeadweight_eq
#print axioms Feenstra.QuotasSubsidies.quotaAreaB_nonneg
#print axioms Feenstra.QuotasSubsidies.quotaAreaD_nonneg
#print axioms Feenstra.QuotasSubsidies.quotaDeadweight_nonneg
#print axioms Feenstra.QuotasSubsidies.quotaWelfareChange
#print axioms Feenstra.QuotasSubsidies.tariffWelfareChange
#print axioms Feenstra.QuotasSubsidies.quotaWelfare_homeLicences
#print axioms Feenstra.QuotasSubsidies.quotaWelfare_rentSeeking
#print axioms Feenstra.QuotasSubsidies.quotaWelfare_auction
#print axioms Feenstra.QuotasSubsidies.quotaWelfare_VER
#print axioms Feenstra.QuotasSubsidies.quotaWelfare_tariff_eq
#print axioms Feenstra.QuotasSubsidies.quotaWelfare_VER_minus_tariff
#print axioms Feenstra.QuotasSubsidies.quotaLinear_areas
#print axioms Feenstra.QuotasSubsidies.largeCountryTariffEqm
#print axioms Feenstra.QuotasSubsidies.largeCountry_tariffQuotaEquivalence
#print axioms Feenstra.QuotasSubsidies.largeCountry_rents
#print axioms Feenstra.QuotasSubsidies.quotaForeignDeadweight
#print axioms Feenstra.QuotasSubsidies.quotaForeignDeadweight_nonneg
#print axioms Feenstra.QuotasSubsidies.equivalentTariff_printed_false
#print axioms Feenstra.QuotasSubsidies.equivalentTariff_instance
#print axioms Feenstra.QuotasSubsidies.bhagwati_mr_below
#print axioms Feenstra.QuotasSubsidies.bhagwati_quota_price
#print axioms Feenstra.QuotasSubsidies.bhagwati_example_output_falls
#print axioms Feenstra.QuotasSubsidies.bhagwati_example_output_rises
#print axioms Feenstra.QuotasSubsidies.verForeignDemand
#print axioms Feenstra.QuotasSubsidies.verHomeDemand
#print axioms Feenstra.QuotasSubsidies.verForeignProfit
#print axioms Feenstra.QuotasSubsidies.verHomeProfit
#print axioms Feenstra.QuotasSubsidies.harris_bertrand_eqm
#print axioms Feenstra.QuotasSubsidies.harris_reaction_elasticity
#print axioms Feenstra.QuotasSubsidies.verForeignReaction
#print axioms Feenstra.QuotasSubsidies.verForeignReaction_isBest
#print axioms Feenstra.QuotasSubsidies.harris_leader_weak_gain
#print axioms Feenstra.QuotasSubsidies.harris_ver_stackelberg
#print axioms Feenstra.QuotasSubsidies.qualityUtility
#print axioms Feenstra.QuotasSubsidies.qualityCESUtility
#print axioms Feenstra.QuotasSubsidies.qualityAdjustedPrice
#print axioms Feenstra.QuotasSubsidies.qualityEffective
#print axioms Feenstra.QuotasSubsidies.quality_expenditure_eq
#print axioms Feenstra.QuotasSubsidies.equation_8_3
#print axioms Feenstra.QuotasSubsidies.equation_8_3_argmax
#print axioms Feenstra.QuotasSubsidies.qualityProfitP
#print axioms Feenstra.QuotasSubsidies.qualityProfitQ
#print axioms Feenstra.QuotasSubsidies.equation_8_4
#print axioms Feenstra.QuotasSubsidies.equation_8_4_argmax
#print axioms Feenstra.QuotasSubsidies.quality_characteristics_min
#print axioms Feenstra.QuotasSubsidies.equation_8_5_min
#print axioms Feenstra.QuotasSubsidies.equation_8_5
#print axioms Feenstra.QuotasSubsidies.equation_8_6
#print axioms Feenstra.QuotasSubsidies.equation_8_7
#print axioms Feenstra.QuotasSubsidies.quality_costPriceRatio
#print axioms Feenstra.QuotasSubsidies.quality_lerner
#print axioms Feenstra.QuotasSubsidies.equation_8_8
#print axioms Feenstra.QuotasSubsidies.cesPriceSum
#print axioms Feenstra.QuotasSubsidies.cesDemand
#print axioms Feenstra.QuotasSubsidies.cesPriceSum_pos
#print axioms Feenstra.QuotasSubsidies.cesDemand_eq_book
#print axioms Feenstra.QuotasSubsidies.cesDemand_budget
#print axioms Feenstra.QuotasSubsidies.ces_rpow_tangent
#print axioms Feenstra.QuotasSubsidies.problem_8_3_a
#print axioms Feenstra.QuotasSubsidies.ces_weight_hasDerivAt
#print axioms Feenstra.QuotasSubsidies.ces_priceSum_hasDerivAt
#print axioms Feenstra.QuotasSubsidies.ces_deriv
#print axioms Feenstra.QuotasSubsidies.problem_8_3_b
#print axioms Feenstra.QuotasSubsidies.equation_8_9
#print axioms Feenstra.QuotasSubsidies.problem_8_3_c
#print axioms Feenstra.QuotasSubsidies.problem_8_3_c_printed_false
#print axioms Feenstra.QuotasSubsidies.ces_markup_exists
#print axioms Feenstra.QuotasSubsidies.ces_markup_mono
#print axioms Feenstra.QuotasSubsidies.ces_markup_foc
#print axioms Feenstra.QuotasSubsidies.equation_8_10
#print axioms Feenstra.QuotasSubsidies.verExports
#print axioms Feenstra.QuotasSubsidies.equation_8_11
#print axioms Feenstra.QuotasSubsidies.equation_8_12_min
#print axioms Feenstra.QuotasSubsidies.equation_8_12
#print axioms Feenstra.QuotasSubsidies.equation_8_13
#print axioms Feenstra.QuotasSubsidies.equation_8_14
#print axioms Feenstra.QuotasSubsidies.equation_8_14_needs_gradient
#print axioms Feenstra.QuotasSubsidies.equation_8_4_prime
#print axioms Feenstra.QuotasSubsidies.equation_8_4_prime_min
#print axioms Feenstra.QuotasSubsidies.equation_8_15
#print axioms Feenstra.QuotasSubsidies.ver_priceRatio_falls
#print axioms Feenstra.QuotasSubsidies.ver_washingtonApples
#print axioms Feenstra.QuotasSubsidies.ver_adValorem_relative_unchanged
#print axioms Feenstra.QuotasSubsidies.ver_envelope
#print axioms Feenstra.QuotasSubsidies.equation_8_16
#print axioms Feenstra.QuotasSubsidies.equation_8_16_smallest_for_highest
#print axioms Feenstra.QuotasSubsidies.hedonicCost
#print axioms Feenstra.QuotasSubsidies.equation_8_17
#print axioms Feenstra.QuotasSubsidies.equation_8_18
#print axioms Feenstra.QuotasSubsidies.hedonicError
#print axioms Feenstra.QuotasSubsidies.equation_8_19
#print axioms Feenstra.QuotasSubsidies.equation_8_20
#print axioms Feenstra.QuotasSubsidies.equation_8_21
#print axioms Feenstra.QuotasSubsidies.hedonic_fn17_variance
#print axioms Feenstra.QuotasSubsidies.hedonic_width_coefficient
#print axioms Feenstra.QuotasSubsidies.hedonic_horsepower_coefficient
#print axioms Feenstra.QuotasSubsidies.hedonic_table_8_3
#print axioms Feenstra.QuotasSubsidies.hedonic_table_8_2
#print axioms Feenstra.QuotasSubsidies.table_8_2_footnote_b_printed_false
#print axioms Feenstra.QuotasSubsidies.hedonic_fn19_passThrough
#print axioms Feenstra.QuotasSubsidies.verCournotForeignProfit
#print axioms Feenstra.QuotasSubsidies.verCournotHomeProfit
#print axioms Feenstra.QuotasSubsidies.verCournotIsNash
#print axioms Feenstra.QuotasSubsidies.problem_8_1_freeTrade
#print axioms Feenstra.QuotasSubsidies.verCournot_nash_iff
#print axioms Feenstra.QuotasSubsidies.problem_8_1_a
#print axioms Feenstra.QuotasSubsidies.problem_8_1_b
#print axioms Feenstra.QuotasSubsidies.problem_8_2_profit_falls
#print axioms Feenstra.QuotasSubsidies.problem_8_2_profit_rises
#print axioms Feenstra.QuotasSubsidies.exportSubsidyAreaA
#print axioms Feenstra.QuotasSubsidies.exportSubsidyAreaB
#print axioms Feenstra.QuotasSubsidies.exportSubsidyAreaC
#print axioms Feenstra.QuotasSubsidies.exportSubsidyAreaD
#print axioms Feenstra.QuotasSubsidies.exportSubsidyAreaE
#print axioms Feenstra.QuotasSubsidies.exportSubsidyWelfareChange
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_areas
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_small_welfare
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_areaB_nonneg
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_areaD_nonneg
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_small_loss
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_deadweight_triangle
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_large_price
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_large_welfare
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_large_loss
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_linear_areas
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_feenstra1986
#print axioms Feenstra.QuotasSubsidies.exportSubsidy_feenstra1986_instance
#print axioms Feenstra.QuotasSubsidies.equation_8_23
#print axioms Feenstra.QuotasSubsidies.itohKiyono_direct_effect
#print axioms Feenstra.QuotasSubsidies.itohKiyono_afterTax_relWage
#print axioms Feenstra.QuotasSubsidies.itohKiyono_afterTax_strictAnti
#print axioms Feenstra.QuotasSubsidies.itohKiyono_uniform_lowers_afterTax
#print axioms Feenstra.QuotasSubsidies.itohKiyonoMinSubsidy
#print axioms Feenstra.QuotasSubsidies.itohKiyono_noSubsidy_below
#print axioms Feenstra.QuotasSubsidies.itohKiyono_gap
#print axioms Feenstra.QuotasSubsidies.itohKiyono_targeted_price_gain
#print axioms Feenstra.QuotasSubsidies.itohKiyono_targeted_cost_secondOrder
#print axioms Feenstra.QuotasSubsidies.itohKiyono_linear_instance
#print axioms Feenstra.QuotasSubsidies.thirdMarket_local_increase
#print axioms Feenstra.QuotasSubsidies.thirdMarket_local_decrease
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournotProfit
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournotWelfare
#print axioms Feenstra.QuotasSubsidies.equation_8_25_8_27
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournot_dx_ds
#print axioms Feenstra.QuotasSubsidies.thirdMarket_clm_apply
#print axioms Feenstra.QuotasSubsidies.thirdMarket_path_hasDerivAt
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournot_equilibrium_dx_ds
#print axioms Feenstra.QuotasSubsidies.equation_8_28
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournot_welfare_hasDerivAt
#print axioms Feenstra.QuotasSubsidies.branderSpencer_cournot
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournot_optimalSubsidy_iff_stackelberg
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournot_tangency
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournotLinP
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournotLin_nash
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournotLin_welfare
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournotLin_optimal
#print axioms Feenstra.QuotasSubsidies.thirdMarketCournotLin_stackelberg
#print axioms Feenstra.QuotasSubsidies.branderSpencer_cournot_instance
#print axioms Feenstra.QuotasSubsidies.thirdMarketBertrandProfit
#print axioms Feenstra.QuotasSubsidies.thirdMarketBertrandWelfare
#print axioms Feenstra.QuotasSubsidies.equation_8_30
#print axioms Feenstra.QuotasSubsidies.equation_8_31
#print axioms Feenstra.QuotasSubsidies.equation_8_32
#print axioms Feenstra.QuotasSubsidies.thirdMarketBertrand_stability_of_elasticities
#print axioms Feenstra.QuotasSubsidies.thirdMarketBertrand_equilibrium_dp_ds
#print axioms Feenstra.QuotasSubsidies.eatonGrossman_bertrand
#print axioms Feenstra.QuotasSubsidies.branderSpencerEatonGrossman
#print axioms Feenstra.QuotasSubsidies.thirdMarketBertrandLinX
#print axioms Feenstra.QuotasSubsidies.eatonGrossman_bertrand_instance
#print axioms Feenstra.QuotasSubsidies.aircraftQualityAdjPrice
#print axioms Feenstra.QuotasSubsidies.aircraftUtility
#print axioms Feenstra.QuotasSubsidies.equation_8_33
#print axioms Feenstra.QuotasSubsidies.equation_8_34
#print axioms Feenstra.QuotasSubsidies.equation_8_33_printed_sum_one
#print axioms Feenstra.QuotasSubsidies.equation_8_34_printed_false
#print axioms Feenstra.QuotasSubsidies.equation_8_35
#print axioms Feenstra.QuotasSubsidies.aircraft_rho_estimate_admissible
#print axioms Feenstra.QuotasSubsidies.aircraftProfit
#print axioms Feenstra.QuotasSubsidies.equation_8_37
#print axioms Feenstra.QuotasSubsidies.problem_8_4_foc
#print axioms Feenstra.QuotasSubsidies.problem_8_4
#print axioms Feenstra.QuotasSubsidies.problem_8_4_instance
#print axioms Feenstra.QuotasSubsidies.problem_8_5_equilibrium
#print axioms Feenstra.QuotasSubsidies.problem_8_5_bestResponse
#print axioms Feenstra.QuotasSubsidies.problem_8_5
