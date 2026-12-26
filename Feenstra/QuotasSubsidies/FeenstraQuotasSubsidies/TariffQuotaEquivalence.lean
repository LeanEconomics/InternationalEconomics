/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib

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
