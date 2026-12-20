import RenewableSelfRevision.Certificates.Integer

/-! Plug the checked integer constants into the finite physical event bounds. -/
noncomputable section
namespace RenewableSelfRevision.Certificates
open RenewableSelfRevision.Triangle Real
namespace Entry

variable {b t z : ℕ} {ε : ℝ} (X : Entry b z)

def low := (X.lo:ℝ) / X.d
def high := (X.hi:ℝ) / X.d
def scaleA := (X.orig:ℝ) / X.least
def scaleB := (X.orig:ℝ)^2 / X.norm

def lbA := max 0 (-log X.high - (log X.scaleA + correction (budget b t ε) t) / (t:ℝ))
def ubA := -log X.low - log X.scaleB / (t:ℝ)
def lbB := max 0 (-log X.high - log X.scaleA / (t:ℝ))
def ubB := -log X.low + (log ((t:ℝ)/2 + 1) - 2*log X.scaleB) / (t:ℝ)

theorem measured_A (P : Entry b 0) (h : P.checks) (he : 0 ≤ ε)
    (even : ∃ m : ℕ, t = m+m) (hm : 0 < budget b t ε) (ht : budget b t ε < t) :
    0 < mass (measured b false ε t) t ∧
    P.lbA (t:=t) (ε:=ε) ≤ physicalCost b false ε t ∧
    physicalCost b false ε t ≤ P.ubA (t:=t) := by
  have claim (q : ℝ) (Y : Cert b q) (e : q = 0) (hu : 1/2 ≤ Y.u) :
      0 < mass (measured b false ε t) t ∧
      max 0 (-log Y.u - (log Y.A + correction (budget b t ε) t) / (t:ℝ)) ≤
      physicalCost b false ε t ∧
      physicalCost b false ε t ≤ -log Y.l - log Y.B / (t:ℝ) := by
    subst q
    exact physical_A Y hu he even hm ht
  have c := claim _ (P.cert h) Nat.cast_zero (P.half h)
  rw [P.as_alpha h,P.as_beta h] at c
  exact c

theorem measured_B (Q : Entry b 1) (h : Q.checks) (he : 0 ≤ ε)
    (four : ∃ k : ℕ, t = (k+k)+(k+k)) (ht : 0 < t) :
    0 < mass (measured b true ε t) t ∧
    Q.lbB (t:=t) ≤ physicalCost b true ε t ∧
    physicalCost b true ε t ≤ Q.ubB (t:=t) := by
  have claim (q : ℝ) (Y : Cert b q) (e : q = 1) :
      0 < mass (measured b true ε t) t ∧
      max 0 (-log Y.u - log Y.A / (t:ℝ)) ≤ physicalCost b true ε t ∧
      physicalCost b true ε t ≤
      -log Y.l + (log ((t:ℝ)/2 + 1) - 2*log Y.B) / (t:ℝ) := by
    subst q
    exact physical_B Y he four ht
  have c := claim _ (Q.cert h) Nat.cast_one
  rw [Q.as_alpha h,Q.as_beta h] at c
  exact c

theorem physical_ratio (P : Entry b 0) (Q : Entry b 1) (hp : P.checks) (hq : Q.checks)
    (he : 0 ≤ ε) (four : ∃ k : ℕ, t = (k+k)+(k+k))
    (hm : 0 < budget b t ε) (ht : budget b t ε < t)
    (hd : 0 < Q.lbB (t:=t)) :
    0 < mass (measured b false ε t) t ∧
    0 < mass (measured b true ε t) t ∧ 0 < physicalCost b true ε t ∧
    P.lbA (t:=t) (ε:=ε) / Q.ubB (t:=t) ≤
      physicalCost b false ε t / physicalCost b true ε t ∧
    physicalCost b false ε t / physicalCost b true ε t ≤
      P.ubA (t:=t) / Q.lbB (t:=t) := by
  have even : ∃ m : ℕ, t = m+m := by obtain ⟨k,e⟩ := four; exact ⟨k+k,e⟩
  obtain ⟨a,la,ua⟩ := measured_A P hp he even hm ht
  obtain ⟨c,lc,uc⟩ := measured_B Q hq he four (hm.trans ht)
  exact ⟨a,c,hd.trans_le lc,quotient_bounds (le_max_left _ _) la ua hd lc uc⟩

end Entry
end RenewableSelfRevision.Certificates
