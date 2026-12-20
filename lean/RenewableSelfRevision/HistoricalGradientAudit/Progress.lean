import RenewableSelfRevision.HistoricalGradientAudit.Transition

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open Real Set RenewableSelfRevision.Learning
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A P : E →L[ℝ] E} {f : E → ℝ} {x g u : E} {L α t η : ℝ}

def LocalLoss (f : E → ℝ) (x g : E) (L : ℝ) (u : E) :=
  ∃ J : ℝ → E →L[ℝ] ℝ, (∀ v, J 0 v = ⟪g,v⟫) ∧
    (∀ s ∈ Icc (0:ℝ) 1, HasFDerivAt f (J s) (x+s • u)) ∧
    (∀ s ∈ Icc (0:ℝ) 1, ‖J s-J 0‖ ≤ L*‖s • u‖)

theorem LocalLoss.control (h : LocalLoss f x g L u) : lossControl f x g L u := by
  obtain ⟨J,hg,hd,hl⟩ := h
  have he := HistoricalFormation.smooth hd hl
  rw [hg] at he
  exact he

theorem progress (hA : Projector A) (hP : Projector P) (hPA : ∀ x, P (A x) = P x)
    (hα : 0 < α) (hL : α*L ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hη : η ≤ t) (hD : 0 < f x-f (x+(-α) • A g)) (hp : P g ≠ 0)
    (hc : LocalLoss f x g L ((-α) • A g))
    (hv : LocalLoss f x g L (t • P ((-α) • A g))) :
    η * fraction A P g / 3 ≤
    (f x-f (x+t • P ((-α) • A g))) / (f x-f (x+(-α) • A g)) := by
  have h := persistent_gain hA hP hPA hα hL ht hη hD hp hc.control hv.control
  exact h.2.2.trans (h.2.1.trans h.1)

theorem progressCharged {e H s : ℝ} (hA : Projector A) (hP : Projector P)
    (hPA : ∀ x, P (A x) = P x) (hα : 0 < α) (hL : α*L ∈ Icc (0:ℝ) 1)
    (hH : 0 ≤ H) (hη : η ∈ Icc (0:ℝ) 1)
    (hD : 0 < f x-f (x+(-α) • A g)) (hp : P g ≠ 0)
    (hc : LocalLoss f x g L ((-α) • A g))
    (hv : ∀ t ∈ Icc (0:ℝ) 1, LocalLoss f x g L (t • P ((-α) • A g))) :
    ∃ t ∈ Icc (0:ℝ) 1, η ≤ t ∧ charge e H (t*s) ≤ η*charge e H s ∧
      η * fraction A P g / 3 ≤
      (f x-f (x+t • P ((-α) • A g))) / (f x-f (x+(-α) • A g)) := by
  obtain ⟨a,ha,hh⟩ := normalized_charge (e:=e) (s:=s) hH hη
  exact ⟨a,hh.1.1,ha,hh.1.2,progress hA hP hPA hα hL hh.1.1 ha hD hp hc (hv a hh.1.1)⟩

theorem reset {X Θ : Type*} (base : X → E) (branch : Θ → X → E) (a b : Θ) :
    (fun x => base x + (0:ℝ) • branch a x) = (fun x => base x + (0:ℝ) • branch b x) := by
  simp

theorem pooling :
    ∀ x : ℝ, max |x-0| |x-1| ≥ 1/2 ∧ ((x-(0+1)/2)=0 ↔ x=1/2) := by
  intro x
  constructor
  · rcases le_total x (1/2) with h|h
    · exact le_max_of_le_right (by rw [le_abs]; right; linarith)
    exact le_max_of_le_left (by rw [le_abs]; left; linarith)
  simp [sub_eq_zero]

theorem expectationOnly :
    ∃ a b c : ℝ, 0 < c ∧ c < (a+b)/2 ∧ min a b < 0 ∧
      (min a b + min b a)/2 < c :=
  ⟨4,-1,1,by norm_num⟩

theorem observationalChoice :
    (∀ x : Bool, ∃ action : Bool, action = x) ∧
      ¬∃ common : Bool, ∀ x : Bool, common = x := by
  refine ⟨fun x => ⟨x,rfl⟩,?_⟩
  rintro ⟨a,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

end RenewableSelfRevision.HistoricalGradientAudit
