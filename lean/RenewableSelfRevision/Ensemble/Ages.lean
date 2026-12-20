import RenewableSelfRevision.Ensemble.Selection
import RenewableSelfRevision.Ensemble.Trace

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Size RenewableSelfRevision.Ensemble.Profiles
noncomputable section
namespace RenewableSelfRevision.Ensemble.Machine

variable {S : Type*} [Fintype S] [DecidableEq S]
    {b u q l D : ℝ} (T : Machine S b u q l D)

def normal (P : ℕ → ℕ → ℝ) (M n : ℕ) :=
  P M n / ((1+(n:ℝ))^T.degree * ideal b u T.root^n)

/-- A family may use a primer or larger initial stock. The upper
allows even irreversible exit at each age followed by passive service.
Both constants can include additional opening or terminal assays. -/
structure Eligible (m : ℕ) (P : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ M n, 0 ≤ P M n
  hi : ∃ U > (0:ℝ), ∀ M n, ∃ h ≤ M, P M n ≤
    U*(T.unrestricted M h n + Supply.exits b (T.unrestricted M h) n)
  lo : ∃ L > (0:ℝ), ∀ M n, 1 ≤ M → 2*m*M ≤ n →
    ∃ h ≥ 1, h ≤ M ∧ L*T.funded M h n (n/m) ≤ P M n

theorem span (hl : 2/3 < l) (hd : demand b u T.root ≤ q) :
    ∃ m : ℕ, 0 < m ∧ ∀ P, T.Eligible m P →
      Span (T.normal P) (primed b u q T.root) (top b u q T.root) := by
  obtain ⟨m,M₀,n₀,c,C,hm,hM₀,hc,hC,h⟩ := T.band hl hd
  refine ⟨m,hm,fun P hp => ?_⟩
  obtain ⟨U,hU,hu⟩ := hp.hi
  obtain ⟨L,hL,hw⟩ := hp.lo
  have hr := T.inlet.pos
  refine ⟨fun M n => div_nonneg (hp.nn M n) (by positivity),
    ⟨U*C,mul_pos hU hC,fun M n => ?_⟩,
    ⟨L*c,mul_pos hL hc,2*m,M₀,n₀,fun M n hM hn ht => ?_⟩⟩
  · obtain ⟨i,hi,he⟩ := hu M n
    have hh := he.trans (mul_le_mul_of_nonneg_left (h M i n hi).2 hU.le)
    rw [normal,div_le_iff₀ (by positivity),Profiles.top]
    exact hh.trans_eq (by field_simp)
  obtain ⟨i,hi,hi',he⟩ := hw M n (hM₀.trans hM) ht
  have hh := (mul_le_mul_of_nonneg_left
    ((h M i n hi').1 hM hn hi) hL.le).trans he
  refine (mul_le_mul_of_nonneg_left (min_le_right ..) (mul_pos hL hc).le).trans ?_
  have h' := (mul_le_mul_of_nonneg_left
    (safe_mono T.inlet (le_refl M) hi n) (by positivity : 0 ≤ c*(1+(n:ℝ))^T.degree))
  have hs := (mul_le_mul_of_nonneg_left h' hL.le).trans hh
  rw [mul_left_comm (L*c)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [normal,le_div_iff₀ (by positivity)]
  exact (le_of_eq (by field_simp)).trans hs

theorem population (hl : 2/3 < l) (hd : demand b u T.root ≤ q) :
    ∃ m : ℕ, 0 < m ∧ ∀ P, T.Eligible m P →
      ∀ {p κ γ}, Formation p κ γ →
        (q = demand b u T.root → Size.Result p (T.normal P)
          (criticalSize κ γ (cost q)) γ ((1+γ/2)*κ)) ∧
        (demand b u T.root < q → Size.Result p (T.normal P)
          (surplusSize (Profiles.exponent (demand b u T.root) q)) γ κ) := by
  obtain ⟨m,hm,h⟩ := T.span hl hd
  refine ⟨m,hm,fun P hp p κ γ hf => ⟨fun he => ?_,fun he => ?_⟩⟩
  · exact (h P hp).critical hf (balanced T.inlet he (primed_stream T.inlet))
      (balanced T.inlet he (upper_stream T.inlet))
  exact (h P hp).surplus hf (drifting T.inlet he (primed_stream T.inlet))
    (drifting T.inlet he (upper_stream T.inlet))

theorem prepaid (h : ℕ → ℕ) (hc : ∀ M, h M ≤ M) (hi : ∀ M, 1 ≤ M → 1 ≤ h M) (m : ℕ) :
    T.Eligible m (fun M n => T.unrestricted M (h M) n) ∧
    T.Eligible m (fun M n => T.funded M (h M) n (n/m)) := by
  have he (M n) := T.subset M (h M) n (n/m)
  have hn (M n) := (he M n).1.trans (he M n).2.1
  have hu (M n) : T.unrestricted M (h M) n ≤
      1*(T.unrestricted M (h M) n + Supply.exits b (T.unrestricted M (h M)) n) := by
    rw [one_mul]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ =>
      mul_nonneg (hn M _) (pow_pos T.hb j).le)
  exact ⟨⟨hn,⟨1,one_pos,fun M n => ⟨_,hc M,hu M n⟩⟩,
    ⟨1,one_pos,fun M n hM _ => ⟨_,hi M hM,hc M,(one_mul _).le.trans (he M n).2.1⟩⟩⟩,
    ⟨fun M n => (he M n).1,⟨1,one_pos,fun M n => ⟨_,hc M,(he M n).2.1.trans (hu M n)⟩⟩,
    ⟨1,one_pos,fun M _ hM _ => ⟨_,hi M hM,hc M,(one_mul _).le⟩⟩⟩⟩

end RenewableSelfRevision.Ensemble.Machine
