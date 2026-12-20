import RenewableSelfRevision.Latches.Tank
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning

open NormedSpace
variable {S : Type*} [Fintype S] {Q : Gen S} {A : Set S} {x : S}

def zeroOn (A : Set S) (v : S → ℝ) := ∀ j ∈ A, v j = 0
def closed (Q : Gen S) (A : Set S) := ∀ v, zeroOn A v → zeroOn A (Q v)

theorem maps (hc : closed Q A) {v : S → ℝ} (hv : zeroOn A v) (t : ℝ) :
    zeroOn A (exp ℝ (t • Q) v) := by
  have hh (n : ℕ) : zeroOn A (((t • Q)^n) v) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      intro j hj
      rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
        Pi.smul_apply,hc _ ih j hj,smul_zero]
  intro j hj
  let L : Gen S →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ (S → ℝ) v)
  have he := (exp_series_hasSum_exp' (𝕂:=ℝ) (t • Q)).mapL L
  have hw (n : ℕ) : L ((n.factorial:ℝ)⁻¹ • (t • Q)^n) = 0 := by
    rw [map_smul,show L ((t • Q)^n) = 0 from hh n j hj,smul_zero]
  simp only [hw] at he
  exact he.unique hasSum_zero

theorem solve (hc : closed Q A) (hx : x ∈ A)
    {f u : ℝ → S → ℝ} (hd : ∀ s, HasDerivAt f (u s) s)
    (he : ∀ s i, i ∈ A → u s i = Q (f s) i)
    {v : S → ℝ} (hv : ∀ i ∈ A, v i = f 0 i) (t : ℝ) :
    exp ℝ (t • Q) v x = f t x := by
  let g := fun s : ℝ => exp ℝ ((t-s) • Q) (f s) x
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have hh := (hasDerivAt_exp_smul_const Q (t-s)).scomp (h:=fun a => t-a) s
      ((hasDerivAt_id' s).const_sub t)
    have h := (hasDerivAt_pi.mp (hh.clm_apply (hd s))) x
    have hz : zeroOn A (u s - Q (f s)) := fun i hi => sub_eq_zero.mpr (he s i hi)
    have hw := maps hc hz (t-s) x hx
    rw [map_sub,Pi.sub_apply] at hw
    convert h using 1
    simp [ContinuousLinearMap.mul_apply,sub_eq_zero.mp hw]
  have h0 := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) 0 t
  have hw : zeroOn A (v - f 0) := fun i hi => sub_eq_zero.mpr (hv i hi)
  have hh := maps hc hw t x hx
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at hh
  rw [hh]
  simpa [g] using h0

namespace Tank
variable (B : Tank)
def usable : Set B.State := {x | match x with
  | none => True
  | some (l,r,w) => B.owes l r ≤ w.val}

theorem init_mem : B.startState ∈ B.usable := by simpa [usable,startState,owes,full] using B.reserve

theorem conserved (r k h d g : ℝ) : closed (B.dynamics r k h d g) B.usable := by
  intro v hv x hx
  have hn := hv none trivial
  have hz := hv x hx
  rcases x with _|⟨l,u,w⟩
  · simp [dynamics,row]
  obtain ⟨hw,hl,hr⟩ := B.invariant l u w hx
  have hf := hv (some (l,u,B.fill w)) hw
  change B.row r k h d g (some (l,u,w)) v = _
  have hy (hh : l = true) := hv (some (false,u,B.spend w B.a)) (hl hh).2
  have ht (hh : u = true) := hv (some (l,false,B.spend w B.b)) (hr hh).2
  by_cases hw' : w.val < B.W <;> cases l <;> cases u <;> simp_all [row,jump]
  all_goals rw [if_neg (not_lt.mpr hw')]; rfl
end Tank
end RenewableSelfRevision.Latches
