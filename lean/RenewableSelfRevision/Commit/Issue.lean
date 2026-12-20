import RenewableSelfRevision.Commit.Digital
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Latches RenewableSelfRevision.Predictor
namespace Axis
variable (B : Tank) {d m t : ℝ}

def authorized (w : ℕ) (u : ℚ) (x : Cell → ℚ) (h r e : ℚ) :=
  let g := digital w x h r u
  e < g false ∧ g true < -e ∧ g false < -g true

def output (w : ℕ) (u z : ℚ) (x : Cell → ℚ) (h r : ℚ) :=
  let g := digital w x h r u
  let α := z / (-g true)
  ((0:ℚ),-α*g true)

theorem certifies {h r e u : ℚ} {x : Cell → ℚ} (he : 0 < e)
    (hu : (u:ℝ) ∈ Icc m 1) (ht : tested B d m t e)
    (hx : intervals B d t h r e (fun i => (x i:ℝ))) :
    authorized B.W u x h r e ∧ ∀ z, output B.W u z x h r = (0,z) := by
  obtain ⟨_,hg,_⟩ := signs B (by exact_mod_cast he) hu ht hx
  have ha : authorized B.W u x h r e := by
    obtain ⟨h0,h1,h2⟩ := hg
    unfold authorized
    dsimp only
    constructor
    · exact_mod_cast (show (e:ℝ) < digital B.W x h r u false by rw [operated B d]; exact h0)
    constructor
    · exact_mod_cast (show (digital B.W x h r u true:ℝ) < -e by rw [operated B d];exact h1)
    exact_mod_cast (show (digital B.W x h r u false:ℝ) < -digital B.W x h r u true by
      rw [operated B d,operated B d];exact h2)
  have hn : digital B.W x h r u true < 0 := ha.2.1.trans (neg_neg_of_pos he)
  exact ⟨ha,fun z => Prod.ext rfl (exact_steps _ _ _ _ _ z hn.ne)⟩

theorem issued {W : ℕ} (hw : 2000 ≤ W) (hd : d ∈ Ioo (0:ℝ) 1) (hm : 0 < m)
    {δ : ℝ} (ha : δ ∈ Ioc (0:ℝ) 1) :
    let T := tank W (by omega)
    ∃ t e h r : ℚ, 0 < t ∧ 0 < e ∧ (h:ℝ) ∈ Ioc (0:ℝ) 1 ∧ 0 < r ∧
    ∃ q : ℕ, 0 < q ∧ ∃ D : Cell → Device,
      (∀ i, (D i).value = truth T d t h i) ∧
      ∀ᶠ n : ℕ in atTop, ∀ x : Data D n, covered D δ x →
        let y := record D q x
        intervals T d t h r e (fun i => (y i:ℝ)) ∧
        ∀ u : ℚ, (u:ℝ) ∈ Icc m 1 →
          authorized W u y h r e ∧ ∀ z, output W u z y h r = (0,z) := by
  intro T
  have hd' : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,hd.2.le⟩
  obtain ⟨t,e,ht,he,htest⟩ := finite hw hd hm
  obtain ⟨h,r,hh,hr,hint⟩ := design T (show 0 < (t:ℝ) by exact_mod_cast ht)
    (show 0 < (e:ℝ) by exact_mod_cast he)
  obtain ⟨D,hD⟩ := devices T hd.1.le (show 0 ≤ (t:ℝ) by exact_mod_cast ht.le) hh
  obtain ⟨q,hq,hn⟩ := accuracy (show 0 < (r:ℝ) by exact_mod_cast hr) ha
  refine ⟨t,e,h,r,ht,he,hh,hr,q,hq,D,hD,?_⟩
  filter_upwards [hn] with n hn'
  intro x hx y
  have hy : intervals T d t h r e (fun i => (y i:ℝ)) := by
    apply hint d hd'
    intro i
    rw [← hD]
    exact (stored D hq x hx i).trans hn'.le
  exact ⟨hy,fun _ hu => certifies T he hu htest hy⟩

end Axis
end RenewableSelfRevision.Commit
