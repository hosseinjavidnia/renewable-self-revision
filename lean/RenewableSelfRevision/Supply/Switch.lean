import RenewableSelfRevision.Supply.Word

noncomputable section
namespace RenewableSelfRevision.Supply.Switch
open Finset Real Entry Entry.Graph Filter Topology Menu UnitLaw Euler
open scoped Classical

abbrev Step := Bool × Bool
def query (e : Step) : ℕ := if e.1=e.2 then 0 else 1

def material (loss : Bool) (e : Step) : Option Bool → ℤ
  | none => if loss then -(query e:ℤ) else 0
  | some i => if e.1=e.2 then (if e.1=i then -1 else 1) else 0

def system (loss : Bool) (p : ℝ) (hp : 0 < p) : Menu Bool Step Bool (Option Bool) where
  src := Prod.fst
  dst := Prod.snd
  plan := Prod.snd
  p _ := p
  pos _ := hp
  input := material loss

variable {p : ℝ} {hp : 0 < p} {loss : Bool} {x : Step → ℝ} {D : Set Step} {o : Bool}

theorem one_edge (x : Step → ℝ) (i : Step) :
    (system loss p hp).rows.out x i = x i := by
  obtain ⟨i,j⟩ := i
  cases i <;> cases j <;> simp [rows,system,out]

theorem paid (hp' : p ≤ 1) : (system loss p hp).paid :=
  fun _ => (one_edge ..).trans_le hp'

theorem cost (hx : Simplex x) : (system loss p hp).value x = log p := by
  rw [Menu.value,entropy]
  simp_rw [one_edge]
  rw [add_sub_cancel_right]
  change ∑ e, x e * log p = _
  rw [←sum_mul,hx.2,one_mul]

def split (e : Step) := if e.1=e.2 then (1:ℝ)/2 else 0
def flat (_ : Step) := (1:ℝ)/4

theorem unpruned (loss : Bool) (hp : 0 < p) :
    split ∈ (system loss p hp).flows Set.univ := by
  rw [flows_iff]
  refine ⟨⟨⟨fun e => by unfold split; split <;> norm_num,?_⟩,?_⟩,?_,by simp⟩
  · norm_num [split,Fintype.sum_prod_type]
  · intro i
    cases i <;> norm_num [system,incoming,out,split,Fintype.sum_prod_type]
  · intro j
    rcases j with _|i
    · norm_num [mean,split,system,Menu.material,material,query,Fintype.sum_prod_type]
    cases i <;> norm_num [mean,split,system,Menu.material,material,Fintype.sum_prod_type]

theorem healthy (hp : 0 < p) : flat ∈ (system false p hp).flows Set.univ := by
  rw [flows_iff]
  refine ⟨⟨⟨fun e => by norm_num [flat],?_⟩,?_⟩,?_,by simp⟩
  · norm_num [flat,Fintype.sum_prod_type]
  · intro i
    cases i <;> norm_num [system,incoming,out,flat,Fintype.sum_prod_type]
  · intro j
    rcases j with _|i
    · norm_num [mean,flat,system,Menu.material,material,Fintype.sum_prod_type]
    cases i <;> norm_num [mean,flat,system,Menu.material,material,Fintype.sum_prod_type]

theorem free (hp : 0 < p) (o : Bool) : (system false p hp).zeroCost o query = p := by
  let M := system false p hp
  have hh : M.Sector o Set.univ := by
    refine ⟨⟨o,⟨(o,o),trivial,rfl⟩,reaches.refl ..⟩,?_,⟨_,healthy hp,by intros; norm_num [flat]⟩⟩
    exact fun i j _ _ => jump (e:=(i,j)) (by trivial)
  apply le_antisymm
  · rcases (M.zeroCost_is o query).1 with hz|⟨x,⟨⟨_,_,hx⟩,_⟩,he⟩
    · exact hz.trans_le hp.le
    rw [←he]
    dsimp only
    rw [cost hx.1.1,exp_log hp]
  have hq : quota query split = 0 := by
    norm_num [quota,query,split,Fintype.sum_prod_type]
  have hx := unpruned false hp
  refine (M.zeroCost_is o query).2 (Or.inr ⟨split,⟨⟨_,hh,hx⟩,hq⟩,?_⟩)
  dsimp only
  rw [cost hx.1.1,exp_log hp]

theorem loops_only (hx : x ∈ (system true p hp).flows D) : x = split := by
  obtain ⟨hf,hu,_⟩ := Menu.flows_iff _ |>.mp hx
  have h1 := hu none
  have h2 := hu (some true)
  have h3 := hu (some false)
  have h4 := hf.simplex.2
  have h5 := hf.simplex.1 (true,false)
  have h6 := hf.simplex.1 (false,true)
  norm_num [mean,system,Menu.material,material,query,Fintype.sum_prod_type] at h1 h2 h3 h4
  ext ⟨i,j⟩
  cases i <;> cases j <;> norm_num [split] <;> linarith

theorem no_link (h : ∀ e ∈ D, e.1=e.2) {i j : Bool}
    (hh : goes (system loss p hp).toGraph D i j) : i = j := by
  obtain ⟨w,hw,hv⟩ := hh
  induction w generalizing i with
  | nil => exact hw.2
  | cons e w ih =>
    exact hw.1.1.symm.trans ((h _ (hv _ List.mem_cons_self)).trans
      (ih (i:=e.2) ⟨hw.1.2,hw.2⟩ (fun _ ha => hv _ (List.mem_cons_of_mem _ ha))))

theorem no_ban (hs : (system loss p hp).Sector o D)
    (h : ∀ e ∈ D, e.1=e.2) (hx : split ∈ (system loss p hp).flows D) : False := by
  have hh (i : Bool) : (i,i) ∈ D := by
    by_contra hn
    have hu := hx.1.2 _ hn
    norm_num [split] at hu
  exact Bool.false_ne_true (no_link h (hs.link false true ⟨_,hh false,rfl⟩ ⟨_,hh true,rfl⟩))

theorem lost (hp : 0 < p) (o : Bool) : (system true p hp).zeroCost o 0 = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (Menu.zeroCost_nn ..)
  rw [zeroCost_positive,quiet_all]
  rintro ⟨x,D,hD,hx⟩
  obtain ⟨y,hy,hu⟩ := hD.full
  refine no_ban hD ?_ ((loops_only hx) ▸ hx)
  intro e he
  have hh := hu e he
  rw [loops_only hy,split] at hh
  by_contra hn
  simp [hn] at hh

end RenewableSelfRevision.Supply.Switch
