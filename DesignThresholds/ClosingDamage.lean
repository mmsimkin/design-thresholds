module

public import DesignThresholds.ClosureCharges
public import DesignThresholds.UniformDamage
public import DesignThresholds.NamedBalancedReserve
public import DesignThresholds.SwitchGround

@[expose] public section

/-! The damage rule evaluated on the actual current reserve, with the physical
ordering of each face fixed before any closure or installation. -/
noncomputable section
namespace DesignThresholds.ReservePattern
open Finset Damage Cascade Pattern
open scoped Classical

/-- The potential reserve, original defect set, root type and physical root
orders are fixed throughout the history, including across repairs. -/
structure OrdinaryDamage (q h n : ℕ) where
  root : Finset (Fin q)
  rank : root.card=h+1
  order : LowerSet n→(↥(fixed root) ↪ Fin n)
  labels : ∀ e∈ordinary n (h+1),univ.map (order e)=e
  H : Finset (LowerSet n)
  defects : Finset (LowerSet n)
  ρ : ℝ

namespace OrdinaryDamage
variable {q h n : ℕ} (D : OrdinaryDamage q h n)

def cutoff : ℝ := D.ρ^(q.choose (h+1)*(q.choose (h+1)-1))*(n:ℝ)^((q-(h+1))*q.choose (h+1))/2

def remaining (R T : Finset (LowerSet n)) := survivingReserve D.H R T D.defects

def poolCount (R T : Finset (LowerSet n)) (e : LowerSet n) :=
  count (rootedPool D.root (h+1) (D.order e) (ordinaryAlphabet D.root (h+1) n))
    (rootedFaces D.root (h+1) (D.order e)) (D.remaining R T)

/-- A rank-r face is eligible for damage even when it is not in the
reserve, as long as its proper subsets remain good. -/
def damaged (R T : Finset (LowerSet n)) :=
  (ordinary n (h+1)).filter (fun e => Robust.GoodFace {S | S.card<h+1 ∧ Survives R S} e ∧
    (D.poolCount R T e:ℝ)<D.cutoff)

def rule (Rets : Finset (LowerSet n)) (over : LowerSet n→Prop) (κ χ η : ℝ) : Closing n h where
  κ := κ
  χ := χ
  η := η
  retired := Rets
  overloaded := over
  damaged := fun R => D.damaged R Rets

/-- The surviving physical reserve of §7 after arbitrary closed or partial
batches with all lower records (including the initial minimal holes). -/
theorem remaining_eq {O : Set (LowerSet n)} {m : LowerSet n→ℕ} {Z : Finset (LowerSet n)}
    {lam : ℕ} {ζ : ℝ} (host : Robust.Instance (ordinary n) {univ} q (h+1) lam n ζ O m Z)
    (rankH : D.H⊆ordinary n (h+1)) (defects : D.defects=Robust.defects O (ordinary n (h+1)) m lam)
    (newRecords retired : Finset (LowerSet n)) :
    D.remaining (Cascade.initialHoles (ordinary n) O (h+1)∪newRecords) retired =
      (D.H∩Switch.plus (h+1) O m lam).filter (fun f => Survives newRecords f ∧ f∉retired) := by
  ext f
  constructor
  · intro hf
    obtain ⟨mem,live,ret,reg⟩ := mem_filter.mp hf
    have fr := rankH mem
    have good : Robust.GoodFace O f := by
      intro t lt
      apply (initial_survives host.downward ((card_lt_card lt).trans_eq (mem_ordinary.mp fr))
        (fun _ _ => mem_ordinary.mpr rfl)).mp
      exact fun S hs st => live S (mem_union_left _ hs) (st.trans lt.1)
    have full : m f=lam := by
      by_contra ne
      exact reg (defects ▸ mem_filter.mpr ⟨fr,good,ne⟩)
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem,mem_filter.mpr ⟨fr,good,full⟩⟩,
      fun S hs => live S (mem_union_right _ hs),ret⟩
  · intro hf
    obtain ⟨base,live,ret⟩ := mem_filter.mp hf
    obtain ⟨mem,plus⟩ := mem_inter.mp base
    obtain ⟨fr,good,full⟩ := mem_filter.mp plus
    refine mem_filter.mpr ⟨mem,?_,ret,?_⟩
    · intro S hs part
      rcases mem_union.mp hs with hole|nw
      · obtain ⟨_,sz,_,out,_⟩ := mem_filter.mp hole
        exact out (good S (Finset.ssubset_iff_subset_ne.mpr ⟨part,fun eq => by
          have rnk := mem_ordinary.mp fr; rw [eq,rnk] at sz; omega⟩))
      · exact live S nw part
    · intro h
      exact (mem_filter.mp (defects ▸ h)).2.2 full

/-- Data at one actual damage trigger. Later retirements can be different. -/
structure Observation (κ χ η : ℝ) where
  ridge : LowerSet n
  records : Finset (LowerSet n)
  retired : Finset (LowerSet n)
  rank : ridge.card=h
  live : Survives records ridge
  guard : ∀ B : LowerSet n, B.card=h → Survives records B → (degree retired B:ℝ)≤χ*n
  hit : η*n≤(degree (D.damaged records retired) ridge:ℝ)

variable {κ χ η : ℝ}

def observe {over : LowerSet n→Prop} {R T : Finset (LowerSet n)} {S : LowerSet n}
    (actual : (D.rule T over κ χ η).Step R (h+2) S) : D.Observation κ χ η where
  ridge := S
  records := R
  retired := T
  rank := (actual.damage_test _).1
  live := actual.reason.2.1
  guard := fun _ rk live => actual.damage_guard _ rk live
  hit := (actual.damage_test _).2.le

/-- Assemble the chronological record, and apply Lemma 10 to its actual
historical damage counts. In particular, each root keeps its own earlier
retirement set and lower record set when it is charged. -/
theorem few_ridges (obs : List (D.Observation κ χ η)) (finalR : Finset (LowerSet n))
    {ζ ξ : ℝ} (order : obs.Pairwise (fun a b => a.records⊆b.records))
    (le : ∀ o∈obs,o.records⊆finalR) (ranks : ∀ B∈finalR,B.card≤h)
    (degreeDef : ∀ B : LowerSet n, B.card=h → (degree D.defects B:ℝ)≤ζ*n)
    (load : ∀ B : LowerSet n, extensionLoad finalR B≤2*κ*n)
    (good : ¬ ordinaryDamageFailure q h n κ η χ ζ ξ D.ρ D.H) :
    (((obs.map Observation.ridge).toFinset).card:ℝ)<ξ*(n:ℝ)^h := by
  let ridges := obs.map Observation.ridge
  let get (i : Fin ridges.length) := obs[i.val]'(by simpa [ridges] using i.isLt)
  let hist (j : ℕ) := if h : j<obs.length then obs[j].records else finalR
  let ret (j : ℕ) := if h : j<obs.length then obs[j].retired else ∅
  have idx (i : Fin ridges.length) : i.val<obs.length := by simpa [ridges] using i.isLt
  have atR (i : Fin ridges.length) : hist i.val=(get i).records := dite_eq_left (idx i)
  have atT (i : Fin ridges.length) : ret i.val=(get i).retired := dite_eq_left (idx i)
  have atF (i : Fin ridges.length) : ridges.get i=(get i).ridge := by simp [ridges,get,List.get_eq_getElem]
  have last : hist ridges.length=finalR := by simp [hist,ridges]
  let bad (i : Fin ridges.length) := star (D.damaged (hist i.val) (ret i.val)) (ridges.get i)
  let log : DamagePrefix (ordinary n (h+1)) h n κ η χ ζ :=
    { defects := D.defects
      ridges := ridges
      badAt := bad
      records := hist
      retired := ret
      persist := by
        intro i j ij
        by_cases hj : j<obs.length
        · have hi : i<obs.length := ij.trans_lt hj
          simp only [hist,dite_eq_left hi,dite_eq_left hj]
          rcases Nat.eq_or_lt_of_le ij with rfl|lt
          · rfl
          exact order.rel_get_of_lt (a:=⟨i,hi⟩) (b:=⟨j,hj⟩) lt
        · rw [show hist j=finalR from dite_eq_right hj]
          by_cases hi : i<obs.length
          · rw [show hist i=obs[i].records from dite_eq_left hi]; exact le _ (List.getElem_mem hi)
          rw [show hist i=finalR from dite_eq_right hi]
      lower := last ▸ ranks
      rank := by intro S hs; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs; exact i.rank
      live := fun i => (atR i).symm ▸ (atF i).symm ▸ (get i).live
      through := fun _ _ h => ⟨(mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp h).1).1⟩
      many := by intro i; simpa only [bad,atR,atT,atF,degree,star] using (get i).hit
      retirement := by intro i B sz live; rw [atR] at live; rw [atT]; exact (get i).guard B sz live
      defect := fun _ B sz _ => degreeDef B sz
      finalLoad := last ▸ load }
  by_contra! many
  apply good
  refine ⟨log,D.root,mem_ordinary.mpr D.rank,D.order,?_,many⟩
  intro i e he
  have hit := (mem_filter.mp he).1
  exact ⟨D.labels e (mem_filter.mp hit).1,(mem_filter.mp hit).2.2.le⟩

end OrdinaryDamage
end DesignThresholds.ReservePattern
