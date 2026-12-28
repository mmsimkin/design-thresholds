module

public import DesignThresholds.InstalledTransport
public import DesignThresholds.PhysicalAbsorberStage

@[expose] public section

/-! Ordinary static template proposition of §4 with τ = ε. -/
namespace DesignThresholds.Template
open TopPlacement Filter Finset

/-- Proposition (Templates in a dense complex), ordinary case. The list uses
actual occurrence identifiers, including repeated blocks from different
absorber states. One list and one disjoint auxiliary graph work for every
admissible leftover. The bound C and all tolerances precede n and X. -/
theorem ordinary_clean_template (q r : ℕ) (hr : 1≤r) (rq : r<q) :
    ∃ B : ℕ, ∃ C δ₀ : ℝ, 0<C ∧ 0<δ₀ ∧ ∀ ε : ℝ, 0<ε → ε≤δ₀ →
    ∀ᶠ n : ℕ in atTop, ∀ (good : Site n→Prop) [DecidablePred good], good ∅ →
      (∀ S, good S → ∀ T⊆S, good T) → ∀ δ : ℝ, 0≤δ → δ≤δ₀ →
      (∀ T : Site n, T.card+1<r → good T →
        ((univ.filter (fun x => x∉T ∧ ¬good (insert x T))).card:ℝ)≤δ*n) →
      ∀ X forbidden : Finset (Site n), X⊆ordinary n r → Disjoint X forbidden →
      (∀ S∈X, ∀ T⊆S, T.card<r → good T) →
      (∀ T : Site n, T.card+1=r → (degree X T:ℝ)≤ε*n) →
      (∀ T : Site n, T.card+1=r → good T → (degree forbidden T:ℝ)≤δ*n) →
      ∃ A : Finset (Site n), ∃ tickets : Finset (Ticket n), PhysicalOrdinary q r B X A tickets ∧
        (∀ f∈A, f.card=r ∧ f∉forbidden ∧ ∀ T⊆f, T.card<r → good T) ∧
        ∀ T : Site n, T.card+1=r → (degree A T:ℝ)≤C*ε*n ∧
          ((tickets.filter (fun t => T⊆t.2.2)).card:ℝ)≤C*ε*n := by
  classical
  cases r with
  | zero => omega
  | succ h =>
    obtain ⟨b,w,a,_,K,G,_,gPos,δMax,dPos,stage⟩ := sparse_ordinary_absorber_stage q h rq
    obtain ⟨εMax,ePos,place⟩ := stage 0 (le_refl _)
    let B := 2*max 1 b
    let C := (1+B:ℝ)*G h
    have posG := gPos h
    have posC : 0<C := by dsimp [C]; positivity
    refine ⟨B,C,min δMax εMax,posC,lt_min dPos ePos,?_⟩
    intro ε pos small
    filter_upwards [place ε pos (small.trans (min_le_right ..))] with n placeN
    intro good _ base down δ _ tiny missing X forbidden rank sep legal ridge avoid
    obtain ⟨Y,blocks,P,row,J,extra,off,on,abs,_,copies,installed⟩ := placeN good base down δ
      (tiny.trans (min_le_left ..)) (fun t sz => missing t (by omega)) X forbidden rank sep
      (fun f hf t tf sz => legal f hf t tf (by omega)) (fun t sz => ridge t (by omega))
      (fun t sz ht => by simpa only [zero_mul,add_zero] using avoid t (by omega) ht)
    have allLive : eligible blocks (powersetCard (h+1)) X X = blocks := filter_true_of_mem (fun _ _ => inter_subset_right)
    rw [←allLive] at installed
    obtain ⟨tickets,phys,_,allowed,loads⟩ := installed.transport rq.le abs (Subset.rfl) copies
    refine ⟨_,tickets,phys,fun f hf => ⟨(allowed _ hf).1,(allowed _ hf).2.1,
      fun t sub sz => (allowed _ hf).2.2 t sub (by omega)⟩,?_⟩
    intro t sz
    have rankT : t.card=h := by omega
    obtain ⟨deg,tk⟩ := loads t rankT.le
    rw [rankT,Nat.add_sub_cancel_left,pow_one] at deg tk
    have cost : G h ≤ C := by dsimp [C]; nlinarith only [mul_nonneg (Nat.cast_nonneg B) posG.le]
    have costB : (B:ℝ)*G h≤C := by dsimp [C]; nlinarith only [posG.le]
    have shrink {s t : Finset (Site n)} (le : s⊆t) (v : Site n) : degree s v ≤ degree t v :=
      card_le_card (filter_subset_filter _ le)
    refine ⟨((Nat.cast_le.mpr (shrink subset_union_left t)).trans deg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cost pos.le) (Nat.cast_nonneg n)),?_⟩
    have ee := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right costB pos.le) (Nat.cast_nonneg n)
    exact tk.trans (by simpa only [mul_assoc,B] using ee)

end DesignThresholds.Template
