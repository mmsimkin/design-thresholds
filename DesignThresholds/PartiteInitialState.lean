module

public import DesignThresholds.PartiteLocalState

@[expose] public section

/-! Initialize the physical records and all degree budgets from a single
sparse partite static geometry. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement Template.Copies Template.Signed
open scoped Classical
variable {q h n m : ℕ} {ε δ : ℝ}

theorem CopyStage.relax {P z : RecordMap q n} {G : Set (Physical q n)} {ban ban' Y : Finset (Physical q n)}
    {w} {L : ℕ→ℝ} {J : CopiesMap q n} {F : Grounds q n} (st : CopyStage P G ban Y h w L ε z J F) (sub : ban'⊆ban) :
    CopyStage P G ban' Y h w L ε z J F :=
  ⟨fun S hs=>{st.records S hs with safe := fun e he=>⟨((st.records S hs).safe e he).1,fun mem=>((st.records S hs).safe e he).2 (sub mem)⟩},st.disjoint,st.budget⟩

theorem zero_copy (P : RecordMap q n) (G : Set (Physical q n)) (ban : Finset (Physical q n)) (h w : ℕ)
    (L : ℕ→ℝ) (ε : ℝ) (cap : ∀i,0≤L i) (nonneg : 0≤ε) :
    CopyStage P G ban ∅ h w L ε (fun _=>0) (fun _=>∅) (fun _=>∅) := by
  refine ⟨by simp,by simp,?_⟩
  intro C _
  simp only [variableDegree,sum_empty,Nat.cast_zero]
  exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (cap _) nonneg) (by positivity)) (by norm_num)) (by positivity)

theorem zero_absorber (G : Set (Physical q n)) (ban : Finset (Physical q n)) (J : CopiesMap q n)
    (h b : ℕ) (L : ℕ→ℝ) (ε : ℝ) (cap : ∀i,0≤L i) (nonneg : 0≤ε) :
    AbsStage h b G ban ∅ J L ε (fun _=>⟨∅,∅,∅,∅⟩) := by
  refine ⟨by simp,by simp,?_⟩
  intro C _
  simp only [variableDegree,sum_empty,Nat.cast_zero]
  exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (cap _) nonneg) (by positivity)) (by norm_num)) (by positivity)

theorem PlacementPlan.start (p : PlacementPlan q h m) (original Y blocks forbidden : Finset (Physical q n)) (G : Set (Physical q n))
    (geo : StaticGeometry q h n m original Y blocks ε) (rq : h+1<q) (large : p.N≤n) (ep : 0<ε)
    (scale : 1≤ε*n) (ds : δ≤p.δ) (es : ε≤p.ε) (host : LowerHost q (h+1) n δ G) (good : ∀S∈original,Robust.GoodFace G S)
    (ban : ∀T∈G,T.card=h → (degree forbidden T:ℝ)≤δ*n) : Nonempty (LocalState p original Y blocks original forbidden G ε) := by
  obtain ⟨P,F,low⟩ := p.lower.start (p.large.1.trans large) (ds.trans p.lowerSmall) G host
  have ext := fun T ht=>show ((star Y T).card:ℝ)≤1*ε*n by simpa only [one_mul] using! geo.ridgeY T ht
  have absPos := (p.absorbers.placement.positive h).le
  have cBan := union_ridge G forbidden original δ (1+p.absL h) ε ban (fun T _ sz=>by
    have hit := face_ridge geo.originalRank (mul_nonneg ep.le (Nat.cast_nonneg n)) geo.ridgeX T sz
    nlinarith only [hit,mul_nonneg (mul_nonneg absPos ep.le) (Nat.cast_nonneg n)])
  obtain ⟨z,J,f,copy,_⟩ := copy_refill P G (p.lower.prior low) (forbidden∪original) Y ∅ (empty_subset _) geo.extraRank p.copies rq
    (p.large.2.1.trans large) (ds.trans p.copySmall.1) ep (es.trans p.copySmall.2) scale p.positive.le zero_le_one (by linarith)
    host cBan ext (p.lower.degrees low h le_rfl) _ _ _ (zero_copy _ _ _ _ _ _ _ (fun i=>(p.copies.positive i).le) ep.le)
  obtain ⟨pieces,charges,poolDegree⟩ := p.piece_bounds geo rq large ep scale Subset.rfl good low copy subset_union_right
  have aBan := union_ridge G forbidden (pool original Y J) δ p.A ε ban (fun T _ sz=>by
    simpa only [sz,show h+1-h=1 by omega,pow_one] using poolDegree T sz.le)
  obtain ⟨d,abs,_⟩ := absorber_refill G (forbidden∪pool original Y J) (eligible h blocks original original) ∅ (empty_subset _) _ p.absorbers rq
    (p.large.2.2.trans large) (ds.trans p.absSmall.1) ep (es.trans p.absSmall.2) scale p.a0 host aBan pieces charges _
    (zero_absorber _ _ _ _ _ _ _ (fun i=>(p.absorbers.placement.positive i).le) ep.le)
  exact ⟨⟨geo,Subset.rfl,good,P,F,low,z,J,f,copy,d,abs⟩⟩

end DesignThresholds.PartiteLift
