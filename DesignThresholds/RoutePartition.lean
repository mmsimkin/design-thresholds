module

public import DesignThresholds.TemplateRouter

@[expose] public section

/-! Select actual edge pairs from the fixed router. Their incident edges
have degree one on the surviving terminals and auxiliary arc copies, and
degree zero on each disabled terminal. -/
noncomputable section
namespace DesignThresholds.PartiteBox
open Finset
open scoped Classical
variable {N P A : Type} [Fintype N] [Fintype P]

def enabled (s : Finset N) : N⊕A→Prop := Sum.elim (·∈s) (fun _ => True)

omit [Fintype N] in
theorem include_injective (s : Finset N) : Function.Injective (includeTerminal (A:=A) s) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

omit [Fintype N] in
theorem include_range (s : Finset N) (x : N⊕A) : (∃ u,includeTerminal s u=x) ↔ enabled s x := by
  cases x with
  | inl t =>
    constructor
    · rintro ⟨u|u,h⟩
      · exact (Sum.inl.inj h) ▸ u.property
      · cases h
    · intro h;exact ⟨.inl ⟨t,h⟩,rfl⟩
  | inr a => exact ⟨fun _ => trivial,fun _ => ⟨.inr a,rfl⟩⟩

omit [Fintype N] [Fintype P] in
theorem Router.partition (G : Router N P) (s : Finset N) (t : Finset P) (same : s.card=t.card) :
    let E := {e : (N⊕G.Extra)×(P⊕G.Extra) // G.near e.1 e.2}
    ∃ U : Finset E,
      (∀ a,(U.filter (fun e => e.val.1=a)).card=if enabled s a then 1 else 0) ∧
      (∀ b,(U.filter (fun e => e.val.2=b)).card=if enabled t b then 1 else 0) := by
  let E := {e : (N⊕G.Extra)×(P⊕G.Extra) // G.near e.1 e.2}
  obtain ⟨m,ok⟩ := G.route s t same
  let link (i : ↥s⊕G.Extra) : E := ⟨(includeTerminal s i,includeTerminal t (m i)),ok i⟩
  let emb : (↥s⊕G.Extra)↪E := ⟨link,fun _ _ h => include_injective s (congrArg (fun e : E => e.val.1) h)⟩
  let U := univ.map emb
  have fiber {D C : Type} [Fintype D] [DecidableEq C] (f : D↪C) (extract : E→C) (list : D→E)
      (cover : U=univ.image list) (eq : ∀ i,extract (list i)=f i) (x : C) :
      (U.filter (fun e => extract e=x)).card=if ∃ i,f i=x then 1 else 0 := by
    by_cases inside : ∃i,f i=x
    · obtain ⟨i,rfl⟩ := inside
      have setEq : U.filter (fun e => extract e=f i)={list i} := by
        ext e
        rw [mem_filter,mem_singleton,cover]
        constructor
        · rintro ⟨h,same⟩;obtain ⟨j,_,rfl⟩ := mem_image.mp h
          exact congrArg list (f.injective ((eq j).symm.trans same))
        · rintro rfl;exact ⟨mem_image_of_mem _ (mem_univ _),eq i⟩
      simp [setEq]
    · have nil : U.filter (fun e => extract e=x)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e h;obtain ⟨eU,hx⟩ := mem_filter.mp h
        obtain ⟨i,_,rfl⟩ := mem_image.mp (cover ▸ eU)
        exact inside ⟨i,(eq i).symm.trans hx⟩
      simp [nil,inside]
  refine ⟨U,?_,?_⟩
  · intro a
    have eq := fiber ⟨includeTerminal s,include_injective s⟩ (fun e : E => e.val.1) link (map_eq_image ..) (fun _ => rfl) a
    simpa only [Function.Embedding.coeFn_mk,include_range] using eq 
  · intro b
    let inverse (i : ↥t⊕G.Extra) := link (m.symm i)
    have cover : U=univ.image inverse := by
      ext e;constructor
      · intro h;obtain ⟨i,_,rfl⟩ := mem_map.mp h
        exact mem_image.mpr ⟨m i,mem_univ _,by simp [inverse,emb]; rfl⟩
      · intro h;obtain ⟨i,_,rfl⟩ := mem_image.mp h
        exact mem_map.mpr ⟨m.symm i,mem_univ _,rfl⟩
    have eq := fiber ⟨includeTerminal t,include_injective t⟩ (fun e : E => e.val.2) inverse cover
      (fun i => by simp [inverse,link]) b
    simpa only [Function.Embedding.coeFn_mk,include_range] using eq

end DesignThresholds.PartiteBox
