import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib
section
namespace SnakeCut
abbrev Graph (V : Type) := V → V → Prop
def Undirected (g : Graph V) : Prop := ∀ ⦃a b⦄, g a b → g b a
inductive Reach (g : Graph V) : V → V → Prop where
  | refl (a) : Reach g a a
  | edge {a b} : g a b → Reach g a b
  | trans {a b c} : Reach g a b → Reach g b c → Reach g a c
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem Reach.mono {g h : Graph V} (inc : ∀ ⦃x y⦄, g x y → h x y)
    {x y} (p : Reach g x y) : Reach h x y := by
  induction p with
  | refl x => exact .refl x
  | edge e => exact .edge (inc e)
  | trans _ _ h₁ h₂ => exact .trans h₁ h₂
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem Reach.reverse {g : Graph V} (sym : Undirected g)
    {x y} (p : Reach g x y) : Reach g y x := by
  induction p with
  | refl x => exact .refl x
  | edge e => exact .edge (sym e)
  | trans _ _ h₁ h₂ => exact .trans h₂ h₁
def PairEdge (a b : V) : Graph V :=
  fun x y => (x = a ∧ y = b) ∨ (x = b ∧ y = a)
def insert (g : Graph V) (a b : V) : Graph V :=
  fun x y => g x y ∨ PairEdge a b x y
def erase (g : Graph V) (a b : V) : Graph V :=
  fun x y => g x y ∧ ¬ PairEdge a b x y
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pair_reverse {a b x y : V} (e : PairEdge a b x y) :
    PairEdge a b y x := by
  rcases e with e | e
  · exact Or.inr ⟨e.2,e.1⟩
  · exact Or.inl ⟨e.2,e.1⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem insert_sym {g : Graph V} (s : Undirected g) (a b : V) :
    Undirected (insert g a b) := by
  intro x y e
  exact e.elim (fun h => Or.inl (s h)) (fun h => Or.inr (pair_reverse h))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem erase_sym {g : Graph V} (s : Undirected g) (a b : V) :
    Undirected (erase g a b) := by
  intro x y e
  exact ⟨s e.1, fun h => e.2 (pair_reverse h)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reach_insert {g : Graph V} (_s : Undirected g) (a b x y : V) :
    Reach (insert g a b) x y ↔
    Reach g x y ∨ (Reach g x a ∧ Reach g b y) ∨ (Reach g x b ∧ Reach g a y) := by
  constructor
  · intro p
    induction p with
    | refl z => exact Or.inl (.refl z)
    | edge e =>
      rcases e with h | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact Or.inl (.edge h)
      · exact Or.inr (Or.inl ⟨.refl _, .refl _⟩)
      · exact Or.inr (Or.inr ⟨.refl _, .refl _⟩)
    | trans _ _ P Q =>
      rcases P with p | ⟨p,q⟩ | ⟨p,q⟩ <;> rcases Q with r | ⟨r,t⟩ | ⟨r,t⟩
      · exact Or.inl (p.trans r)
      · exact Or.inr (Or.inl ⟨p.trans r,t⟩)
      · exact Or.inr (Or.inr ⟨p.trans r,t⟩)
      · exact Or.inr (Or.inl ⟨p,q.trans r⟩)
      · exact Or.inr (Or.inl ⟨p,t⟩)
      · exact Or.inl (p.trans t)
      · exact Or.inr (Or.inr ⟨p,q.trans r⟩)
      · exact Or.inl (p.trans t)
      · exact Or.inr (Or.inr ⟨p,t⟩)
  · have lift {u v} (p : Reach g u v) : Reach (insert g a b) u v :=
      p.mono (fun {_ _} e => Or.inl e)
    rintro (p | ⟨p,q⟩ | ⟨p,q⟩)
    · exact lift p
    · exact (lift p).trans ((Reach.edge (g := insert g a b) (Or.inr (Or.inl ⟨rfl,rfl⟩))).trans (lift q))
    · exact (lift p).trans ((Reach.edge (g := insert g a b) (Or.inr (Or.inr ⟨rfl,rfl⟩))).trans (lift q))
def Forest (g : Graph V) : Prop :=
  ∀ a b, g a b → ¬ Reach (erase g a b) a b
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem forest_mono {g h : Graph V}
    (inc : ∀ ⦃a b⦄, g a b → h a b) (hf : Forest h) : Forest g := by
  intro a b e p
  exact hf a b (inc e) (p.mono fun {_ _} f => ⟨inc f.1, f.2⟩)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem forest_insert {g : Graph V} (s : Undirected g) (a b : V) (fresh : ¬ g a b) :
    Forest (insert g a b) ↔ Forest g ∧ ¬ Reach g a b := by
  constructor
  · intro h
    refine ⟨forest_mono (g := g) (fun {_ _} e => Or.inl e) h, ?_⟩
    intro p
    apply h a b (Or.inr (Or.inl ⟨rfl,rfl⟩))
    apply p.mono
    intro x y e
    refine ⟨Or.inl e, ?_⟩
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact fresh e
    · exact fresh (s e)
  · rintro ⟨hf, disconnected⟩ x y (old | new) p
    · have inc : ∀ ⦃u v⦄, erase (insert g a b) x y u v →
          insert (erase g x y) a b u v := by
        rintro u v ⟨h | h, d⟩
        · exact Or.inl ⟨h,d⟩
        · exact Or.inr h
      rcases (reach_insert (erase_sym s x y) a b x y).mp (p.mono inc) with
        h | ⟨q,r⟩ | ⟨q,r⟩
      · exact hf x y old h
      · apply disconnected
        have Q := q.mono (h := g) (fun {_ _} e => e.1)
        have R := r.mono (h := g) (fun {_ _} e => e.1)
        exact (Q.reverse s).trans ((Reach.edge old).trans (R.reverse s))
      · apply disconnected
        have Q := q.mono (h := g) (fun {_ _} e => e.1)
        have R := r.mono (h := g) (fun {_ _} e => e.1)
        exact R.trans ((Reach.edge (s old)).trans Q)
    · rcases new with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · apply disconnected
        exact p.mono (fun {_ _} e => e.1.resolve_right e.2)
      · apply disconnected
        have q := p.mono (h := g) (fun {_ _} e => e.1.resolve_right (fun f => by
          rcases f with ⟨h,k⟩ | ⟨h,k⟩
          · exact e.2 (Or.inr ⟨h,k⟩)
          · exact e.2 (Or.inl ⟨h,k⟩)))
        exact q.reverse s
def insertAll (g : Graph V) : List (V × V) → Graph V
  | [] => g
  | (a,b) :: es => insertAll (insert g a b) es
def Safe (g : Graph V) : List (V × V) → Prop
  | [] => True
  | (a,b) :: es => (¬ Reach g a b) ∧ Safe (insert g a b) es
def Fresh (g : Graph V) : List (V × V) → Prop
  | [] => True
  | (a,b) :: es => (¬ g a b) ∧ Fresh (insert g a b) es
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exact_forest {g : Graph V} (s : Undirected g) (es : List (V × V))
    (fresh : Fresh g es) :
    Forest (insertAll g es) ↔ Forest g ∧ Safe g es := by
  induction es generalizing g with
  | nil => simp [insertAll, Safe]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨h₁,h₂⟩ := fresh
    change Forest (insertAll (insert g a b) es) ↔
      Forest g ∧ ((¬ Reach g a b) ∧ Safe (insert g a b) es)
    rw [ih (insert_sym s a b) h₂, forest_insert s a b h₁, and_assoc]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reach_quotient_insert {g : Graph V} {q : Graph W}
    (sg : Undirected g) (sq : Undirected q) (label : V → W)
    (classify : ∀ a b, Reach g a b ↔ Reach q (label a) (label b))
    (a b : V) :
    ∀ x y, Reach (insert g a b) x y ↔
      Reach (insert q (label a) (label b)) (label x) (label y) := by
  intro x y
  rw [reach_insert sg, reach_insert sq, classify x y, classify x a,
    classify b y, classify x b, classify a y]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem quotient_exact {g : Graph V} {q : Graph W}
    (sg : Undirected g) (sq : Undirected q) (label : V → W)
    (classify : ∀ a b, Reach g a b ↔ Reach q (label a) (label b))
    (es : List (V × V)) :
    (Safe g es ↔ Safe q (es.map fun (a,b) => (label a,label b))) ∧
    (∀ x y, Reach (insertAll g es) x y ↔
      Reach (insertAll q (es.map fun (a,b) => (label a,label b))) (label x) (label y)) := by
  induction es generalizing g q with
  | nil => exact ⟨Iff.rfl, classify⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have h := ih (insert_sym sg a b) (insert_sym sq (label a) (label b))
      (reach_quotient_insert sg sq label classify a b)
    refine ⟨?_, h.2⟩
    change ((¬ Reach g a b) ∧ Safe (insert g a b) es) ↔
      ((¬ Reach q (label a) (label b)) ∧
        Safe (insert q (label a) (label b)) (es.map fun (a,b) => (label a,label b)))
    rw [classify, h.1]
def EmptyGraph (W : Type) : Graph W := fun _ _ => False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem empty_reach {a b : W} : Reach (EmptyGraph W) a b ↔ a = b := by
  constructor
  · intro p
    induction p with
    | refl _ => rfl
    | edge h => exact False.elim h
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  · rintro rfl
    exact .refl _
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem gluing {g : Graph V} (sg : Undirected g) (hf : Forest g)
    (label : V → W) (classes : ∀ a b, Reach g a b ↔ label a = label b)
    (crossings : List (V × V)) (fresh : Fresh g crossings) :
    let bridges := crossings.map fun (a,b) => (label a,label b)
    (Forest (insertAll g crossings) ↔ Safe (EmptyGraph W) bridges) ∧
    ((∀ a b, Reach (insertAll g crossings) a b) ↔
      ∀ a b, Reach (insertAll (EmptyGraph W) bridges) (label a) (label b)) := by
  have h := quotient_exact sg (q := EmptyGraph W) (fun {_ _} e => False.elim e)
    label (fun a b => (classes a b).trans empty_reach.symm) crossings
  exact ⟨(exact_forest sg crossings fresh).trans ((and_iff_right hf).trans h.1),
    ⟨fun p a b => (h.2 a b).mp (p a b), fun p a b => (h.2 a b).mpr (p a b)⟩⟩
def productAdj (adj : Graph V) : Graph (Bool × V) :=
  fun a b => (a.1 = b.1 ∧ adj a.2 b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)
set_option maxHeartbeats 600000000 in
theorem crossing_iff_same_site (adj : Graph V) {a b : Bool × V} (h : a.1 ≠ b.1) :
    productAdj adj a b ↔ a.2 = b.2 := by simp [productAdj, h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem insertAll_iff (g : Graph V) (es : List (V × V)) (x y : V) :
    insertAll g es x y ↔ g x y ∨ ∃ e ∈ es, PairEdge e.1 e.2 x y := by
  induction es generalizing g with
  | nil => simp [insertAll]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    rw [insertAll, ih]
    simp only [insert, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨f,hf,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(a,b),Or.inl rfl,h⟩
      · exact Or.inr ⟨f,Or.inr hf,h⟩
    · rintro (h | ⟨f,rfl | hf,h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨f,hf,h⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem fresh_of_nodup {g : Graph V} (es : List (V × V)) (unique : es.Nodup)
    (base : ∀ e ∈ es, ¬ g e.1 e.2)
    (indep : ∀ e ∈ es, ∀ f ∈ es, PairEdge e.1 e.2 f.1 f.2 → e = f) :
    Fresh g es := by
  induction es generalizing g with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨new, nad⟩ := List.nodup_cons.mp unique
    refine ⟨base (a,b) (by simp), ih nad ?_ ?_⟩
    · intro e he
      rintro (h | h)
      · exact base e (by simp [he]) h
      · have eq := indep (a,b) (by simp) e (by simp [he]) h
        exact new (eq.symm ▸ he)
    · intro e he f hf h
      exact indep e (by simp [he]) f (by simp [hf]) h
abbrev Selected (P : Bool → V → Prop) := { v : Bool × V // P v.1 v.2 }
def layerGraph (P : Bool → V → Prop) (adj : Graph V) : Graph (Selected P) :=
  fun a b => a.val.1 = b.val.1 ∧ adj a.val.2 b.val.2
def fullGraph (P : Bool → V → Prop) (adj : Graph V) : Graph (Selected P) :=
  fun a b => productAdj adj a.val b.val
def Rung (P : Bool → V → Prop) (e : Selected P × Selected P) : Prop :=
  e.1.val.1 = false ∧ e.2.val.1 = true ∧ e.1.val.2 = e.2.val.2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem layer_sym {P : Bool → V → Prop} {adj : Graph V} (s : Undirected adj) :
    Undirected (layerGraph P adj) := by
  intro a b h
  exact ⟨h.1.symm,s h.2⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exact_cube_edges {P : Bool → V → Prop} (adj : Graph V)
    (crossings : List (Selected P × Selected P))
    (complete : ∀ e, e ∈ crossings ↔ Rung P e) :
    insertAll (layerGraph P adj) crossings = fullGraph P adj := by
  funext x y
  apply propext
  rw [insertAll_iff]
  change (layerGraph P adj x y ∨ ∃ e ∈ crossings, PairEdge e.1 e.2 x y) ↔
    (layerGraph P adj x y ∨ (x.val.1 ≠ y.val.1 ∧ x.val.2 = y.val.2))
  constructor
  · rintro (h | ⟨⟨a,b⟩,he,h⟩)
    · exact Or.inl h
    · obtain ⟨ha,hb,hs⟩ := (complete (a,b)).mp he
      apply Or.inr
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨by rw [ha,hb]; decide, hs⟩
      · exact ⟨by rw [ha,hb]; decide, hs.symm⟩
  · rintro (h | ⟨h,s⟩)
    · exact Or.inl h
    · cases hx : x.val.1 <;> cases hy : y.val.1
      · exact False.elim (h (hx.trans hy.symm))
      · exact Or.inr ⟨(x,y),(complete (x,y)).mpr ⟨hx,hy,s⟩,Or.inl ⟨rfl,rfl⟩⟩
      · exact Or.inr ⟨(y,x),(complete (y,x)).mpr ⟨hy,hx,s.symm⟩,Or.inr ⟨rfl,rfl⟩⟩
      · exact False.elim (h (hx.trans hy.symm))
set_option maxHeartbeats 600000000 in
theorem cube_gluing {P : Bool → V → Prop} {adj : Graph V}
    (s : Undirected adj) (hf : Forest (layerGraph P adj))
    (label : Selected P → W)
    (classes : ∀ a b, Reach (layerGraph P adj) a b ↔ label a = label b)
    (crossings : List (Selected P × Selected P)) (unique : crossings.Nodup)
    (complete : ∀ e, e ∈ crossings ↔ Rung P e) :
    let bridges := crossings.map fun (a,b) => (label a,label b)
    (Forest (fullGraph P adj) ↔ Safe (EmptyGraph W) bridges) ∧
    ((∀ a b, Reach (fullGraph P adj) a b) ↔
      ∀ a b, Reach (insertAll (EmptyGraph W) bridges) (label a) (label b)) := by
  have fresh : Fresh (layerGraph P adj) crossings := by
    apply fresh_of_nodup crossings unique
    · intro e h base
      obtain ⟨ha,hb,_⟩ := (complete e).mp h
      have hxy := base.1
      rw [ha,hb] at hxy
      cases hxy
    · rintro ⟨a,b⟩ e ⟨c,d⟩ f h
      have ha := ((complete (a,b)).mp e).1
      have hd := ((complete (c,d)).mp f).2.1
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · have x := ha.symm.trans hd
        cases x
  have result := gluing (layer_sym s) hf label classes crossings fresh
  rw [exact_cube_edges adj crossings complete] at result
  exact result
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reach_classes {g : Graph V} (s : Undirected g) (a b : V) :
    Reach g a b ↔ (fun v => Reach g a v) = (fun v => Reach g b v) := by
  constructor
  · intro p
    funext x
    exact propext ⟨fun q => (p.reverse s).trans q, fun q => p.trans q⟩
  · intro h
    have h₁ := congrFun h b
    exact h₁.symm ▸ Reach.refl b
set_option maxHeartbeats 600000000 in
theorem cube_gluing_canonical {P : Bool → V → Prop} {adj : Graph V}
    (s : Undirected adj) (hf : Forest (layerGraph P adj))
    (crossings : List (Selected P × Selected P)) (unique : crossings.Nodup)
    (complete : ∀ e, e ∈ crossings ↔ Rung P e) :
    let label := fun a b => Reach (layerGraph P adj) a b
    let bridges := crossings.map fun (a,b) => (label a,label b)
    (Forest (fullGraph P adj) ↔ Safe (EmptyGraph (Selected P → Prop)) bridges) ∧
    ((∀ a b, Reach (fullGraph P adj) a b) ↔
      ∀ a b, Reach (insertAll (EmptyGraph (Selected P → Prop)) bridges) (label a) (label b)) :=
  cube_gluing s hf (fun a b => Reach (layerGraph P adj) a b)
    (reach_classes (layer_sym s)) crossings unique complete
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rung_sites_independent {P : Bool → V → Prop} {adj : Graph V}
    (sym : Undirected adj) (loopless : ∀ v, ¬ adj v v)
    (forest : Forest (fullGraph P adj))
    {a b c d : Selected P} (ab : Rung P (a,b)) (cd : Rung P (c,d)) :
    ¬ adj a.val.2 c.val.2 := by
  intro ac
  obtain ⟨a0,b1,sab⟩ := ab
  obtain ⟨c0,d1,scd⟩ := cd
  have different : a.val.2 ≠ c.val.2 := by
    intro eq
    exact loopless _ (eq ▸ ac)
  have neq_ab : a ≠ b := by
    intro eq
    have eq' := congrArg (fun (x : Selected P) => x.val.1) eq
    rw [a0,b1] at eq'
    cases eq'
  have neq_ac : a ≠ c := fun h => different (congrArg (fun (x : Selected P) => x.val.2) h)
  have neq_bd : b ≠ d := by
    intro eq
    exact different (sab.trans ((congrArg (fun (x : Selected P) => x.val.2) eq).trans scd.symm))
  have eab : fullGraph P adj a b := Or.inr
    ⟨by rw [a0,b1]; decide,sab⟩
  have eac : fullGraph P adj a c := Or.inl ⟨a0.trans c0.symm,ac⟩
  have ecd : fullGraph P adj c d := Or.inr
    ⟨by rw [c0,d1]; decide,scd⟩
  have edb : fullGraph P adj d b := Or.inl
    ⟨d1.trans b1.symm, by rw [← sab, ← scd]; exact sym ac⟩
  have qac : erase (fullGraph P adj) a b a c := ⟨eac, by
    rintro (⟨_,h⟩ | ⟨h,_⟩)
    · have ha' := congrArg (fun (x : Selected P) => x.val.1) h
      rw [c0,b1] at ha'
      cases ha'
    · exact neq_ab h⟩
  have qcd : erase (fullGraph P adj) a b c d := ⟨ecd, by
    rintro (⟨h,_⟩ | ⟨_,h⟩)
    · exact neq_ac h.symm
    · have hd := congrArg (fun (x : Selected P) => x.val.1) h
      rw [d1,a0] at hd
      cases hd⟩
  have qdb : erase (fullGraph P adj) a b d b := ⟨edb, by
    rintro (⟨h,_⟩ | ⟨h,_⟩)
    · have hd := congrArg (fun (x : Selected P) => x.val.1) h
      rw [d1,a0] at hd
      cases hd
    · exact neq_bd h.symm⟩
  exact forest _ _ eab ((Reach.edge qac).trans ((Reach.edge qcd).trans (Reach.edge qdb)))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem degree_bound (internal : Nat) (otherSelected : Bool) :
    internal + otherSelected.toNat ≤ 2 ↔
      internal ≤ 2 ∧ (otherSelected = true → internal ≤ 1) := by
  cases otherSelected <;> simp <;> omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem sum_lower_of_all (counts : List Nat) (k : Nat)
    (h : ∀ c ∈ counts, k ≤ c) : k * counts.length ≤ counts.sum := by
  induction counts with
  | nil => simp
  | cons c cs ih =>
    have h₁ := h c (by simp)
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
    omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem seven_dim_cut_budget (counts : List Nat) (dim : counts.length = 7)
    (steps : counts.sum = 51) : ∃ c ∈ counts, c ≤ 7 := by
  apply Classical.byContradiction
  intro no
  have h := sum_lower_of_all counts 8 (fun c hc => by
    have h₁ : ¬ c ≤ 7 := fun le => no ⟨c,hc,le⟩
    omega)
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem sum_pointwise_add (keys : List Nat) (f g : Nat → Nat) :
    (keys.map fun i => f i + g i).sum = (keys.map f).sum + (keys.map g).sum := by
  induction keys with
  | nil => simp
  | cons a tail ih => simp only [List.map_cons, List.sum_cons, ih]; omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem indicators_count (keys : List Nat) (i : Nat) :
    (keys.map fun j => if i = j then 1 else 0).sum = keys.count i := by
  induction keys with
  | nil => simp
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp [List.count_cons_self, ih, Nat.add_comm]
    · simp [h, List.count_cons_of_ne (Ne.symm h), ih]
set_option maxHeartbeats 600000000 in
theorem count_once (keys : List Nat) (a : Nat) (uniq : keys.Nodup)
    (has : a ∈ keys) : keys.count a = 1 := by
  induction keys with
  | nil => simp at has
  | cons k ks ih =>
    obtain ⟨notin,nodup⟩ := List.nodup_cons.mp uniq
    rcases List.mem_cons.mp has with rfl | mem
    · simp [List.count_cons_self, List.count_eq_zero_of_not_mem notin]
    · have ne : k ≠ a := fun e => notin (e.symm ▸ mem)
      rw [List.count_cons_of_ne ne, ih nodup mem]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem tally_total (keys flips : List Nat)
    (keysUnique : keys.Nodup) (covered : ∀ a ∈ flips, a ∈ keys) :
    (keys.map fun i => flips.count i).sum = flips.length := by
  induction flips with
  | nil => induction keys <;> simp_all
  | cons a rest ih =>
    have ha := covered a (by simp)
    have hRest := ih (fun x hx => covered x (by simp [hx]))
    have once : keys.count a = 1 := count_once keys a keysUnique ha
    simp only [List.count_cons, beq_iff_eq, List.length_cons]
    rw [sum_pointwise_add, hRest, indicators_count, once]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exists_sparse_coordinate (flips : List Nat) (len : flips.length = 51)
    (valid : ∀ i ∈ flips, i < 7) : ∃ i < 7, flips.count i ≤ 7 := by
  let keys := List.range 7
  let counts := keys.map fun i => flips.count i
  have hsum : counts.sum = 51 :=
    (tally_total keys flips List.nodup_range
      (fun i hi => List.mem_range.mpr (valid i hi))).trans len
  have hlen : counts.length = 7 := by simp [counts, keys]
  obtain ⟨c, mem, le⟩ := seven_dim_cut_budget counts hlen hsum
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
  exact ⟨i, List.mem_range.mp hi, le⟩
abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (a b : Word n) (i : Fin n) : Prop :=
  a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j
def wordAdj {n : Nat} (a b : Word n) : Prop :=
  ∃ i, FlipAt a b i
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem wordAdj_sym (n : Nat) : Undirected (@wordAdj n) := by
  rintro a b ⟨i, h, same⟩
  exact ⟨i, Ne.symm h, fun j neq => (same j neq).symm⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem wordAdj_loopless (n : Nat) (a : Word n) : ¬ wordAdj a a := by
  rintro ⟨i, h, _⟩
  exact h rfl
def splitWord {n : Nat} (a : Word (n+1)) : Bool × Word n :=
  (a 0, fun i => a i.succ)
def joinWord {n : Nat} (a : Bool × Word n) : Word (n+1) :=
  Fin.cases a.1 a.2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_join {n : Nat} (a : Bool × Word n) : splitWord (joinWord a) = a := by
  obtain ⟨b, x⟩ := a
  simp [splitWord, joinWord]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem join_split {n : Nat} (a : Word (n+1)) : joinWord (splitWord a) = a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [joinWord, splitWord]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_word_adj {n : Nat} (a b : Word (n+1)) :
    wordAdj a b ↔ productAdj (@wordAdj n) (splitWord a) (splitWord b) := by
  change (∃ i, FlipAt a b i) ↔
    (a 0 = b 0 ∧ ∃ i : Fin n, FlipAt (fun j => a j.succ) (fun j => b j.succ) i) ∨
    (a 0 ≠ b 0 ∧ (fun j : Fin n => a j.succ) = (fun j : Fin n => b j.succ))
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ⟨neq,same⟩
      exact Or.inr ⟨neq, funext fun j => same j.succ j.succ_ne_zero⟩
    · intro ⟨neq,same⟩
      exact Or.inl ⟨same 0 j.succ_ne_zero.symm, j, neq,
        fun k h => same k.succ (fun eq => h (Fin.succ_inj.mp eq))⟩
  · rintro (⟨same, i, neq, rest⟩ | ⟨neq, same⟩)
    · refine ⟨i.succ,neq,fun j => ?_⟩
      refine Fin.cases (fun _ => same) (fun k h => ?_) j
      exact rest k (fun eq => h (congrArg Fin.succ eq))
    · refine ⟨0,neq,fun j => ?_⟩
      refine Fin.cases (fun h => False.elim (h rfl)) (fun k _ => ?_) j
      exact congrFun same k
def swapZero {n : Nat} (i j : Fin (n+1)) : Fin (n+1) :=
  if j = 0 then i else if j = i then 0 else j
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swapZero_invol {n : Nat} (i j : Fin (n+1)) :
    swapZero i (swapZero i j) = j := by
  by_cases j0 : j = 0
  · subst j
    by_cases i0 : i = 0 <;> simp [swapZero, i0]
  · by_cases ji : j = i
    · subst j; simp [swapZero, j0]
    · simp [swapZero, j0, ji]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swapZero_inj {n : Nat} (i : Fin (n+1)) {j k : Fin (n+1)}
    (h : swapZero i j = swapZero i k) : j = k := by
  simpa only [swapZero_invol] using congrArg (swapZero i) h
def swapWord {n : Nat} (i : Fin (n+1)) (a : Word (n+1)) : Word (n+1) :=
  fun j => a (swapZero i j)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swap_flip {n : Nat} (i : Fin (n+1)) {a b : Word (n+1)} {j : Fin (n+1)}
    (h : FlipAt a b j) : FlipAt (swapWord i a) (swapWord i b) (swapZero i j) := by
  constructor
  · simpa [swapWord, swapZero_invol] using h.1
  · intro k neq
    apply h.2
    intro eq
    apply neq
    apply swapZero_inj i
    simpa only [swapZero_invol] using eq
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swapWord_invol {n : Nat} (i : Fin (n+1)) (a : Word (n+1)) :
    swapWord i (swapWord i a) = a := by
  funext k
  simp [swapWord, swapZero_invol]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swap_adj {n : Nat} (i : Fin (n+1)) (a b : Word (n+1)) :
    wordAdj (swapWord i a) (swapWord i b) ↔ wordAdj a b := by
  constructor
  · rintro ⟨j,h⟩
    refine ⟨swapZero i j, ?_⟩
    simpa only [swapWord_invol] using swap_flip i h
  · rintro ⟨j,h⟩
    exact ⟨swapZero i j,swap_flip i h⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem arbitrary_cut_adj {n : Nat} (i : Fin (n+1)) (a b : Word (n+1)) :
    wordAdj a b ↔
      productAdj (@wordAdj n) (splitWord (swapWord i a)) (splitWord (swapWord i b)) :=
  (swap_adj i a b).symm.trans (split_word_adj _ _)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem unique_flip {n : Nat} {a b : Word n} {i j : Fin n}
    (hi : FlipAt a b i) (hj : FlipAt a b j) : i = j := by
  apply Classical.byContradiction
  intro neq
  exact hi.1 (hj.2 i neq)
inductive WalkFlips (n : Nat) : Word n → List (Word n) → List Nat → Prop where
  | nil (a) : WalkFlips n a [] []
  | cons {a b tail flips} (i : Fin n) (h : FlipAt a b i)
      (rest : WalkFlips n b tail flips) : WalkFlips n a (b :: tail) (i.val :: flips)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem WalkFlips.length_and_range {n : Nat} {a : Word n}
    {tail : List (Word n)} {flips : List Nat} (w : WalkFlips n a tail flips) :
    flips.length = tail.length ∧ ∀ i ∈ flips, i < n := by
  induction w with
  | nil _ => simp
  | cons j h _ ih =>
    refine ⟨by simp [ih.1], ?_⟩
    intro i original
    rcases List.mem_cons.mp original with rfl | mem
    · exact j.isLt
    · exact ih.2 i mem
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7_walk_cut {a : Word 7} {tail : List (Word 7)} {flips : List Nat}
    (w : WalkFlips 7 a tail flips) (len : tail.length = 51) :
    ∃ i < 7, flips.count i ≤ 7 :=
  exists_sparse_coordinate flips (w.length_and_range.1.trans len) w.length_and_range.2
def changes : Bool → List Bool → Nat
  | _, [] => 0
  | b, c :: rest => (if b = c then 0 else 1) + changes c rest
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem WalkFlips.crosses {n : Nat} {a : Word n}
    {tail : List (Word n)} {flips : List Nat} (w : WalkFlips n a tail flips) (i : Fin n) :
    changes (a i) (tail.map fun x => x i) = flips.count i.val := by
  induction w with
  | nil _ => rfl
  | @cons a b rest fs j h _ ih =>
    by_cases eq : j = i
    · subst j
      simp [changes, h.1, ih, List.count_cons_self, Nat.add_comm]
    · have nv : j.val ≠ i.val := fun h => eq (Fin.ext h)
      simp [changes, h.2 i (Ne.symm eq), ih, List.count_cons_of_ne nv]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7_walk_crossings {a : Word 7} {tail : List (Word 7)} {flips : List Nat}
    (w : WalkFlips 7 a tail flips) (len : tail.length = 51) :
    ∃ i : Fin 7, changes (a i) (tail.map fun x => x i) ≤ 7 := by
  obtain ⟨i, bound, count⟩ := q7_walk_cut w len
  exact ⟨⟨i,bound⟩, (w.crosses ⟨i,bound⟩).symm ▸ count⟩
def newRuns (side : Bool) : Bool → List Bool → Nat
  | _, [] => 0
  | b, c :: rest => (if b ≠ c ∧ c = side then 1 else 0) + newRuns side c rest
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem run_balance (b : Bool) (tail : List Bool) :
    newRuns b b tail ≤ newRuns (!b) b tail ∧
    newRuns (!b) b tail ≤ newRuns b b tail + 1 := by
  induction tail generalizing b with
  | nil => simp [newRuns]
  | cons c rest ih =>
    cases b <;> cases c
    · simpa [newRuns] using ih false
    · have h := ih true
      simp [newRuns] at h ⊢
      omega
    · have h := ih false
      simp [newRuns] at h ⊢
      omega
    · simpa [newRuns] using ih true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem run_sum (b : Bool) (tail : List Bool) :
    newRuns b b tail + newRuns (!b) b tail = changes b tail := by
  induction tail generalizing b with
  | nil => simp [newRuns, changes]
  | cons c rest ih =>
    cases b <;> cases c
    · simpa [newRuns, changes] using ih false
    · have h := ih true
      simp [newRuns, changes] at h ⊢
      omega
    · have h := ih false
      simp [newRuns, changes] at h ⊢
      omega
    · simpa [newRuns, changes] using ih true
def runs (side b : Bool) (tail : List Bool) : Nat :=
  (if side = b then 1 else 0) + newRuns side b tail
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem at_most_four_runs (b : Bool) (tail : List Bool) (k : changes b tail ≤ 7) :
    ∀ side, runs side b tail ≤ 4 := by
  intro side
  have h := run_sum b tail
  obtain ⟨le₁,le₂⟩ := run_balance b tail
  cases b <;> cases side <;> simp [runs] at * <;> omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7_at_most_four_runs_per_side
    {a : Word 7} {tail : List (Word 7)} {flips : List Nat}
    (w : WalkFlips 7 a tail flips) (len : tail.length = 51) :
    ∃ i : Fin 7, ∀ side, runs side (a i) (tail.map fun x => x i) ≤ 4 := by
  obtain ⟨i,hi⟩ := q7_walk_crossings w len
  exact ⟨i, at_most_four_runs _ _ hi⟩
end SnakeCut
end
section
namespace SnakeOneCrossing
open SnakeCut
def Ordered {V : Type} (g : Graph V) {edges : Nat} (p : Fin (edges+1) → V) : Prop :=
  Function.Injective p ∧ ∀ i j, g (p i) (p j) ↔ i.val+1=j.val ∨ j.val+1=i.val
def leftIndex {a b : Nat} (i : Fin (a+1)) : Fin (a+1+b+1) := ⟨i.val,by omega⟩
def rightIndex {a b : Nat} (j : Fin (b+1)) : Fin (a+1+b+1) := ⟨a+1+j.val,by omega⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem decompose {V : Type} {g : Graph V} {a b : Nat}
    (p : Fin (a+1+b+1) → Bool × V)
    (snake : Ordered (productAdj g) p)
    (side : Bool)
    (leftSide : ∀ i : Fin (a+1), (p (leftIndex i)).1 = side)
    (rightSide : ∀ j : Fin (b+1), (p (rightIndex j)).1 = !side) :
    let l := fun i : Fin (a+1) => (p (leftIndex i)).2
    let r := fun j : Fin (b+1) => (p (rightIndex j)).2
    Ordered g l ∧ Ordered g r ∧
      ∀ i j, l i = r j ↔ i.val=a ∧ j.val=0 := by
  dsimp
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i j h
    have he := Prod.ext ((leftSide i).trans (leftSide j).symm) h
    have indices := snake.1 he
    apply Fin.ext
    exact congrArg (fun i : Fin (a+1+b+1) => i.val) indices
  · intro i j
    have adj := snake.2 (leftIndex i) (leftIndex j)
    rw [productAdj,leftSide i,leftSide j] at adj
    simpa [leftIndex] using adj
  · intro i j h
    have he := Prod.ext ((rightSide i).trans (rightSide j).symm) h
    have indices := congrArg Fin.val (snake.1 he)
    simp only [rightIndex] at indices
    apply Fin.ext
    omega
  · intro i j
    have adj := snake.2 (rightIndex i) (rightIndex j)
    rw [productAdj,rightSide i,rightSide j] at adj
    simp [rightIndex] at adj
    constructor
    · intro x
      have e := adj.mp x
      omega
    · intro x
      exact adj.mpr (by omega)
  · intro i j
    have adj := snake.2 (leftIndex i) (rightIndex j)
    rw [productAdj,leftSide i,rightSide j] at adj
    have notSame : side ≠ !side := by cases side <;> decide
    simp only [notSame, false_and, false_or, leftIndex, rightIndex] at adj
    constructor
    · intro h
      have ns := adj.mp ⟨notSame,h⟩
      have bound := i.isLt
      omega
    · intro h
      exact (adj.mpr (by omega)).2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem possible_lengths (a b : Nat)
    (total : a+b+1=51) (ha : a≤26) (hb : b≤26) (orient : a ≤ b) :
    (a=24 ∧ b=26) ∨ (a=25 ∧ b=25) := by omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem no_change_constant (side : Bool) (tail : List Bool) :
    changes side tail = 0 ↔ ∀ b ∈ tail, b=side := by
  induction tail generalizing side with
  | nil => simp [changes]
  | cons b tail ih =>
    by_cases eq : side=b
    · subst b
      simp [changes,ih]
    · simp [changes,eq,Ne.symm eq]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem replicate_of_constant (side : Bool) (tail : List Bool)
    (constant : ∀ x ∈ tail, x=side) : tail = List.replicate tail.length side := by
  induction tail with
  | nil => rfl
  | cons x tail ih =>
    have e : x = side := constant x (by simp)
    have f := ih (fun x hx => constant x (by simp [hx]))
    rw [List.length_cons,List.replicate_succ,e,←f]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem one_change_split (side : Bool) (tail : List Bool)
    (h : changes side tail = 1) :
    ∃ m k, tail = List.replicate m side ++ List.replicate (k+1) (!side) := by
  induction tail generalizing side with
  | nil => simp [changes] at h
  | cons b tail ih =>
    by_cases eq : side=b
    · subst b
      obtain ⟨m,k,shape⟩ := ih side (by simpa [changes] using h)
      exact ⟨m+1,k,by simp [List.replicate_succ,shape]⟩
    · have other : b = !side := by cases side <;> cases b <;> simp_all
      subst b
      have z : changes (!side) tail = 0 := by cases side <;> simp [changes] at h ⊢ <;> omega
      have const := (no_change_constant (!side) tail).mp z
      have rep := replicate_of_constant (!side) tail const
      exact ⟨0,tail.length,by simp only [List.replicate_zero,List.nil_append,List.replicate_succ,←rep]⟩
def sideSequence {V : Type} {e : Nat} (p : Fin (e+1) → Bool × V) : List Bool :=
  List.ofFn fun i : Fin e => (p ⟨i.val+1,by omega⟩).1
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_of_unique_crossing {V : Type} {g : Graph V} {e : Nat}
    (p : Fin (e+1) → Bool × V) (snake : Ordered (productAdj g) p)
    (one : changes (p 0).1 (sideSequence p) = 1) :
    ∃ a b : Nat, e = a+1+b ∧
      ∃ (l : Fin (a+1) → V) (r : Fin (b+1) → V),
        Ordered g l ∧ Ordered g r ∧
        ∀ i j, l i = r j ↔ i.val=a ∧ j.val=0 := by
  obtain ⟨a,b,shape⟩ := one_change_split _ _ one
  have len := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at len
  let q : Fin (a+1+b+1) → Bool × V := fun i => p ⟨i.val,by omega⟩
  have oq : Ordered (productAdj g) q := by
    constructor
    · intro i j eq
      apply Fin.ext
      have h := snake.1 eq
      exact congrArg (fun t : Fin (e+1) => t.val) h
    · intro i j
      exact snake.2 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  have front : ∀ i : Fin (a+1), (q (leftIndex i)).1 = (p 0).1 := by
    intro i
    have bound := i.isLt
    cases n : i.val with
    | zero =>
      have h : (⟨i.val,by omega⟩ : Fin (e+1)) = 0 := Fin.ext n
      change (p ⟨i.val,by omega⟩).1 = (p 0).1
      rw [h]
    | succ d =>
      have ld : d < a := by omega
      have de : d < e := by omega
      have atPos := congrArg (fun xs : List Bool => xs[d]?) shape
      simp only [sideSequence,List.getElem?_ofFn,dif_pos de] at atPos
      rw [List.getElem?_append_left (by simpa only [List.length_replicate] using ld),
        List.getElem?_replicate,if_pos ld] at atPos
      change (p ⟨i.val,by omega⟩).1 = (p 0).1
      have eq : (⟨i.val,by omega⟩ : Fin (e+1)) = ⟨d+1,by omega⟩ := Fin.ext n
      rw [eq]
      exact Option.some.inj atPos
  have back : ∀ j : Fin (b+1), (q (rightIndex j)).1 = !(p 0).1 := by
    intro j
    have bound := j.isLt
    have ae : a+j.val < e := by omega
    have atPos := congrArg (fun xs : List Bool => xs[a+j.val]?) shape
    simp only [sideSequence,List.getElem?_ofFn,dif_pos ae] at atPos
    rw [List.getElem?_append_right (by simp),
      List.length_replicate,List.getElem?_replicate] at atPos
    have trimmed : a + j.val - a < b+1 := by omega
    rw [if_pos trimmed] at atPos
    change (p ⟨a+1+j.val,by omega⟩).1 = !(p 0).1
    have eq : (⟨a+1+j.val,by omega⟩ : Fin (e+1)) = ⟨a+j.val+1,by omega⟩ := Fin.ext (by change a+1+j.val = a+j.val+1; omega)
    rw [eq]
    exact Option.some.inj atPos
  exact ⟨a,b,by omega,_,_,decompose q oq _ front back⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem word_split_of_unique_crossing {n e : Nat}
    (axis : Fin (n+1)) (w : Fin (e+1) → Word (n+1))
    (snake : Ordered (@wordAdj (n+1)) w)
    (one : changes (splitWord (swapWord axis (w 0))).1
      (sideSequence (fun i => splitWord (swapWord axis (w i)))) = 1) :
    ∃ a b : Nat, e=a+1+b ∧
      ∃ (l : Fin (a+1) → Word n) (r : Fin (b+1) → Word n),
        Ordered (@wordAdj n) l ∧ Ordered (@wordAdj n) r ∧
        ∀ i j, l i = r j ↔ i.val=a ∧ j.val=0 := by
  let p := fun i => splitWord (swapWord axis (w i))
  have ordered : Ordered (productAdj (@wordAdj n)) p := by
    constructor
    · intro i j eq
      apply snake.1
      have eq' := congrArg (@joinWord n) eq
      change joinWord (splitWord (swapWord axis (w i))) =
        joinWord (splitWord (swapWord axis (w j))) at eq'
      simp only [join_split] at eq'
      simpa only [swapWord_invol] using congrArg (swapWord axis) eq'
    · intro i j
      exact (arbitrary_cut_adj axis (w i) (w j)).symm.trans (snake.2 i j)
  exact split_of_unique_crossing p ordered one
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reverse_ordered {V : Type} {g : Graph V} {e : Nat} {p : Fin (e+1) → V}
    (h : Ordered g p) : Ordered g (fun i => p i.rev) := by
  constructor
  · intro i j eq
    exact Fin.rev_inj.mp (h.1 eq)
  · intro i j
    refine (h.2 i.rev j.rev).trans ?_
    rw [Fin.val_rev, Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega
def RootedPair (n a b : Nat) : Prop :=
  ∃ (l : Fin (a+1) → Word n) (r : Fin (b+1) → Word n),
    Ordered (@wordAdj n) l ∧ Ordered (@wordAdj n) r ∧
      ∀ i j, l i = r j ↔ i.val=0 ∧ j.val=0
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reverse_for_pair {n a b : Nat} (l : Fin (a+1) → Word n) (r : Fin (b+1) → Word n)
    (hl : Ordered (@wordAdj n) l) (hr : Ordered (@wordAdj n) r)
    (overlap : ∀ i j, l i = r j ↔ i.val=a ∧ j.val=0) : RootedPair n a b := by
  refine ⟨fun i => l i.rev, r, reverse_ordered hl, hr, ?_⟩
  intro i j
  apply (overlap i.rev j).trans
  rw [Fin.val_rev]
  have bound := i.isLt
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rooted_pair_swap {n a b : Nat} : RootedPair n a b → RootedPair n b a := by
  rintro ⟨l,r,hl,hr,h⟩
  exact ⟨r,l,hr,hl,fun i j => by rw [eq_comm,h j i,and_comm]⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7_one_crossing_of_no_pairs
    (cap : ∀ k (x : Fin (k+1) → Word 6), Ordered (@wordAdj 6) x → k≤26)
    (no24_26 : ¬ RootedPair 6 24 26) (no25_25 : ¬ RootedPair 6 25 25)
    (axis : Fin 7) (w : Fin 52 → Word 7) (snake : Ordered (@wordAdj 7) w) :
    changes (splitWord (swapWord axis (w 0))).1
      (sideSequence (fun i => splitWord (swapWord axis (w i)))) ≠ 1 := by
  intro one
  obtain ⟨a,b,len,l,r,hl,hr,overlap⟩ := word_split_of_unique_crossing axis w snake one
  have ha := cap a l hl
  have hb := cap b r hr
  have pair := reverse_for_pair l r hl hr overlap
  by_cases ordered : a ≤ b
  · rcases possible_lengths a b (by omega) ha hb ordered with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact no24_26 pair
    · exact no25_25 pair
  · have swap := rooted_pair_swap pair
    rcases possible_lengths b a (by omega) hb ha (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact no24_26 swap
    · exact no25_25 swap
end SnakeOneCrossing
end
section
namespace SnakeCrossingCaps
open SnakeCut SnakeOneCrossing
abbrev CapSix := ∀ k (x : Fin (k+1) → Word 6), Ordered (@wordAdj 6) x → k≤26
set_option maxHeartbeats 600000000 in
theorem cap_from_no_27 (excluded : ¬ RootedPair 6 27 0) : CapSix := by
  intro k x good
  apply Decidable.byContradiction
  intro h
  let front : Fin 28 → Fin (k+1) := fun i => ⟨i.val,by omega⟩
  apply excluded
  refine ⟨x ∘ front, fun _ => x 0, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_⟩
  · intro a b he
    have e := good.1 he
    exact Fin.ext (congrArg (fun j : Fin (k+1) => j.val) e)
  · intro a b
    exact good.2 (front a) (front b)
  · intro a b _
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (by omega)
  · intro a b
    have ha := a.isLt
    have hb := b.isLt
    simp only [wordAdj_loopless, false_iff]
    omega
  · intro a b
    constructor
    · intro he
      have e := good.1 he
      have ea : (front a).val = 0 := congrArg Fin.val e
      have hb := b.isLt
      exact ⟨ea,by omega⟩
    · rintro ⟨ha,_⟩
      have e : front a = 0 := Fin.ext ha
      exact congrArg x e
def count (axis : Fin 7) (w : Fin 52 → Word 7) : Nat :=
  changes (splitWord (swapWord axis (w 0))).1
    (sideSequence (fun i => splitWord (swapWord axis (w i))))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludes_zero (cap : CapSix) (axis : Fin 7) (w : Fin 52 → Word 7)
    (snake : Ordered (@wordAdj 7) w) : count axis w ≠ 0 := by
  intro hz
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  have allSide := (no_change_constant (p 0).1 (sideSequence p)).mp hz
  have side (i : Fin 52) : (p i).1 = (p 0).1 := by
    by_cases e : i.val = 0
    · have same : i = 0 := Fin.ext e
      exact congrArg (fun j => (p j).1) same
    · have hi := i.isLt
      let j : Fin 51 := ⟨i.val-1,by omega⟩
      apply allSide
      unfold sideSequence
      apply List.mem_ofFn.mpr
      refine ⟨j,?_⟩
      have eq : (⟨j.val+1,by omega⟩ : Fin 52) = i := Fin.ext (by dsimp [j]; omega)
      rw [eq]
  have ordered : Ordered (@wordAdj 6) (fun i => (p i).2) := by
    constructor
    · intro i j he
      apply snake.1
      have e : p i = p j := Prod.ext ((side i).trans (side j).symm) he
      have joined := congrArg (@joinWord 6) e
      simp only [p,join_split] at joined
      simpa only [swapWord_invol] using congrArg (swapWord axis) joined
    · intro i j
      have adj := (arbitrary_cut_adj axis (w i) (w j)).symm.trans (snake.2 i j)
      change productAdj (@wordAdj 6) (p i) (p j) ↔ _ at adj
      simpa [productAdj,side] using adj
  have impossible := cap 51 (fun i => (p i).2) ordered
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludes_one (cap : CapSix)
    (no26_24 : ¬ RootedPair 6 26 24) (no25_25 : ¬ RootedPair 6 25 25)
    (axis : Fin 7) (w : Fin 52 → Word 7) (snake : Ordered (@wordAdj 7) w) :
    count axis w ≠ 1 :=
  q7_one_crossing_of_no_pairs cap (fun h => no26_24 (rooted_pair_swap h)) no25_25 axis w snake
end SnakeCrossingCaps
end
section
namespace SnakeAllCrossings
open SnakeCut SnakeOneCrossing SnakeCrossingCaps
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem actual_walk {n e : Nat} (w : Fin (e+1) → Word n)
    (good : Ordered (@wordAdj n) w) (k offset : Nat) (bound : offset+k ≤ e) :
    ∃ fs, WalkFlips n (w ⟨offset,by omega⟩)
      (List.ofFn fun j : Fin k => w ⟨offset+j.val+1,by omega⟩) fs := by
  induction k generalizing offset with
  | zero => exact ⟨[],by simpa using WalkFlips.nil (w ⟨offset,by omega⟩)⟩
  | succ k ih =>
    obtain ⟨i,step⟩ := (good.2 ⟨offset,by omega⟩ ⟨offset+1,by omega⟩).mpr (.inl rfl)
    have hk : offset+1+k ≤ e := by omega
    obtain ⟨fs,trace⟩ := ih (offset+1) hk
    refine ⟨i.val::fs,?_⟩
    rw [List.ofFn_succ]
    exact WalkFlips.cons i step (by
      have same : (List.ofFn fun j : Fin k => w ⟨offset+j.succ.val+1,by omega⟩) =
          (List.ofFn fun j : Fin k => w ⟨offset+1+j.val+1,by omega⟩) := by
        apply congrArg List.ofFn
        funext j
        apply congrArg w
        exact Fin.ext (by simp; omega)
      simpa only [same, Fin.val_zero, Nat.add_zero] using trace)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem few_crossings (w : Fin 52 → Word 7)
    (good : Ordered (@wordAdj 7) w) : ∃ axis, count axis w ≤ 7 := by
  obtain ⟨fs,walk⟩ := actual_walk w good 51 0 (by decide)
  obtain ⟨axis,low⟩ := q7_walk_crossings walk List.length_ofFn
  refine ⟨axis,?_⟩
  simpa [count, sideSequence, splitWord, swapWord, swapZero, List.map_ofFn] using low
def CaseWitness (c : Nat) :=
  ∃ (axis : Fin 7) (w : Fin 52 → Word 7), Ordered (@wordAdj 7) w ∧ count axis w = c
set_option maxHeartbeats 600000000 in
theorem certificateReduction
    (cap : CapSix) (no26_24 : ¬ RootedPair 6 26 24) (no25_25 : ¬ RootedPair 6 25 25)
    (rest : ∀ c,2 ≤ c → c ≤ 7 → ¬ CaseWitness c) :
    ¬ ∃ w : Fin 52 → Word 7, Ordered (@wordAdj 7) w := by
  rintro ⟨w,ordered⟩
  obtain ⟨axis,low⟩ := few_crossings w ordered
  have not0 := excludes_zero cap axis w ordered
  have not1 := excludes_one cap no26_24 no25_25 axis w ordered
  exact rest (count axis w) (by omega) low ⟨axis,w,ordered,rfl⟩
end SnakeAllCrossings
end
section
namespace SnakeTwoCrossings
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings
structure ThreeRuns (g : Graph V) (a b c : Nat) where
  left : Fin (a+1) → V
  middle : Fin (b+1) → V
  right : Fin (c+1) → V
  leftOrdered : Ordered g left
  middleOrdered : Ordered g middle
  rightOrdered : Ordered g right
  leftOverlap : ∀ i j, left i = middle j ↔ i.val=a ∧ j.val=0
  rightOverlap : ∀ j k, middle j = right k ↔ j.val=b ∧ k.val=0
  separated : ∀ i k, left i ≠ right k ∧ ¬ g (left i) (right k)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem two_change_shape (s : Bool) (xs : List Bool) (h : changes s xs = 2) :
    ∃ a b c, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) s := by
  induction xs generalizing s with
  | nil => simp [changes] at h
  | cons x xs ih =>
    by_cases hx : s=x
    · subst x
      obtain ⟨a,b,c,shape⟩ := ih s (by simpa [changes] using h)
      exact ⟨a+1,b,c,by simp [List.replicate_succ,shape]⟩
    · have other : x = !s := by cases s <;> cases x <;> simp_all
      subst x
      have htail : changes (!s) xs = 1 := by
        have adj : s ≠ !s := by cases s <;> decide
        simp only [changes,adj,if_false] at h
        omega
      obtain ⟨b,c,shape⟩ := one_change_split (!s) xs htail
      exact ⟨0,b,c,by simp [shape,List.replicate_succ]⟩
def atRun {e : Nat} (offset len : Nat) (bound : offset+len ≤ e)
    (i : Fin (len+1)) : Fin (e+1) := ⟨offset+i.val,by omega⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem same_run {V : Type} {g : Graph V} {e len offset : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (bound : offset+len ≤ e) (s : Bool)
    (same : ∀ i : Fin (len+1), (p (atRun offset len bound i)).1=s) :
    Ordered g (fun i : Fin (len+1) => (p (atRun offset len bound i)).2) := by
  constructor
  · intro i j eq
    have all : p (atRun offset len bound i)=p (atRun offset len bound j) :=
      Prod.ext ((same i).trans (same j).symm) eq
    have ix := congrArg (fun j : Fin (e+1) => j.val) (good.1 all)
    change offset+i.val = offset+j.val at ix
    exact Fin.ext (by omega)
  · intro i j
    have rel := good.2 (atRun offset len bound i) (atRun offset len bound j)
    rw [productAdj,same i,same j] at rel
    simp [atRun] at rel
    exact rel.trans (by omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem neighbor_runs {V : Type} {g : Graph V} {e a b offset : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (leftBound : offset+a ≤ e) (rightBound : offset+a+1+b ≤ e)
    (s : Bool)
    (leftSide : ∀ i : Fin (a+1), (p (atRun offset a leftBound i)).1=s)
    (rightSide : ∀ j : Fin (b+1), (p (atRun (offset+a+1) b rightBound j)).1= !s)
    (i : Fin (a+1)) (j : Fin (b+1)) :
    (p (atRun offset a leftBound i)).2 = (p (atRun (offset+a+1) b rightBound j)).2 ↔
      i.val=a ∧ j.val=0 := by
  have rel := good.2 (atRun offset a leftBound i) (atRun (offset+a+1) b rightBound j)
  have diff : s ≠ !s := by cases s <;> decide
  rw [productAdj,leftSide i,rightSide j] at rel
  simp [diff, atRun] at rel
  exact rel.trans (by have hi := i.isLt; omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem apart_runs {V : Type} {g : Graph V} {e a c left right : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (lb : left+a ≤ e) (rb : right+c ≤ e) (gap : left+a+1 < right)
    (s : Bool)
    (sameL : ∀ i : Fin (a+1), (p (atRun left a lb i)).1=s)
    (sameR : ∀ k : Fin (c+1), (p (atRun right c rb k)).1=s)
    (i : Fin (a+1)) (k : Fin (c+1)) :
    (p (atRun left a lb i)).2 ≠ (p (atRun right c rb k)).2 ∧
      ¬ g (p (atRun left a lb i)).2 (p (atRun right c rb k)).2 := by
  have hi := i.isLt
  constructor
  · intro h
    have both : p (atRun left a lb i) = p (atRun right c rb k) :=
      Prod.ext ((sameL i).trans (sameR k).symm) h
    have eq := congrArg (fun j : Fin (e+1) => j.val) (good.1 both)
    change left+i.val = right+k.val at eq
    omega
  · intro h
    have edge : productAdj g (p (atRun left a lb i)) (p (atRun right c rb k)) := by
      rw [productAdj,sameL i,sameR k]
      exact Or.inl ⟨rfl,h⟩
    have v := (good.2 _ _).mp edge
    change left+i.val+1=right+k.val ∨ right+k.val+1=left+i.val at v
    omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem get_side {V : Type} {e : Nat} (p : Fin (e+1) → Bool × V)
    (u : Fin (e+1)) (j : Nat) (hj : j+1=u.val)
    {b : Bool} (lookup : (sideSequence p)[j]? = some b) : (p u).1=b := by
  have h : j<e := by have := u.isLt; omega
  rw [sideSequence,List.getElem?_ofFn,dif_pos h] at lookup
  have eq : (⟨j+1,by omega⟩ : Fin (e+1)) = u := Fin.ext hj
  rw [eq] at lookup
  exact Option.some.inj lookup
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_two {V : Type} {g : Graph V} {e : Nat}
    (p : Fin (e+1) → Bool × V) (good : Ordered (productAdj g) p)
    (two : changes (p 0).1 (sideSequence p) = 2) :
    ∃ a b c : Nat, e=a+b+c+2 ∧ Nonempty (ThreeRuns g a b c) := by
  let side := (p 0).1
  obtain ⟨a,b,c,shape⟩ := two_change_shape side (sideSequence p) two
  have count := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at count
  have lb : 0+a ≤ e := by omega
  have mb : 0+a+1+b ≤ e := by omega
  have rb : (0+a+1)+b+1+c ≤ e := by omega
  let l := fun i => (p (atRun 0 a lb i)).2
  let m := fun j => (p (atRun (0+a+1) b mb j)).2
  let r := fun k => (p (atRun ((0+a+1)+b+1) c rb k)).2
  have leftSide (i : Fin (a+1)) : (p (atRun 0 a lb i)).1=side := by
    cases h : i.val with
    | zero =>
      have eq : atRun 0 a lb i = 0 := Fin.ext (by simp [atRun,h])
      simp [eq,side]
    | succ j =>
      have small : j<a := by have := i.isLt; omega
      apply get_side p _ j (by simp [atRun,h])
      rw [shape,List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp; omega),List.getElem?_replicate,if_pos small]
  have middleSide (j : Fin (b+1)) : (p (atRun (0+a+1) b mb j)).1= !side := by
    apply get_side p _ (a+j.val) (by simp [atRun]; omega)
    have small : a+j.val < a+(b+1) := by have := j.isLt; omega
    rw [shape,List.getElem?_append_left (by simpa using small),
      List.getElem?_append_right (by simp),List.length_replicate]
    have eq : a+j.val-a=j.val := by omega
    rw [eq,List.getElem?_replicate,if_pos j.isLt]
  have rightSide (k : Fin (c+1)) :
      (p (atRun ((0+a+1)+b+1) c rb k)).1=side := by
    apply get_side p _ (a+(b+1)+k.val) (by simp [atRun]; omega)
    rw [shape,List.getElem?_append_right (by simp),List.length_append,
      List.length_replicate,List.length_replicate]
    have eq : a+(b+1)+k.val-(a+(b+1))=k.val := by omega
    rw [eq,List.getElem?_replicate,if_pos k.isLt]
  have rm (k : Fin (c+1)) :
      (p (atRun ((0+a+1)+b+1) c rb k)).1= !(!side) := by rw [rightSide k, Bool.not_not]
  refine ⟨a,b,c,by omega,⟨⟨l,m,r,same_run p good lb side leftSide,
    same_run p good mb (!side) middleSide,same_run p good rb side rightSide,
    neighbor_runs p good lb mb side leftSide middleSide,
    neighbor_runs p good mb rb (!side) middleSide rm,
    apart_runs p good lb rb (by omega) side leftSide rightSide⟩⟩⟩
set_option maxHeartbeats 600000000 in
theorem cube_three_runs {axis : Fin 7} {w : Fin 52 → Word 7}
    (good : Ordered (@wordAdj 7) w) (two : count axis w = 2) :
    ∃ a b c : Nat, a+b+c=49 ∧ Nonempty (ThreeRuns (@wordAdj 6) a b c) := by
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  have order : Ordered (productAdj (@wordAdj 6)) p := by
    constructor
    · intro i j eq
      apply good.1
      have e := congrArg (@joinWord 6) eq
      simp only [p,join_split] at e
      simpa only [swapWord_invol] using congrArg (swapWord axis) e
    · intro i j
      exact (arbitrary_cut_adj axis (w i) (w j)).symm.trans (good.2 i j)
  obtain ⟨a,b,c,len,t⟩ := split_two p order two
  exact ⟨a,b,c,by omega,t⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem middle_bounds {a b c : Nat} (t : ThreeRuns (@wordAdj 6) a b c)
    (cap : CapSix) : 2 ≤ b ∧ b ≤ 26 := by
  let lEnd : Fin (a+1) := ⟨a,by omega⟩
  let mEnd : Fin (b+1) := ⟨b,by omega⟩
  have left := (t.leftOverlap lEnd 0).mpr ⟨rfl,rfl⟩
  have right := (t.rightOverlap mEnd 0).mpr ⟨rfl,rfl⟩
  have equalEnd := (t.separated lEnd 0).1
  have noEdge := (t.separated lEnd 0).2
  refine ⟨?_,cap b t.middle t.middleOrdered⟩
  by_cases zero : b=0
  · have eq : (0 : Fin (b+1)) = mEnd := Fin.ext (by simp [mEnd,zero])
    exact False.elim (equalEnd (left.trans ((congrArg t.middle eq).trans right)))
  · by_cases one : b=1
    · have adj := (t.middleOrdered.2 0 mEnd).mpr (Or.inl (by simp [mEnd,one]))
      rw [←left,right] at adj
      exact False.elim (noEdge adj)
    · omega
def reverse_three {V : Type} {g : Graph V} (sym : Undirected g)
    {a b c : Nat} (t : ThreeRuns g a b c) : ThreeRuns g c b a := by
  refine ⟨fun i => t.right i.rev,fun j => t.middle j.rev,fun k => t.left k.rev,
    reverse_ordered t.rightOrdered,reverse_ordered t.middleOrdered,
    reverse_ordered t.leftOrdered,?_,?_,?_⟩
  · intro i j
    rw [eq_comm,t.rightOverlap]
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega
  · intro j k
    rw [eq_comm,t.leftOverlap]
    have hj := j.isLt
    have hk := k.isLt
    simp only [Fin.val_rev]
    omega
  · intro i k
    exact ⟨fun e => (t.separated k.rev i.rev).1 e.symm,
      fun e => (t.separated k.rev i.rev).2 (sym e)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem needs_only_short_left
    (cap : CapSix)
    (reject : ∀ a b c, a+b+c=49 → a ≤ c → (2 ≤ b ∧ b ≤ 26) →
      a≤26 → c≤26 → ¬ Nonempty (ThreeRuns (@wordAdj 6) a b c)) :
    ¬ CaseWitness 2 := by
  rintro ⟨axis,w,valid,two⟩
  obtain ⟨a,b,c,sum,⟨t⟩⟩ := cube_three_runs valid two
  have left := cap a t.left t.leftOrdered
  have right := cap c t.right t.rightOrdered
  have center := middle_bounds t cap
  by_cases h : a ≤ c
  · exact reject a b c sum h center left right ⟨t⟩
  · exact reject c b a (by omega) (by omega) center right left ⟨reverse_three (wordAdj_sym 6) t⟩
end SnakeTwoCrossings
end
section
namespace SnakeTwoForest
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeTwoCrossings
structure Separate (g : Graph V) (a c : Nat) where
  left : Fin (a+1) → V
  right : Fin (c+1) → V
  leftOrdered : Ordered g left
  rightOrdered : Ordered g right
  apart : ∀ i j, left i ≠ right j ∧ ¬ g (left i) (right j)
def prefixIndex {a c : Nat} (h : a ≤ c) (i : Fin (a+1)) : Fin (c+1) :=
  ⟨i.val,by have := i.isLt; omega⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem prefix_ordered {g : Graph V} {a c : Nat} {f : Fin (c+1) → V}
    (ordered : Ordered g f) (h : a ≤ c) :
    Ordered g (f ∘ prefixIndex h) := by
  constructor
  · intro i j he
    have hi := ordered.1 he
    exact Fin.ext (congrArg (fun k : Fin (c+1) => k.val) hi)
  · intro i j
    exact ordered.2 (prefixIndex h i) (prefixIndex h j)
def truncate {g : Graph V} {a c a' c' : Nat} (w : Separate g a c)
    (ha : a' ≤ a) (hc : c' ≤ c) : Separate g a' c' :=
  ⟨w.left ∘ prefixIndex ha,w.right ∘ prefixIndex hc,
    prefix_ordered w.leftOrdered ha,prefix_ordered w.rightOrdered hc,
    fun i j => w.apart (prefixIndex ha i) (prefixIndex hc j)⟩
set_option maxHeartbeats 600000000 in
theorem cap_from_splits (pathCap : CapSix)
    (excluded : ∀ a c : Nat, a+c=27 → 1 ≤ a → a ≤ c → c≤26 →
      ¬ Nonempty (Separate (@wordAdj 6) a c)) :
    ∀ a c : Nat, Separate (@wordAdj 6) a c → a+c≤26 := by
  intro a c w
  have ha := pathCap a w.left w.leftOrdered
  have hc := pathCap c w.right w.rightOrdered
  by_cases h : a+c≤26
  · exact h
  · let a' := 27-c
    have aPos : 1 ≤ a' := by dsimp [a']; omega
    have aFits : a' ≤ a := by dsimp [a']; omega
    have length : a'+c=27 := by dsimp [a']; omega
    have tr := truncate w aFits (Nat.le_refl c)
    exfalso
    by_cases short : a' ≤ c
    · exact excluded a' c length aPos short hc ⟨tr⟩
    · have cPos : 1 ≤ c := by omega
      exact excluded c a' (by omega) cPos (by omega) (by omega)
        ⟨⟨tr.right,tr.left,tr.rightOrdered,tr.leftOrdered,fun i j =>
          ⟨fun e => (tr.apart j i).1 e.symm,fun e =>
            (tr.apart j i).2 (wordAdj_sym 6 e)⟩⟩⟩
set_option maxHeartbeats 600000000 in
theorem central_four_choices (pathCap : CapSix)
    (forestCap : ∀ a c : Nat, Separate (@wordAdj 6) a c → a+c≤26)
    (a b c : Nat) (total : a+b+c=49)
    (triplet : ThreeRuns (@wordAdj 6) a b c) : 23 ≤ b ∧ b≤26 := by
  have mid := pathCap b triplet.middle triplet.middleOrdered
  have outside := forestCap a c ⟨triplet.left,triplet.right,triplet.leftOrdered,
    triplet.rightOrdered,triplet.separated⟩
  omega
end SnakeTwoForest
end
section
namespace SnakePairSymmetry
open SnakeCut SnakeOneCrossing
def swapIdx {n : Nat} (i j k : Fin n) : Fin n :=
  if k=i then j else if k=j then i else k
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swapIdx_invol {n : Nat} (i j k : Fin n) :
    swapIdx i j (swapIdx i j k) = k := by
  by_cases h : i=j
  · subst j; by_cases e : k=i <;> simp [swapIdx,e]
  · by_cases ki : k=i
    · subst k; simp [swapIdx,Ne.symm h]
    · by_cases kj : k=j
      · subst k; simp [swapIdx,Ne.symm h]
      · simp [swapIdx,ki,kj]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swapIdx_inj {n : Nat} (i j : Fin n) : Function.Injective (swapIdx i j) := by
  intro x y he
  simpa only [swapIdx_invol] using congrArg (swapIdx i j) he
def swap {n : Nat} (i j : Fin n) (w : Word n) : Word n :=
  fun k => w (swapIdx i j k)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swap_invol {n : Nat} (i j : Fin n) (w : Word n) :
    swap i j (swap i j w) = w := by
  funext k
  simp [swap,swapIdx_invol]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swap_flip {n : Nat} (i j : Fin n) {a b : Word n} {k : Fin n}
    (h : FlipAt a b k) : FlipAt (swap i j a) (swap i j b) (swapIdx i j k) := by
  constructor
  · simpa [swap,swapIdx_invol] using h.1
  · intro t neq
    apply h.2
    intro e
    apply neq
    apply swapIdx_inj i j
    simpa only [swapIdx_invol] using e
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem swap_preserves_adjacency {n : Nat} (i j : Fin n) (a b : Word n) :
    wordAdj (swap i j a) (swap i j b) ↔ wordAdj a b := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨swapIdx i j k,?_⟩
    simpa only [swap_invol] using swap_flip i j h
  · rintro ⟨k,h⟩
    exact ⟨_,swap_flip i j h⟩
def useBelow {n : Nat} (u : Nat) (w : Word n) : Prop :=
  ∀ t : Fin n, u ≤ t.val → w t = false
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem unused_swap_fixed {n u : Nat} (i j : Fin n)
    (hu : u ≤ i.val) (hv : u ≤ j.val) {w : Word n} (h : useBelow u w) :
    swap i j w = w := by
  funext k
  by_cases ki : k=i
  · subst k
    simp [swap,swapIdx,h i hu,h j hv]
  · by_cases kj : k=j
    · subst k
      simp [swap,swapIdx,ki,h i hu,h j hv]
    · simp [swap,swapIdx,ki,kj]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem introduce_axis {n u : Nat} {a b : Word n} {k : Fin n} (h : FlipAt a b k) :
    ∃ (f : Word n → Word n) (i : Fin n), i.val ≤ u ∧
      (∀ z, useBelow u z → f z=z) ∧ FlipAt (f a) (f b) i ∧
      Function.Injective f ∧ (∀ x y, wordAdj (f x) (f y) ↔ wordAdj x y) := by
  by_cases old : k.val ≤ u
  · exact ⟨id,k,old,fun _ _ => rfl,h,fun _ _ h => h,fun _ _ => Iff.rfl⟩
  · let j : Fin n := ⟨u,by have B := k.isLt; omega⟩
    have hj : j.val ≤ k.val := by change u ≤ k.val; omega
    refine ⟨swap k j,j,Nat.le_refl _,fun _ hz => unused_swap_fixed k j hj (Nat.le_refl _) hz,?_,?_,?_⟩
    · simpa [swapIdx] using swap_flip k j h
    · intro x y eq
      simpa only [swap_invol] using congrArg (swap k j) eq
    · exact swap_preserves_adjacency k j
set_option maxHeartbeats 600000000 in
theorem common_renaming {n a b : Nat} {f : Word n → Word n}
    (inj : Function.Injective f) (adj : ∀ x y, wordAdj (f x) (f y) ↔ wordAdj x y)
    (l : Fin (a+1) → Word n) (r : Fin (b+1) → Word n)
    (hl : Ordered (@wordAdj n) l) (hr : Ordered (@wordAdj n) r)
    (overlap : ∀ i j, l i = r j ↔ i.val=0 ∧ j.val=0) :
    Ordered (@wordAdj n) (fun i => f (l i)) ∧
    Ordered (@wordAdj n) (fun j => f (r j)) ∧
    ∀ i j, f (l i) = f (r j) ↔ i.val=0 ∧ j.val=0 := by
  refine ⟨⟨fun _ _ h => hl.1 (inj h), fun i j => (adj _ _).trans (hl.2 i j)⟩,
    ⟨fun _ _ h => hr.1 (inj h), fun i j => (adj _ _).trans (hr.2 i j)⟩,?_⟩
  intro i j
  exact (Iff.intro (fun he => inj he) (congrArg f)).trans (overlap i j)
end SnakePairSymmetry
end
section
namespace SnakeJointNormal
open SnakeCut SnakePairSymmetry SnakeOneCrossing
def Isometry {n : Nat} (f : Word n → Word n) : Prop :=
  Function.Injective f ∧ ∀ x y, wordAdj (f x) (f y) ↔ wordAdj x y
def AdjSeq {n : Nat} : Word n → List (Word n) → Prop
  | _,[] => True
  | a,b::bs => wordAdj a b ∧ AdjSeq b bs
def NormalSeq {n : Nat} : Nat → Word n → List (Word n) → Prop
  | _,_,[] => True
  | used,a,b::bs => ∃ i : Fin n, i.val ≤ used ∧
      FlipAt a b i ∧ NormalSeq (max (i.val+1) used) b bs
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem adjacency_map {n : Nat} {a : Word n} {xs : List (Word n)}
    {f : Word n → Word n} (iso : Isometry f) (adj : AdjSeq a xs) :
    AdjSeq (f a) (xs.map f) := by
  induction xs generalizing a with
  | nil => trivial
  | cons b bs ih => exact ⟨(iso.2 a b).mpr adj.1, ih adj.2⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem used_mono {n : Nat} {u v : Nat} {x : Word n}
    (h : u ≤ v) (support : useBelow u x) : useBelow v x :=
  fun i hi => support i (Nat.le_trans h hi)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem next_support {n u : Nat} {a b : Word n} {i : Fin n}
    (first : useBelow u a) (flip : FlipAt a b i) :
    useBelow (max (i.val+1) u) b := by
  intro t ht
  have not_i : t ≠ i := by
    intro e
    subst t
    have hh : i.val+1 ≤ i.val := Nat.le_trans (Nat.le_max_left ..) ht
    omega
  exact (flip.2 t not_i).symm.trans (first t (Nat.le_trans (Nat.le_max_right ..) ht))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem normal_form {n : Nat} (xs : List (Word n)) (u : Nat) (a : Word n)
    (ha : useBelow u a) (path : AdjSeq a xs) :
    ∃ f : Word n → Word n,
      Isometry f ∧ (∀ z, useBelow u z → f z=z) ∧ NormalSeq u (f a) (xs.map f) := by
  cases xs with
  | nil =>
    exact ⟨id,⟨fun _ _ h => h,fun _ _ => Iff.rfl⟩,fun _ _ => rfl,trivial⟩
  | cons b bs =>
    obtain ⟨i,flip⟩ := path.1
    obtain ⟨f,j,juse,fix,move,inj,iso⟩ := introduce_axis (u := u) flip
    have ia : Isometry f := ⟨inj,iso⟩
    have suppA : useBelow u (f a) := by simpa only [fix a ha] using ha
    have suppB := next_support suppA move
    obtain ⟨g,ig,gfix,normalTail⟩ := normal_form (bs.map f) (max (j.val+1) u) (f b) suppB
      (adjacency_map ia path.2)
    refine ⟨g∘f,⟨ig.1.comp ia.1,fun x y => (ig.2 (f x) (f y)).trans (ia.2 x y)⟩,?_ ,?_⟩
    · intro z hz
      change g (f z) = z
      rw [fix z hz,gfix z (used_mono (Nat.le_max_right ..) hz)]
    · change ∃ i : Fin n, i.val ≤ u ∧ FlipAt (g (f a)) (g (f b)) i ∧
        NormalSeq (max (i.val+1) u) (g (f b)) (bs.map (g∘f))
      refine ⟨j,juse,?_ ,?_⟩
      · rw [gfix (f a) (used_mono (Nat.le_max_right ..) suppA),gfix (f b) suppB]
        exact move
      · simpa only [List.map_map] using normalTail
termination_by xs.length
decreasing_by subst_vars; simp
def translate {n : Nat} (root w : Word n) : Word n := fun i => (w i).xor (root i)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem translate_root {n : Nat} (r : Word n) : translate r r = (fun _ => false) := by
  funext i
  simp [translate]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem translate_isometry {n : Nat} (r : Word n) : Isometry (translate r) := by
  have bitInj (i : Fin n) : Function.Injective (fun b : Bool => b.xor (r i)) := by
    intro a b h
    cases hr : r i <;> cases a <;> cases b <;> simp_all
  constructor
  · intro a b h
    funext i
    exact bitInj i (congrFun h i)
  · intro a b
    constructor
    · rintro ⟨i,ne,other⟩
      exact ⟨i,fun eq => ne (by simp [translate,eq]),
        fun k h => bitInj k (other k h)⟩
    · rintro ⟨i,ne,other⟩
      exact ⟨i,fun eq => ne (bitInj i eq),
        fun k h => by simp [translate,other k h]⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem root_and_normalize {n : Nat} (r : Word n) (xs : List (Word n))
    (path : AdjSeq r xs) :
    ∃ f : Word n → Word n, Isometry f ∧ f r = (fun _ => false) ∧
      NormalSeq 0 (f r) (xs.map f) := by
  have tr := translate_isometry r
  have rootSupport : useBelow 0 (translate r r) := by
    rw [translate_root]; exact fun _ _ => rfl
  obtain ⟨g,ig,fix,hn⟩ := normal_form (xs.map (translate r)) 0 (translate r r)
    rootSupport (adjacency_map tr path)
  refine ⟨g∘translate r,⟨ig.1.comp tr.1,fun x y => (ig.2 _ _).trans (tr.2 x y)⟩,?_,?_⟩
  · change g (translate r r) = _
    rw [fix _ rootSupport,translate_root]
  · simpa only [List.map_map,Function.comp_apply] using hn
end SnakeJointNormal
end
section
namespace SPP
def oneBit (x : Nat) := 1 <<< x
def popByte (x : Nat) : Nat :=
  (0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 >>> (4 * (x % 256))) % 16
def popBytes : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => popByte x + popBytes k (x >>> 8)
def parity (d x : Nat) : Bool :=
  (List.range d).foldl (fun p i => p.xor (x.testBit i)) false
structure Config where
  dim : Nat
  all : Nat
  adj : Array Nat
  odd : Nat
  even : Nat
  grid : List (Nat × Nat)
  bytes : Nat
deriving DecidableEq
def configure (n : Nat) : Config :=
  let vs := List.range (2^n)
  let all := 2^(2^n)-1
  let odd := vs.foldl (fun m v => if parity n v then m ||| oneBit v else m) 0
  let adj := vs.map (fun v => (List.range n).foldl
    (fun m i => m ||| oneBit (v ^^^ (2^i))) 0)
  let grid := (List.range n).map fun i =>
    (2^i,vs.foldl (fun m v => if v.testBit i then m else m ||| oneBit v) 0)
  ⟨n,all,adj.toArray,odd,all ^^^ odd,grid,(2^n+7)/8⟩
def parityBudget (cfg : Config) (x free rem : Nat) : Bool :=
  let color := cfg.odd.testBit x
  let me := if color then cfg.odd else cfg.even
  let other := if color then cfg.even else cfg.odd
  (rem/2 ≤ popBytes cfg.bytes (free &&& me)) &&
    ((rem+1)/2 ≤ popBytes cfg.bytes (free &&& other))
def spread (cfg : Config) (x free : Nat) : Nat → Nat → Nat
  | 0,reach => reach
  | fuel+1,reach =>
    let grow := cfg.grid.foldl (fun acc (d,grid) =>
      acc ||| ((reach &&& grid) <<< d) ||| ((reach &&& (cfg.all ^^^ grid)) >>> d)) reach
    let ext := (grow &&& free) ||| oneBit x
    if ext=reach then reach else spread cfg x free fuel ext
def second (cfg : Config) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,x,free =>
    if !parityBudget cfg x free (k+1) then false
    else if (k+1)%4=0 &&
        !parityBudget cfg x ((spread cfg x free (2^cfg.dim) (oneBit x)) &&& free) (k+1) then false
    else
      let keep := free &&& (cfg.all ^^^ cfg.adj[x]!)
      (List.range cfg.dim).any fun i =>
        let y := x ^^^ 2^i
        free.testBit y && second cfg k y keep
structure State where
  x : Nat
  free : Nat
  selected : Nat
  used : Nat
deriving Repr, Inhabited, DecidableEq
def starting (cfg : Config) : State :=
  ⟨0,cfg.all ^^^ 1,1,0⟩
def next (cfg : Config) (s : State) : List State :=
  let keep := s.free &&& (cfg.all ^^^ cfg.adj[s.x]!)
  (List.range (min cfg.dim (s.used+1))).filterMap fun i =>
    let y := s.x ^^^ 2^i
    if s.free.testBit y then
      some ⟨y,keep,s.selected ||| oneBit y,max (i+1) s.used⟩
    else none
def candidates (cfg : Config) : Nat → State → List Nat
  | 0,s => [s.selected]
  | k+1,s =>
    if parityBudget cfg s.x s.free (k+1) then
      (next cfg s).flatMap (candidates cfg k)
    else []
def passes (cfg : Config) (otherLen mask : Nat) : Bool :=
  !second cfg otherLen 0 (cfg.all ^^^ mask)
def runPair (dim leftLen rightLen : Nat) : Nat × Bool :=
  let cfg := configure dim
  let masks := candidates cfg leftLen (starting cfg)
  (masks.length,masks.all (passes cfg rightLen))
end SPP
end
section
namespace SnakePairClosure
open SnakeCut SPP
def legalEdge (cfg : Config) (free : Nat) : Graph Nat :=
  fun u v => u < 2^cfg.dim ∧ ∃ i < cfg.dim, v = u ^^^ 2^i ∧ free.testBit v = true
def closedMask (cfg : Config) (start free region : Nat) : Bool :=
  region.testBit start &&
    (List.range (2^cfg.dim)).all fun u =>
      !region.testBit u || (List.range cfg.dim).all fun i =>
        let v := u ^^^ 2^i
        !free.testBit v || region.testBit v
set_option maxHeartbeats 600000000 in
theorem closedMask_sound (cfg : Config) (start free region : Nat)
    (cert : closedMask cfg start free region = true) {goal : Nat}
    (route : Reach (legalEdge cfg free) start goal) :
    region.testBit goal = true := by
  have closed := Bool.and_eq_true_iff.mp cert
  have step {u v} (edge : legalEdge cfg free u v) (inside : region.testBit u = true) :
      region.testBit v = true := by
    obtain ⟨hu,i,hi,rfl,hf⟩ := edge
    have atU := List.all_eq_true.mp closed.2 u (List.mem_range.mpr hu)
    rw [inside] at atU
    simp only [Bool.not_true,Bool.false_or] at atU
    have atI := List.all_eq_true.mp atU i (List.mem_range.mpr hi)
    simpa only [hf,Bool.not_true,Bool.false_or] using atI
  have lifts {a b} (walk : Reach (legalEdge cfg free) a b) :
      region.testBit a = true → region.testBit b = true := by
    induction walk with
    | refl _ => exact id
    | edge h => exact step h
    | trans _ _ ha hb => exact fun startOfRoute => hb (ha startOfRoute)
  exact lifts route closed.1
def guardedRegion (cfg : Config) (start free proposal : Nat) : Nat :=
  if closedMask cfg start free proposal then proposal else cfg.all
end SnakePairClosure
end
section
namespace SnakePairCounts
open SPP
def countBits (x n : Nat) : Nat := (List.range n).countP fun i => x.testBit i
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem byteTable : ∀ x : Fin 256, popByte x.val = countBits x.val 8 := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem popByte_exact (x : Nat) : popByte x = countBits x 8 := by
  let y : Fin 256 := ⟨x%256,Nat.mod_lt _ (by decide)⟩
  calc
    popByte x = popByte y.val := by simp [popByte,y,Nat.mod_mod]
    _ = countBits y.val 8 := byteTable y
    _ = countBits x 8 := by
      apply List.countP_congr
      intro i hi
      have small := List.mem_range.mp hi
      change (x % 2^8).testBit i = true ↔ x.testBit i = true
      rw [Nat.testBit_mod_two_pow]
      simp [small]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem popBytes_exact (k x : Nat) : popBytes k x = countBits x (8*k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [popBytes,popByte_exact,ih,Nat.mul_succ,Nat.add_comm (8*k)]
    simp only [countBits,List.range_add,List.countP_append,List.countP_map]
    congr 1
    apply List.countP_congr
    intro i _
    simp only [Function.comp_apply,Nat.testBit_shiftRight]
end SnakePairCounts
end
section
namespace LeftToSolvePilot
def Alternates : Bool → List Bool → Prop
  | _, [] => True
  | c, x :: xs => x = !c ∧ Alternates x xs
def countColor (c : Bool) : List Bool → Nat
  | [] => 0
  | x :: xs => (if x = c then 1 else 0) + countColor c xs
set_option maxHeartbeats 600000000 in
theorem colorBudget (c : Bool) (xs : List Bool) (h : Alternates c xs) :
    countColor (!c) xs = (xs.length + 1) / 2 ∧
    countColor c xs = xs.length / 2 := by
  induction xs generalizing c with
  | nil => simp [countColor]
  | cons x xs ih =>
    change (x = !c ∧ Alternates x xs) at h
    obtain ⟨rfl, ht⟩ := h
    have hh := ih (!c) ht
    cases c <;> simp [countColor] at hh ⊢ <;> omega
set_option maxHeartbeats 600000000 in
theorem countColor_sublist {a b : List Bool} (c : Bool) (h : a.Sublist b) :
    countColor c a ≤ countColor c b := by
  induction h with
  | slnil => simp [countColor]
  | cons z h ih => simp only [countColor]; omega
  | cons_cons z h ih => simp only [countColor]; omega
set_option maxHeartbeats 600000000 in
theorem colorCut_sound (c : Bool) (tail available : List Bool)
    (h : Alternates c tail) (alloc : tail.Sublist available) :
    (tail.length + 1) / 2 ≤ countColor (!c) available ∧
    tail.length / 2 ≤ countColor c available := by
  obtain ⟨h₁, h₂⟩ := colorBudget c tail h
  exact ⟨h₁ ▸ countColor_sublist (!c) alloc, h₂ ▸ countColor_sublist c alloc⟩
def parity : Nat → Nat → Bool
  | 0, _ => false
  | n+1, x => (x.testBit n).xor (parity n x)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem parity_xor (n x y : Nat) :
    parity n (x ^^^ y) = (parity n x).xor (parity n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity, Nat.testBit_xor, ih]
    cases x.testBit n <;> cases y.testBit n <;>
      cases parity n x <;> cases parity n y <;> rfl
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem parity_power (n i : Nat) :
    parity n (2^i) = decide (i < n) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    simp only [parity, Nat.testBit_two_pow, ih]
    rcases Nat.lt_trichotomy i n with h | h | h
    · simp [Nat.ne_of_lt h, h, Nat.lt_succ_of_lt h]
    · subst i
      simp
    · simp [Nat.ne_of_gt h, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.not_lt.mpr h]
def singleFlip (n x y : Nat) : Bool :=
  (List.range n).any (fun i => x ^^^ (1 <<< i) == y)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem singleFlip_changesParity {n x y : Nat} (h : singleFlip n x y = true) :
    parity n y = !(parity n x) := by
  obtain ⟨i, hi, hxy⟩ := List.any_eq_true.mp h
  have hi' := List.mem_range.mp hi
  have hxy' : x ^^^ (1 <<< i) = y := beq_iff_eq.mp hxy
  rw [← hxy', Nat.shiftLeft_eq, Nat.one_mul, parity_xor, parity_power]
  simp [hi']
def induced (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    match xs with
    | [] => x < 2^n
    | y :: ys =>
      x < 2^n && singleFlip n x y &&
        ys.all (fun z => x != z && !singleFlip n x z) &&
        induced n xs
def q3Witness : List Nat := [0,1,3,7,6]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q3Witness_checked :
    induced 3 q3Witness = true ∧ q3Witness.length = 5 := by decide
def q7Witness : List Nat := [0,1,3,7,6,14,12,13,29,25,27,26,18,50,51,49,53,37,36,100,68,69,85,81,80,88,72,73,75,79,95,94,86,118,119,103,99,98,106,122,123,121,125,124,60,56,40,41,43,47,63]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7Witness_checked :
    induced 7 q7Witness = true ∧ q7Witness.length = 51 := by decide
def allowed (n x y : Nat) (prev : List Nat) : Bool :=
  y < 2^n && singleFlip n x y && prev.all (fun z => z != y && !singleFlip n z y)
inductive Extends (n : Nat) : Nat → Nat → List Nat → Prop where
  | done (x prev) : Extends n 0 x prev
  | step {k x y prev} : allowed n x y prev = true →
      Extends n k y (x :: prev) → Extends n (k + 1) x prev
def search (n : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | k + 1, x, prev => (List.range (2^n)).any
      (fun y => allowed n x y prev && search n k y (x :: prev))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem search_correct (n k x : Nat) (prev : List Nat) :
    search n k x prev = true ↔ Extends n k x prev := by
  induction k generalizing x prev with
  | zero => constructor
            · intro _
              exact .done x prev
            · intro _
              rfl
  | succ k ih =>
    rw [search, List.any_eq_true]
    constructor
    · rintro ⟨y, _, hy⟩
      obtain ⟨ha, hh⟩ := Bool.and_eq_true_iff.mp hy
      exact .step ha ((ih y (x :: prev)).mp hh)
    · intro h
      cases h with
      | @step _ _ y _ ha ht =>
        have hy : y < 2^n := by
          simp [allowed] at ha
          exact ha.1.1
        exact ⟨y, List.mem_range.mpr hy,
          Bool.and_eq_true_iff.mpr ⟨ha, (ih y (x :: prev)).mpr ht⟩⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem noFiveFromZero : ¬ Extends 3 5 0 [] := by
  intro h
  have hh := (search_correct 3 5 0 []).mpr h
  have no : search 3 5 0 [] = false := by decide
  rw [no] at hh
  contradiction
end LeftToSolvePilot
end
section
namespace SnakePairParity
open SPP SnakePairCounts LeftToSolvePilot
def color (x : Nat) : Bool := (configure 6).odd.testBit x
def palette (b : Bool) : Nat := if b then (configure 6).odd else (configure 6).even
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem palette_lookup : ∀ v : Fin 64, ∀ b : Bool,
    (palette b).testBit v.val = (color v.val == b) := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem color_lookup : ∀ v : Fin 64, color v.val = LeftToSolvePilot.parity 6 v.val := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem count_filtered (xs : List Nat) (b : Bool) :
    countColor b (xs.map color) = (xs.filter fun x => color x == b).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : color x = b <;> simp [countColor,List.filter_cons,e,ih,Nat.add_comm]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem fits_color (xs : List Nat) (free : Nat) (b : Bool)
    (nd : xs.Nodup) (fits : ∀ v ∈ xs, v < 64 ∧ free.testBit v = true) :
    countColor b (xs.map color) ≤ countBits (free &&& palette b) 64 := by
  rw [count_filtered,countBits,List.countP_eq_length_filter]
  apply (nd.sublist (List.filter_sublist)).length_le_of_subset
  intro v hv
  obtain ⟨hx,correct⟩ := List.mem_filter.mp hv
  have bounds := fits v hx
  refine List.mem_filter.mpr ⟨List.mem_range.mpr bounds.1,?_⟩
  rw [Nat.testBit_and,bounds.2]
  simpa only [Bool.true_and,palette_lookup ⟨v,bounds.1⟩ b] using correct
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem budget_sound (x free : Nat) (xs : List Nat)
    (nd : xs.Nodup) (fit : ∀ v ∈ xs, v < 64 ∧ free.testBit v = true)
    (alt : Alternates (color x) (xs.map color)) :
    parityBudget (configure 6) x free xs.length = true := by
  have c0 := fits_color xs free (color x) nd fit
  have c1 := fits_color xs free (!color x) nd fit
  obtain ⟨n1,n0⟩ := colorBudget (color x) (xs.map color) alt
  simp only [List.length_map] at n0 n1
  rw [n0] at c0
  rw [n1] at c1
  simp only [parityBudget,Bool.and_eq_true,decide_eq_true_eq]
  have cfgBytes : (configure 6).bytes = 8 := rfl
  rw [cfgBytes,popBytes_exact,popBytes_exact]
  constructor
  · exact c0
  · change (xs.length+1)/2 ≤ countBits (free &&&
      (if color x then (configure 6).even else (configure 6).odd)) 64
    have e : palette (!color x) = (if color x then (configure 6).even else (configure 6).odd) := by
      cases color x <;> rfl
    simpa only [e] using c1
end SnakePairParity
end
section
namespace SnakePairSecond
open SnakeCut SPP SnakePairClosure SnakePairParity LeftToSolvePilot
def cfg := configure 6
def trim (x free : Nat) := free &&& (cfg.all ^^^ cfg.adj[x]!)
def Good (x free : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ (∀ v ∈ xs, v < 64 ∧ free.testBit v = true) ∧
    Alternates (color x) (xs.map color)
inductive Tail : Nat → Nat → List Nat → Prop
  | nil (x free : Nat) : Tail x free []
  | cons {x free y : Nat} {xs : List Nat} (i : Nat) (bound : i < 6)
      (xBound : x < 64) (step : y = x ^^^ 2^i)
      (good : Good x free (y::xs))
      (rest : Tail y (trim x free) xs) : Tail x free (y::xs)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem trace_reaches {x free : Nat} {xs : List Nat} (tail : Tail x free xs) :
    ∀ y ∈ xs, Reach (legalEdge cfg free) x y := by
  induction tail with
  | nil => simp
  | @cons x free y xs i b h step good _ ih =>
    intro z member
    have go : legalEdge cfg free x y := ⟨h,i,b,step,(good.2.1 y (by simp)).2⟩
    rcases List.mem_cons.mp member with rfl | rest
    · exact .edge go
    · apply Reach.trans (.edge go)
      apply (ih z rest).mono
      intro a b e
      obtain ⟨ha,j,bj,eq,fit⟩ := e
      have pf : free.testBit b = true := by
        simp only [trim,Nat.testBit_and,Bool.and_eq_true] at fit
        exact fit.1
      exact ⟨ha,j,bj,eq,pf⟩
def safeSecond : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,x,free =>
    if !parityBudget cfg x free (k+1) then false
    else
      let region := spread cfg x free 64 (oneBit x)
      if (k+1)%4=0 &&
          !parityBudget cfg x (region &&& free) (k+1) &&
            closedMask cfg x free region then false
      else
        (List.range 6).any fun i =>
          let y := x ^^^ 2^i
          free.testBit y && safeSecond k y (trim x free)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem safeSecond_complete {x free : Nat} {xs : List Nat} (tail : Tail x free xs) :
    safeSecond xs.length x free = true := by
  induction tail with
  | nil => rfl
  | @cons x free y xs i bound xb move good tail ih =>
    have ok := budget_sound x free (y::xs) good.1 good.2.1 good.2.2
    simp only [List.length_cons] at ok
    have hfree := (good.2.1 y (by simp)).2
    let region := spread cfg x free 64 (oneBit x)
    have noPrune : ((xs.length+1)%4=0 &&
        !parityBudget cfg x (region &&& free) (xs.length+1) &&
          closedMask cfg x free region) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨bad,cl⟩ := Bool.and_eq_true_iff.mp h
      have ok₂ := budget_sound x (region &&& free) (y::xs) good.1 (by
        intro v hv
        have bounds := good.2.1 v hv
        have reach := trace_reaches (Tail.cons i bound xb move good tail) v hv
        have marked := closedMask_sound cfg x free region cl reach
        exact ⟨bounds.1,by simp [Nat.testBit_and,marked,bounds.2]⟩) good.2.2
      have wrong := (Bool.and_eq_true_iff.mp bad).2
      simp only [List.length_cons] at ok₂
      change parityBudget cfg x (region &&& free) (xs.length+1) = true at ok₂
      rw [ok₂] at wrong
      contradiction
    change safeSecond (xs.length+1) x free = true
    unfold safeSecond
    change (if !parityBudget cfg x free (xs.length+1) then false
      else if ((xs.length+1)%4=0 &&
          !parityBudget cfg x (region &&& free) (xs.length+1) &&
            closedMask cfg x free region) then false
      else (List.range 6).any (fun i => free.testBit (x ^^^ 2^i) &&
        safeSecond xs.length (x ^^^ 2^i) (trim x free))) = true
    change parityBudget cfg x free (xs.length+1) = true at ok
    rw [ok,noPrune]
    simp only [Bool.not_true,Bool.false_eq_true,if_false,List.any_eq_true]
    exact ⟨i,List.mem_range.mpr bound,by simpa only [←move,hfree,ih, Bool.true_and]⟩
end SnakePairSecond
end
section
namespace SnakePairTail
open SPP SnakePairSecond SnakePairParity LeftToSolvePilot
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem oneBitTest (x y : Nat) : (oneBit x).testBit y = decide (x=y) := by
  simp [oneBit,Nat.shiftLeft_eq,Nat.testBit_two_pow]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem bitFoldTest (xs : List Nat) (acc y : Nat) :
    (xs.foldl (fun m x => m ||| oneBit x) acc).testBit y =
      (acc.testBit y || xs.any (fun x => x==y)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,oneBitTest,List.any_cons]
    simp only [BEq.beq, Bool.or_assoc]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem indexFoldTest (xs : List Nat) (f : Nat → Nat) (acc y : Nat) :
    (xs.foldl (fun m x => m ||| oneBit (f x)) acc).testBit y =
      (acc.testBit y || xs.any (fun x => f x==y)) := by
  have h : xs.foldl (fun m x => m ||| oneBit (f x)) acc =
      (xs.map f).foldl (fun m x => m ||| oneBit x) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih => exact ih _
  rw [h,bitFoldTest,List.any_map]
  rfl
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem neighbors_exact {x y : Nat} (hx : x<64) :
    (cfg.adj[x]!).testBit y = singleFlip 6 x y := by
  have adjAt : cfg.adj[x]! =
      (List.range 6).foldl (fun m i => m ||| oneBit (x ^^^ 2^i)) 0 := by
    unfold cfg configure
    have h : x < (((List.range (2^6)).map (fun v =>
      (List.range 6).foldl (fun m i => m ||| oneBit (v ^^^ 2^i)) 0)).toArray).size := by
      simpa using hx
    simp [getElem!_pos,h,List.getElem_range,List.getElem?_range hx]
  rw [adjAt,indexFoldTest]
  simp [singleFlip,Nat.shiftLeft_eq]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem remains_free {x y free : Nat} (hx : x<64) (hy : y<64)
    (hf : free.testBit y = true) (no : singleFlip 6 x y=false) :
    (trim x free).testBit y = true := by
  have all : cfg.all.testBit y = true := by
    change ((2^64)-1).testBit y = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hy
  simp only [trim,Nat.testBit_and,hf,Nat.testBit_xor,all,neighbors_exact hx,no]
  decide
def InducedSuffix : Nat → List Nat → Prop
  | _,[] => True
  | x,y::ys =>
    singleFlip 6 x y = true ∧ (∀ v ∈ ys, singleFlip 6 x v=false) ∧ InducedSuffix y ys
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem induced_alternates {x : Nat} {xs : List Nat} (h : InducedSuffix x xs)
    (hx : x<64) (bound : ∀ v ∈ xs, v<64) :
    Alternates (color x) (xs.map color) := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    have hy := bound y (by simp)
    have hFlip := singleFlip_changesParity h.1
    constructor
    · rw [color_lookup ⟨y,hy⟩, color_lookup ⟨x,hx⟩]
      exact hFlip
    · exact ih h.2.2 hy (fun z hz => bound z (by simp [hz]))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem suffix_has_trace {x free : Nat} {xs : List Nat}
    (hx : x<64) (route : InducedSuffix x xs) (nodup : xs.Nodup)
    (fit : ∀ v ∈ xs, v<64 ∧ free.testBit v = true) :
    Tail x free xs := by
  induction xs generalizing x free with
  | nil => exact .nil _ _
  | cons y ys ih =>
    have adj := route.1
    obtain ⟨i,hi,move⟩ := List.any_eq_true.mp adj
    have iv := List.mem_range.mp hi
    have value : y = x ^^^ 2^i := by simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mp move).symm
    have alt := induced_alternates route hx (fun v hv => (fit v hv).1)
    apply Tail.cons i iv hx value ⟨nodup,fit,alt⟩
    apply ih (fit y (by simp)).1 route.2.2 (List.nodup_cons.mp nodup).2
    intro v hv
    have old := fit v (by simp [hv])
    exact ⟨old.1,remains_free hx old.1 old.2 (route.2.1 v hv)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem safeSecond_accepts_induced {x free : Nat} {xs : List Nat}
    (hx : x<64) (route : InducedSuffix x xs) (nodup : xs.Nodup)
    (fit : ∀ v ∈ xs, v<64 ∧ free.testBit v = true) :
    safeSecond xs.length x free=true :=
  safeSecond_complete (suffix_has_trace hx route nodup fit)
end SnakePairTail
end
section
namespace SnakePairFirst
open SPP SnakePairSecond SnakePairParity SnakePairTail
def drawn : List Nat → Nat
  | [] => 0
  | x::xs => oneBit x ||| drawn xs
inductive NormalTail : Nat → Nat → List Nat → Prop
  | nil (used x : Nat) : NormalTail used x []
  | cons {used x y : Nat} {ys : List Nat} (i : Nat)
      (bound : i < 6) (canonical : i ≤ used)
      (flip : y = x ^^^ 2^i) (rest : NormalTail (max (i+1) used) y ys) :
      NormalTail used x (y::ys)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem normal_candidates {x free used selected : Nat} {xs : List Nat}
    (route : Tail x free xs) (normal : NormalTail used x xs) :
    selected ||| drawn xs ∈ candidates cfg xs.length ⟨x,free,selected,used⟩ := by
  induction normal generalizing free selected with
  | nil => simp [drawn,candidates]
  | @cons used x y ys i bound canonical flip nrm ih =>
    cases route with
    | @cons _ _ _ _ j hj xb step good tail =>
      have bud := budget_sound x free (y::ys) good.1 good.2.1 good.2.2
      change parityBudget cfg x free (ys.length+1) = true at bud
      have stepGood := (good.2.1 y (by simp)).2
      simp only [List.length_cons,candidates,bud,if_true,List.mem_flatMap]
      refine ⟨⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩,?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i,?_,?_⟩
        · apply List.mem_range.mpr
          change i < min 6 (used+1)
          omega
        · simp [flip.symm,stepGood,next,trim]
      · simpa only [drawn,Nat.or_assoc] using (ih tail (selected := selected ||| oneBit y))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem all_candidates_required {xs : List Nat} (trace : Tail 0 (starting cfg).free xs)
    (norm : NormalTail 0 0 xs) :
    (1 ||| drawn xs) ∈ candidates cfg xs.length (starting cfg) :=
  normal_candidates trace norm
end SnakePairFirst
end
section
namespace SnakePairLink
open SPP SnakePairSecond SnakePairTail SnakePairFirst
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem drawn_spec (p : List Nat) (x : Nat) :
    (drawn p).testBit x = true ↔ x ∈ p := by
  induction p with
  | nil => simp [drawn]
  | cons h p ih =>
    simp only [drawn,Nat.testBit_or,Bool.or_eq_true,oneBitTest,decide_eq_true_eq,ih,List.mem_cons]
    exact ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
      fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩
def safePass (rlen mask : Nat) : Bool :=
  !safeSecond rlen 0 (cfg.all ^^^ mask)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem passes_contradicted_by_right (l r : List Nat)
    (rightSeq : InducedSuffix 0 r) (rightNodup : r.Nodup)
    (clean : ∀ v ∈ r, v<64 ∧ v≠0 ∧ v ∉ l) :
    safePass r.length (1 ||| drawn l) = false := by
  let occ := 1 ||| drawn l
  have possible : safeSecond r.length 0 (cfg.all ^^^ occ) = true := by
    apply safeSecond_accepts_induced (by decide) rightSeq rightNodup
    intro v hv
    obtain ⟨bound,nonzero,apart⟩ := clean v hv
    have inside : cfg.all.testBit v = true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    have outside : occ.testBit v = false := by
      apply Bool.eq_false_iff.mpr
      intro bad
      change ((1 : Nat) ||| drawn l).testBit v = true at bad
      rw [Nat.testBit_or,Bool.or_eq_true] at bad
      rcases bad with h | h
      · have hh := oneBitTest 0 v
        change (1 : Nat).testBit v = decide (0=v) at hh
        rw [hh] at h
        exact nonzero (decide_eq_true_eq.mp h).symm
      · exact apart ((drawn_spec l v).mp h)
    exact ⟨bound,by simp [Nat.testBit_xor,inside,outside]⟩
  simp [safePass,occ,possible]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludes_normalized_pair (l r : List Nat)
    (all : (candidates cfg l.length (starting cfg)).all (safePass r.length) = true)
    (leftTrace : Tail 0 (starting cfg).free l) (leftCanonical : NormalTail 0 0 l)
    (rightSeq : InducedSuffix 0 r) (rightNodup : r.Nodup)
    (clean : ∀ v ∈ r, v<64 ∧ v≠0 ∧ v ∉ l) : False := by
  let occ := 1 ||| drawn l
  have reachesLeaf : occ ∈ candidates cfg l.length (starting cfg) :=
    all_candidates_required leftTrace leftCanonical
  have checked := List.all_eq_true.mp all occ reachesLeaf
  rw [passes_contradicted_by_right l r rightSeq rightNodup clean] at checked
  cases checked
end SnakePairLink
end
section
namespace SnakePairPacking
open SnakeCut SnakeOneCrossing SnakeJointNormal SnakePairSecond SnakePairTail
  SnakePairFirst SPP SnakePairLink LeftToSolvePilot
def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pack_zero (n : Nat) : pack (fun (_ : Fin n) => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  by_cases hi : i < n
  · exact pack_bit (fun _ => false) ⟨i,hi⟩
  · have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt (fun (_ : Fin n) => false)) le)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem flip_pack {n : Nat} {a b : Word n} {i : Fin n} :
    FlipAt a b i ↔ pack a ^^^ 2^i.val = pack b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases hk : k < n
    · let j : Fin n := ⟨k,hk⟩
      change ((pack a).testBit j.val ^^ decide (i.val=j.val)) = (pack b).testBit j.val
      rw [pack_bit a j,pack_bit b j]
      by_cases eq : i.val=j.val
      · have eql : i=j := Fin.ext eq
        subst j
        have ne := h.1
        cases ha : a i <;> cases hb : b i <;> simp_all
      · have ne : j≠i := fun e => eq (congrArg Fin.val e).symm
        simp [eq,h.2 j ne]
    · have le : 2^n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have ha := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt a) le)
      have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt b) le)
      have ne : i.val ≠ k := by have h := i.isLt; omega
      simp [ha,hb,ne]
  · intro he
    constructor
    · have e := congrArg (fun v : Nat => v.testBit i.val) he
      simp only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,pack_bit] at e
      intro same
      rw [same] at e
      cases b i <;> simp_all
    · intro j neq
      have ne : i.val≠j.val := fun h => neq (Fin.ext h.symm)
      have e := congrArg (fun v : Nat => v.testBit j.val) he
      simpa only [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false,pack_bit] using e
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem packAdj {n : Nat} (a b : Word n) :
    singleFlip n (pack a) (pack b) = true ↔ wordAdj a b := by
  rw [singleFlip,List.any_eq_true]
  constructor
  · rintro ⟨j,mem,e⟩
    have h := List.mem_range.mp mem
    refine ⟨⟨j,h⟩,flip_pack.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp e
  · rintro ⟨i,h⟩
    refine ⟨i.val,List.mem_range.mpr i.isLt,beq_iff_eq.mpr ?_⟩
    simpa [Nat.shiftLeft_eq] using flip_pack.mp h
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem normal_pack {u : Nat} {a : Word 6} {xs : List (Word 6)}
    (h : NormalSeq u a xs) : NormalTail u (pack a) (xs.map pack) := by
  induction xs generalizing u a with
  | nil => exact .nil _ _
  | cons b bs ih =>
    obtain ⟨i, hi, hf, hr⟩ := h
    exact .cons i.val i.isLt hi (flip_pack.mp hf).symm (ih hr)
end SnakePairPacking
end
section
namespace SnakePairRoute
open SnakeCut SnakeOneCrossing SnakeJointNormal SnakePairSecond SnakePairTail
  SPP SnakePairFirst SnakePairLink SnakePairPacking LeftToSolvePilot
def getW {n k : Nat} (p : Fin (k+1) → Word n) (i : Nat) : Word n :=
  if valid : i < k+1 then p ⟨i,valid⟩ else fun _ => false
def q7Segment {n k : Nat} (p : Fin (k+1) → Word n) (off count : Nat) : List (Word n) :=
  List.ofFn (fun t : Fin count => getW p (off+1+t.val))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem segment_cons {n k : Nat} (p : Fin (k+1) → Word n) (off count : Nat) :
    q7Segment p off (count+1) = getW p (off+1) :: q7Segment p (off+1) count := by
  simp only [q7Segment,List.ofFn_succ,Fin.val_zero,Nat.add_zero]
  congr 2
  funext i
  congr 1
  change off+1+(i.val+1) = off+1+1+i.val
  omega
def WordSuffix {n : Nat} : Word n → List (Word n) → Prop
  | _,[] => True
  | a,b::bs => wordAdj a b ∧ (∀ t ∈ bs, ¬wordAdj a t) ∧ WordSuffix b bs
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem ordered_segment {n k : Nat} {p : Fin (k+1) → Word n} (h : Ordered (@wordAdj n) p)
    (count off : Nat) (fits : off+count ≤ k) :
    WordSuffix (getW p off) (q7Segment p off count) := by
  induction count generalizing off with
  | zero => trivial
  | succ count ih =>
    rw [segment_cons]
    refine ⟨?_,?_,ih (off+1) (by omega)⟩
    · have a : off < k+1 := by omega
      have b : off+1 < k+1 := by omega
      simp only [getW,dif_pos a,dif_pos b]
      exact (h.2 ⟨off,a⟩ ⟨off+1,b⟩).mpr (Or.inl rfl)
    · intro y hy adj
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hy
      have v := t.isLt
      have a : off < k+1 := by omega
      have b : off+1+1+t.val < k+1 := by omega
      change wordAdj (getW p off) (getW p (off+1+1+t.val)) at adj
      simp only [getW,dif_pos a,dif_pos b] at adj
      have false' := (h.2 ⟨off,a⟩ ⟨_,b⟩).mp adj
      change off+1=off+1+1+t.val ∨ off+1+1+t.val+1=off at false'
      omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem suffix_adj {n : Nat} {x : Word n} {xs : List (Word n)}
    (h : WordSuffix x xs) : AdjSeq x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih => exact ⟨h.1,ih h.2.2⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem packed_suffix {x : Word 6} {xs : List (Word 6)} (h : WordSuffix x xs) :
    InducedSuffix (pack x) (xs.map pack) := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    refine ⟨(packAdj x y).mpr h.1,?_,ih h.2.2⟩
    intro v hv
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp hv
    exact Bool.eq_false_iff.mpr (fun p => h.2.1 w m ((packAdj x w).mp p))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem segment_maps {n k : Nat} (p : Fin (k+1) → Word n) (f : Word n → Word n) :
    q7Segment (f∘p) 0 k = (q7Segment p 0 k).map f := by
  simp only [q7Segment,List.map_ofFn]
  congr 1
  funext i
  have h : 0+1+i.val < k+1 := by have hh := i.isLt; omega
  simp only [getW,dif_pos h,Function.comp_apply]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem numeric_segment_nodup {n k : Nat} {p : Fin (k+1) → Word n}
    (h : Ordered (@wordAdj n) p) (count off : Nat) (bound : off+count ≤ k) :
    ((q7Segment p off count).map pack).Nodup := by
  induction count generalizing off with
  | zero => simp [q7Segment]
  | succ count ih =>
    rw [segment_cons,List.map_cons,List.nodup_cons]
    refine ⟨?_, ih (off+1) (by omega)⟩
    intro eq
    obtain ⟨word,mem,matchPack⟩ := List.mem_map.mp eq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    have iBound := j.isLt
    have ha : off+1 < k+1 := by omega
    have hb : off+1+1+j.val < k+1 := by omega
    change pack (getW p (off+1+1+j.val)) = pack (getW p (off+1)) at matchPack
    simp only [getW,dif_pos ha,dif_pos hb] at matchPack
    have key := congrArg Fin.val (h.1 (pack_injective matchPack))
    change off+1+1+j.val=off+1 at key
    omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem numeric_member {n k : Nat} (p : Fin (k+1) → Word n) {v : Nat}
    (h : v ∈ (q7Segment p 0 k).map pack) :
    ∃ i : Fin (k+1),0 < i.val ∧ v=pack (p i) := by
  obtain ⟨w,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  have used := i.isLt
  have hi : 0+1+i.val < k+1 := by omega
  refine ⟨⟨0+1+i.val,hi⟩,by change 0 < 0+1+i.val; omega,?_⟩
  simp only [getW,dif_pos hi]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem numeric_zero_avoided {k : Nat} {p : Fin (k+1) → Word 6}
    (h : Ordered (@wordAdj 6) p) (zero : pack (p 0)=0)
    {v : Nat} (mem : v ∈ (q7Segment p 0 k).map pack) : v<64 ∧ v≠0 := by
  obtain ⟨i,lt,rfl⟩ := numeric_member p mem
  refine ⟨pack_lt _,?_⟩
  intro t
  rw [←zero] at t
  have was := congrArg Fin.val (h.1 (pack_injective t))
  change i.val=0 at was
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rooted_pair_of_normalized_exclusion {a b : Nat}
    (exclusion : ∀ l r : List Nat, l.length=a → r.length=b →
      Tail 0 (starting cfg).free l → NormalTail 0 0 l →
      InducedSuffix 0 r → r.Nodup → (∀ v ∈ r, v<64 ∧ v≠0 ∧ v ∉ l) → False) :
    ¬ RootedPair 6 a b := by
  rintro ⟨left,right,hL,hR,overlap⟩
  have root := (overlap 0 0).mpr ⟨rfl,rfl⟩
  have Lword := ordered_segment hL a 0 (by omega)
  have adj : AdjSeq (left 0) (q7Segment left 0 a) := by
    simpa [getW] using suffix_adj Lword
  obtain ⟨f,iso,fRoot,norm⟩ := root_and_normalize (left 0) (q7Segment left 0 a) adj
  let l := f∘left
  let r := f∘right
  obtain ⟨ol,orr,hBoth⟩ := SnakePairSymmetry.common_renaming iso.1 iso.2 left right hL hR overlap
  have zerol : pack (l 0)=0 := by
    change pack (f (left 0))=0
    rw [fRoot,pack_zero]
  have zeror : pack (r 0)=0 := by
    change pack (f (right 0))=0
    rw [←root,fRoot,pack_zero]
  let ll := (q7Segment l 0 a).map pack
  let rr := (q7Segment r 0 b).map pack
  have llen : ll.length=a := by simp [ll,q7Segment]
  have rlen : rr.length=b := by simp [rr,q7Segment]
  have lzero : pack (getW l 0)=0 := by simpa [getW] using zerol
  have rzero : pack (getW r 0)=0 := by simpa [getW] using zeror
  have hll : InducedSuffix 0 ll := by
    have test := packed_suffix (ordered_segment ol a 0 (by omega))
    change InducedSuffix (pack (getW l 0)) ll at test
    rwa [lzero] at test
  have hrr : InducedSuffix 0 rr := by
    have test := packed_suffix (ordered_segment orr b 0 (by omega))
    change InducedSuffix (pack (getW r 0)) rr at test
    rwa [rzero] at test
  have pathL : Tail 0 (starting cfg).free ll := by
    apply suffix_has_trace (by decide) hll (numeric_segment_nodup ol a 0 (by omega))
    intro v hv
    obtain ⟨bound,nz⟩ := numeric_zero_avoided ol zerol hv
    have first : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    have zeroBit : (1:Nat).testBit v=false := by
      simpa [oneBit] using (oneBitTest 0 v).trans (decide_eq_false (Ne.symm nz))
    exact ⟨bound,by simp [starting,Nat.testBit_xor,first,zeroBit]⟩
  have normL : NormalTail 0 0 ll := by
    have e : q7Segment l 0 a = (q7Segment left 0 a).map f := segment_maps left f
    have h : NormalSeq 0 (l 0) (q7Segment l 0 a) := by
      rw [e]; exact norm
    simpa only [zerol,ll] using normal_pack h
  apply exclusion ll rr llen rlen pathL normL hrr (numeric_segment_nodup orr b 0 (by omega))
  intro v hv
  obtain ⟨bound,nz⟩ := numeric_zero_avoided orr zeror hv
  refine ⟨bound,nz,?_⟩
  intro both
  obtain ⟨i,iPos,il⟩ := numeric_member l both
  obtain ⟨j,jPos,jr⟩ := numeric_member r hv
  have eq : f (left i)=f (right j) := pack_injective (il.symm.trans jr)
  have not := iPos
  rw [(hBoth i j).mp eq |>.1] at not
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rooted_pair_of_guarded_check {a b : Nat}
    (cert : (candidates cfg a (starting cfg)).all (safePass b) = true) :
    ¬ RootedPair 6 a b := by
  apply rooted_pair_of_normalized_exclusion
  intro l r la rb
  apply excludes_normalized_pair l r
  simpa only [la,rb] using cert
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem q7_one_cut_from_checks
    (cap : ∀ k (x : Fin (k+1) → Word 6), Ordered (@wordAdj 6) x → k≤26)
    (first : (candidates cfg 24 (starting cfg)).all (safePass 26) = true)
    (second : (candidates cfg 25 (starting cfg)).all (safePass 25) = true)
    (axis : Fin 7) (w : Fin 52 → Word 7) (snake : Ordered (@wordAdj 7) w) :
    changes (splitWord (swapWord axis (w 0))).1
      (sideSequence (fun i => splitWord (swapWord axis (w i)))) ≠ 1 :=
  q7_one_crossing_of_no_pairs cap (rooted_pair_of_guarded_check first)
    (rooted_pair_of_guarded_check second) axis w snake
end SnakePairRoute
end
section
namespace SPL
open SPP
def l6 : Config :=
  ⟨6,18446744073709551615, #[4295033110,8590066217,17180132425,34360264838,68720529505,137441058962,274882117780,549764235368,1099528410625,2199056820482,4398113638660,8796227274248,17592454504720,35184908997152,70369817957440,140739635865728,281474994929665,562949989662722,1125899978735620,2251799956684808,4503599902162960,9007199801180192,18014399592923200,36028799173263488,72057594407092480,144115188763853312,288230377376711680,576460754552096768,1152921506235289600,2305843011665272832,4611686020914626560,9223372038608027648,282668977618945,565325070336002,1130611485966340,2261171432325128,4521608425242640,9043010692055072,18085402908819520,36169981183918208,72081787588706560,144160276642529792,288310657680409600,576608121221285888,1153028225954222080,2306003675350310912,4611849021026222080,9223486935819911168,78250047820595200,155655670711058432,308778066631720960,614178433542914048,1180224646068305920,2346938493254500352,4653344589862666240,9252645984196886528,1585549643339530240,2954926504565276672,5261334662789201920,9657978197123268608,6994107813760860160,10529451113701179392,10682608685940736000,7530159316599308288],7608434000728254870,10838310072981296745, [(1,6148914691236517205),(2,3689348814741910323),(4,1085102592571150095),(8,71777214294589695),(16,281470681808895),(32,4294967295)],8⟩
set_option maxHeartbeats 600000000 in
theorem configure6_exact : configure 6 = l6 := by decide +kernel
end SPL
end
section
namespace SnakePairPrunedFirst
open SPP SnakePairSecond SnakePairFirst SnakePairTail SnakePairParity SnakePairClosure
open SnakePairRoute SnakePairSymmetry SnakeCut LeftToSolvePilot
def regionReject (c : Config) (rem x free : Nat) : Bool :=
  if rem % 4 = 0 then
    let region := spread c x free 64 (oneBit x)
    !parityBudget c x (region &&& free) rem && closedMask c x free region
  else false
def stay (c : Config) (rem : Nat) (s : State) : Bool :=
  parityBudget c s.x s.free rem && !regionReject c rem s.x s.free
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem stays {x free sel used : Nat} {xs : List Nat}
    (t : Tail x free (xs)) (h : Good x free xs) :
    stay cfg xs.length ⟨x,free,sel,used⟩ = true := by
  have all := budget_sound x free xs h.1 h.2.1 h.2.2
  let region := spread cfg x free 64 (oneBit x)
  have no : regionReject cfg xs.length x free = false := by
    unfold regionReject
    split
    · change (!parityBudget cfg x (region &&& free) xs.length &&
        closedMask cfg x free region) = false
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨neg,cl⟩ := Bool.and_eq_true_iff.mp bad
      have ok := budget_sound x (region &&& free) xs h.1 (by
        intro v hv
        have fit := h.2.1 v hv
        have marked := closedMask_sound cfg x free region cl (trace_reaches t v hv)
        exact ⟨fit.1,by simp [Nat.testBit_and,marked,fit.2]⟩) h.2.2
      change parityBudget cfg x (region &&& free) xs.length = true at ok
      simp [ok] at neg
    · rfl
  change parityBudget cfg x free xs.length = true at all
  simp [stay,all,no]
def candidates (c : Config) : Nat → State → List Nat
  | 0,s => [s.selected]
  | k+1,s => if stay c (k+1) s then (next c s).flatMap (candidates c k) else []
def q7Frontier (c : Config) (tail : Nat) : Nat → State → List State
  | 0,s => [s]
  | k+1,s => if stay c (tail+k+1) s then (next c s).flatMap (q7Frontier c tail k) else []
set_option maxHeartbeats 600000000 in
theorem coverage (c : Config) (tail cut : Nat) (s : State) :
    candidates c (tail+cut) s = (q7Frontier c tail cut s).flatMap (candidates c tail) := by
  induction cut generalizing s with
  | zero => simp [q7Frontier]
  | succ k ih =>
    change candidates c (tail+k+1) s = _
    rw [candidates,q7Frontier]
    by_cases h : stay c (tail+k+1) s = true
    · simp only [h,if_true,List.flatMap_assoc]
      exact congrArg (fun f => (next c s).flatMap f) (funext ih)
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem traced {x free used selected : Nat} {xs : List Nat}
    (route : Tail x free xs) (normal : NormalTail used x xs) :
    selected ||| drawn xs ∈ candidates cfg xs.length ⟨x,free,selected,used⟩ := by
  induction normal generalizing free selected with
  | nil => simp [drawn,candidates]
  | @cons used x y ys i bound canonical flip nrm ih =>
    cases route with
    | @cons _ _ _ _ j hj xb step good tail =>
      have keep := stays (Tail.cons j hj xb step good tail) good (sel := selected) (used := used)
      simp only [List.length_cons] at keep
      have stepGood := (good.2.1 y (by simp)).2
      simp only [List.length_cons,candidates,keep,if_true,List.mem_flatMap]
      refine ⟨⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩,?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i,?_,?_⟩
        · apply List.mem_range.mpr
          change i < min 6 (used+1)
          omega
        · simp [flip.symm,stepGood,trim]
      · simpa only [drawn,Nat.or_assoc] using (ih tail (selected := selected ||| oneBit y))
set_option maxHeartbeats 600000000 in
theorem covered_pool {c : Config} {tail cut : Nat} {s : State}
    {pool : List State} {masks : List Nat}
    (cover : q7Frontier c tail cut s = pool)
    (includes : ∀ v ∈ pool, ∀ m ∈ candidates c tail v, m ∈ masks) :
    ∀ m ∈ candidates c (tail+cut) s, m ∈ masks := by
  rw [coverage,cover]
  intro m hm
  obtain ⟨v,hv,hvm⟩ := List.mem_flatMap.mp hm
  exact includes v hv m hvm
end SnakePairPrunedFirst
end
section
namespace SnakePairUnfolded
open SPP SnakePairSecond SnakePairFirst SnakePairTail
open SnakePairRoute SnakePairLink SnakePairPrunedFirst SPL
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem unfold_frontier (c : Config) (tail d inner : Nat) (s : State) :
    q7Frontier c tail (inner+d) s =
      (q7Frontier c (tail+inner) d s).flatMap (q7Frontier c tail inner) := by
  induction d generalizing s with
  | zero => simp [q7Frontier]
  | succ k ih =>
    change (if stay c (tail+(inner+k)+1) s then (next c s).flatMap (q7Frontier c tail (inner+k)) else []) =
      (if stay c ((tail+inner)+k+1) s then (next c s).flatMap (q7Frontier c (tail+inner) k) else []).flatMap
        (q7Frontier c tail inner)
    rw [Nat.add_assoc tail inner k]
    by_cases h : stay c (tail+(inner+k)+1) s = true
    · simp only [h,if_true,List.flatMap_assoc]
      exact congrArg (fun f => (next c s).flatMap f) (funext ih)
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem unfolded {a b d : Nat} {s : State} {children : List State}
    (edges : q7Frontier l6 a d s = children)
    (leaves : ∀ t ∈ children,
      (SnakePairPrunedFirst.candidates l6 a t).all (safePass b) = true) :
    (SnakePairPrunedFirst.candidates l6 (a+d) s).all (safePass b) = true := by
  rw [coverage,edges,List.all_flatMap]
  exact List.all_eq_true.mpr leaves
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excluded_by_sheet {a b : Nat} {s : State} {masks : List Nat}
    (coverage : SnakePairPrunedFirst.candidates l6 a s = masks)
    (checked : masks.all (safePass b) = true) :
    (SnakePairPrunedFirst.candidates l6 a s).all (safePass b) = true :=
  coverage ▸ checked
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rooted_pair_of_unfolded {a b : Nat}
    (complete : (SnakePairPrunedFirst.candidates l6 a (starting l6)).all
      (safePass b) = true) :
    ¬ SnakeOneCrossing.RootedPair 6 a b := by
  apply rooted_pair_of_normalized_exclusion
  intro l r llen rlen path norm right nodup clean
  have m := traced path norm (selected := 1)
  change 1 ||| drawn l ∈ SnakePairPrunedFirst.candidates cfg l.length (starting cfg) at m
  rw [llen,show cfg=l6 by exact configure6_exact] at m
  have passed := List.all_eq_true.mp complete _ m
  have fail := passes_contradicted_by_right l r right nodup clean
  rw [rlen] at fail
  rw [fail] at passed
  cases passed
end SnakePairUnfolded
end
section
namespace SnakePairFastSecond
open SPP SnakePairSecond SnakePairClosure SPL SnakePairLink
def safeSecondOn (c : Config) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,x,free =>
    if !parityBudget c x free (k+1) then false
    else if SnakePairPrunedFirst.regionReject c (k+1) x free then false
    else
      let trimmed := free &&& (c.all ^^^ c.adj[x]!)
      (List.range c.dim).any fun i =>
        let y := x ^^^ 2^i
        free.testBit y && safeSecondOn c k y trimmed
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem on_cfg (k x free : Nat) : safeSecondOn cfg k x free = safeSecond k x free := by
  induction k generalizing x free with
  | zero => rfl
  | succ k ih =>
    by_cases cadence : (k+1)%4=0 <;>
      simp only [safeSecondOn, safeSecond, SnakePairPrunedFirst.regionReject,
        cadence, decide_true, decide_false, if_true, if_false, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        show cfg.dim=6 from rfl, trim, ih]
def fastPass (rlen mask : Nat) : Bool :=
  !safeSecondOn l6 rlen 0 (l6.all ^^^ mask)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem fastPass_eq (rlen mask : Nat) : fastPass rlen mask = safePass rlen mask := by
  have same : cfg = l6 := configure6_exact
  rw [fastPass,←same,on_cfg,safePass]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem same_check (r : Nat) (xs : List Nat) (checked : xs.all (fastPass r) = true) :
    xs.all (safePass r) = true := by
  rwa [show fastPass r = safePass r from funext (fastPass_eq r)] at checked
end SnakePairFastSecond
end
section
namespace SnakePairUnfoldedRight
open SPP SPL SnakePairFastSecond SnakePairPrunedFirst
def nextRight (c : Config) (x free : Nat) : List (Nat × Nat) :=
  let trim := free &&& (c.all ^^^ c.adj[x]!)
  (List.range c.dim).filterMap fun i =>
    let y := x ^^^ 2^i
    if free.testBit y then some (y,trim) else none
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem filtering {α β : Type} (xs : List α) (keep : α → Bool)
    (make : α → β) (p : β → Bool) :
    (xs.filterMap (fun a => if keep a then some (make a) else none)).any p =
      xs.any (fun a => keep a && p (make a)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : keep a <;> simp [h,ih]
def permit (c : Config) (r x free : Nat) : Bool :=
  parityBudget c x free r && !regionReject c r x free
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem expand (c : Config) (k x free : Nat) :
    safeSecondOn c (k+1) x free =
      if permit c (k+1) x free then (nextRight c x free).any
        (fun t => safeSecondOn c k t.1 t.2) else false := by
  rw [safeSecondOn]
  unfold permit nextRight
  rw [filtering]
  cases h : parityBudget c x free (k+1) <;>
    cases j : regionReject c (k+1) x free <;> simp [h,j]
def rightFrontier (c : Config) (tail : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0,x,free => [(x,free)]
  | d+1,x,free =>
    if permit c (tail+d+1) x free then (nextRight c x free).flatMap
      (fun t => rightFrontier c tail d t.1 t.2)
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exact_right_frontier (c : Config) (tail depth x free : Nat) :
    safeSecondOn c (tail+depth) x free =
      (rightFrontier c tail depth x free).any (fun t => safeSecondOn c tail t.1 t.2) := by
  induction depth generalizing x free with
  | zero => simp [rightFrontier]
  | succ d ih =>
    change safeSecondOn c (tail+d+1) x free = _
    rw [expand,rightFrontier]
    by_cases h : permit c (tail+d+1) x free = true
    · simp only [h,if_true,List.any_flatMap,ih]
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem right_batch {tail depth x free : Nat} {rows : List (Nat × Nat)}
    (record : rightFrontier l6 tail depth x free = rows)
    (leaves : ∀ t ∈ rows, safeSecondOn l6 tail t.1 t.2 = false) :
    safeSecondOn l6 (tail+depth) x free = false := by
  rw [exact_right_frontier,record]
  exact List.any_eq_false.mpr (fun t ht => by simp [leaves t ht])
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem fastPass_from_false {r m : Nat}
    (h : safeSecondOn l6 r 0 (l6.all ^^^ m) = false) : fastPass r m = true := by
  simp [fastPass,h]
end SnakePairUnfoldedRight
end
section
namespace SFS
open SPP SnakePairCounts SnakePairParity SnakePairTail SnakePairSecond
  SnakePairPrunedFirst SnakePairFirst SnakeCut SnakeOneCrossing LeftToSolvePilot
def xS (c : Config) (x available : Nat) : Nat :=
  available &&& (c.all ^^^ (c.adj[x]! ||| oneBit x))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludeSite_preserves {x v mask : Nat} (hx : x<64) (hv : v<64)
    (prev : mask.testBit v = true) (notSame : v≠x) (apart : singleFlip 6 x v = false) :
    (xS cfg x mask).testBit v = true := by
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hv
  have noBit : (oneBit x).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (Ne.symm notSame)
  simp only [xS,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    prev,inside,noBit,neighbors_exact hx,apart]
  decide
def extraBudget (c : Config) (r available : Nat) : Bool :=
  (r+1)/2 ≤ popBytes c.bytes (available &&& c.even) &&
    (r+1)/2 ≤ popBytes c.bytes (available &&& c.odd) &&
      ((r+2)/2 ≤ popBytes c.bytes (available &&& c.even) ||
       (r+2)/2 ≤ popBytes c.bytes (available &&& c.odd))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem extraBudget_sound {r x available : Nat} {ys : List Nat}
    (hlen : ys.length=r) (alt : Alternates (color x) (ys.map color))
    (nd : (x::ys).Nodup) (good : ∀ v ∈ x::ys, v<64 ∧ available.testBit v=true) :
    extraBudget cfg r available = true := by
  have alt' : Alternates (!(color x)) ((x::ys).map color) := by
    change (color x = !(!(color x))) ∧ Alternates (color x) (ys.map color)
    exact ⟨by simp,alt⟩
  obtain ⟨hbig,hsmall⟩ := colorBudget (!(color x)) ((x::ys).map color) alt'
  simp only [List.length_map,List.length_cons,hlen,Bool.not_not] at hbig hsmall
  have lb := fits_color (x::ys) available (color x) nd good
  have ls := fits_color (x::ys) available (!(color x)) nd good
  rw [hbig] at lb
  rw [hsmall] at ls
  have bytes : cfg.bytes=8 := rfl
  have sub : (r+1)/2 ≤ (r+1+1)/2 := by omega
  simp only [extraBudget,bytes,popBytes_exact, Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq]
  cases h : color x with
  | false =>
    rw [h] at lb ls
    change (r+1+1)/2 ≤ countBits (available &&& cfg.even) 64 at lb
    change (r+1)/2 ≤ countBits (available &&& cfg.odd) 64 at ls
    exact ⟨⟨Nat.le_trans sub lb,ls⟩,Or.inl lb⟩
  | true =>
    rw [h] at lb ls
    change (r+1+1)/2 ≤ countBits (available &&& cfg.odd) 64 at lb
    change (r+1)/2 ≤ countBits (available &&& cfg.even) 64 at ls
    exact ⟨⟨ls,Nat.le_trans sub lb⟩,Or.inr lb⟩
def forestFailed (c : Config) (rightLen : Nat) : Nat → State → Nat → Bool
  | 0,_,available =>
    !extraBudget c rightLen available ||
    !(List.range (2^c.dim)).any (fun root =>
      available.testBit root &&
      SnakePairFastSecond.safeSecondOn c rightLen root (available &&& (c.all ^^^ oneBit root)))
  | k+1,s,available =>
    if extraBudget c rightLen available && stay c (k+1) s then
      (next c s).all (fun t =>
        forestFailed c rightLen k t (xS c t.x available))
    else true
structure OtherPath (r : Nat) where
  root : Nat
  suffix : List Nat
  length : suffix.length=r
  induced : InducedSuffix root suffix
  nodup : (root::suffix).Nodup
def Fits {r : Nat} (p : OtherPath r) (available : Nat) : Prop :=
  ∀ v ∈ p.root::p.suffix, v<64 ∧ available.testBit v=true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem available_can_host {r available : Nat} (p : OtherPath r) (fits : Fits p available) :
    extraBudget cfg r available=true ∧
    (List.range 64).any (fun root => available.testBit root &&
      SnakePairFastSecond.safeSecondOn cfg r root (available &&& (cfg.all ^^^ oneBit root))) = true := by
  have start := fits p.root (by simp)
  have alt := induced_alternates p.induced start.1 (fun v h => (fits v (by simp [h])).1)
  refine ⟨extraBudget_sound p.length alt p.nodup fits,List.any_eq_true.mpr ⟨p.root,List.mem_range.mpr start.1,?_⟩⟩
  simp only [start.2,Bool.true_and,SnakePairFastSecond.on_cfg,←p.length]
  apply safeSecond_accepts_induced start.1 p.induced (List.nodup_cons.mp p.nodup).2
  intro v h
  have original := fits v (by simp [h])
  have new : (oneBit p.root).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (fun e => (List.nodup_cons.mp p.nodup).1 (e ▸ h))
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true original.1
  exact ⟨original.1,by simp [Nat.testBit_and,Nat.testBit_xor,original.2,inside,new]⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rejects_no_separated_trace {x free selected used r available : Nat} {xs : List Nat}
    (path : Tail x free xs) (normal : NormalTail used x xs)
    (other : OtherPath r) (fit : Fits other available)
    (future_separation : ∀ u ∈ xs, ∀ v ∈ other.root::other.suffix,
      v≠u ∧ singleFlip 6 u v=false) :
    forestFailed cfg r xs.length ⟨x,free,selected,used⟩ available=false := by
  induction normal generalizing free selected available with
  | nil =>
    obtain ⟨budget,otherOK⟩ := available_can_host other fit
    have n : 2^cfg.dim=64 := rfl
    simp [forestFailed,budget,otherOK,n]
  | @cons used x y ys i dim canonical flip nrm ih =>
    cases path with
    | @cons _ _ _ _ j jdim hb mv good rest =>
      have allowed := stays (Tail.cons j jdim hb mv good rest) good (sel := selected) (used := used)
      simp only [List.length_cons] at allowed
      have budget := (available_can_host other fit).1
      simp only [List.length_cons,forestFailed,allowed,budget,Bool.and_self,if_true]
      apply Bool.eq_false_iff.mpr
      intro checked
      let t : State := ⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩
      have nextT : t ∈ next cfg ⟨x,free,selected,used⟩ := by
        apply List.mem_filterMap.mpr
        refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
        have freeY := (good.2.1 y (by simp)).2
        simp [flip.symm,freeY,trim,t]
      have ex := List.all_eq_true.mp checked t nextT
      have newFit : Fits other (xS cfg y available) := by
        intro v hv
        have old := fit v hv
        have apart := future_separation y (by simp) v hv
        have bound := (good.2.1 y (by simp)).1
        exact ⟨old.1,excludeSite_preserves bound old.1 old.2 apart.1 apart.2⟩
      have kept := ih rest (selected:=selected ||| oneBit y) newFit
        (fun u hu v hv => future_separation u (by simp [hu]) v hv)
      change forestFailed cfg r ys.length t (xS cfg y available) = true at ex
      rw [kept] at ex
      cases ex
end SFS
end
section
namespace SnakeForestJointBudget
open SPP SnakePairCounts SnakePairParity LeftToSolvePilot
  SFS SnakePairSecond SnakePairTail
def jointBudget (c : Config) (edges pool : Nat) : Bool :=
  edges+2 ≤ popBytes c.bytes pool &&
    (edges/2 ≤ popBytes c.bytes (pool &&& c.even) &&
      edges/2 ≤ popBytes c.bytes (pool &&& c.odd))
set_option maxHeartbeats 600000000 in
theorem color_at_least_half {xs : List Nat} {start : Bool}
    (alt : Alternates start (xs.map color)) (b : Bool) :
    xs.length / 2 ≤ countColor b (xs.map color) := by
  obtain ⟨a, c⟩ := colorBudget start (xs.map color) alt
  simp only [List.length_map] at a c
  by_cases h : b=start
  · subst b
    omega
  · have e : b = !start := by cases b <;> cases start <;> simp_all
    rw [e]
    omega
set_option maxHeartbeats 600000000 in
theorem count_append_color (xs ys : List Nat) (b : Bool) :
    countColor b ((xs++ys).map color) =
      countColor b (xs.map color) + countColor b (ys.map color) := by
  simp only [count_filtered,List.filter_append,List.length_append]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem jointBudget_sound {edges pool : Nat} {xs ys : List Nat} {sx sy : Bool}
    (len : xs.length + ys.length = edges + 2) (nd : (xs++ys).Nodup)
    (fit : ∀ v ∈ xs++ys, v<64 ∧ pool.testBit v = true)
    (ax : Alternates sx (xs.map color)) (ay : Alternates sy (ys.map color)) :
    jointBudget (configure 6) edges pool = true := by
  have bits : edges+2 ≤ countBits pool 64 := by
    rw [←len,←List.length_append,countBits,List.countP_eq_length_filter]
    exact nd.length_le_of_subset (fun v h =>
      List.mem_filter.mpr ⟨List.mem_range.mpr (fit v h).1,(fit v h).2⟩)
  have colors (b : Bool) :
      edges/2 ≤ countBits (pool &&& palette b) 64 := by
    have lowerX := color_at_least_half ax b
    have lowerY := color_at_least_half ay b
    have upper := fits_color (xs++ys) pool b nd fit
    rw [count_append_color] at upper
    omega
  have ev := colors false
  have od := colors true
  change edges/2 ≤ countBits (pool &&& (configure 6).even) 64 at ev
  change edges/2 ≤ countBits (pool &&& (configure 6).odd) 64 at od
  have bytes : (configure 6).bytes=8 := rfl
  simp only [jointBudget, Bool.and_eq_true, decide_eq_true_eq, bytes,popBytes_exact]
  exact ⟨bits,ev,od⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem tail_fits {x free : Nat} {xs : List Nat} (t : Tail x free xs) :
    ∀ v ∈ xs, v<64 ∧ free.testBit v = true := by
  cases t with
  | nil => simp
  | cons i b hx step good rest => exact good.2.1
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem prefix_pool_sound {edges x selected free side : Nat}
    {pre xs ys : List Nat} {sx sy : Bool}
    (t : Tail x free xs)
    (selectedPrefix : ∀ v ∈ pre, v<64 ∧ selected.testBit v = true)
    (fitOther : ∀ v ∈ ys, v<64 ∧ side.testBit v = true)
    (sideSubset : ∀ v < 64, side.testBit v=true → free.testBit v=true)
    (len : (pre++xs).length + ys.length = edges+2)
    (nd : ((pre++xs)++ys).Nodup)
    (ax : Alternates sx ((pre++xs).map color)) (ay : Alternates sy (ys.map color)) :
    jointBudget cfg edges (selected ||| free) = true := by
  apply jointBudget_sound len nd _ ax ay
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨small,bit⟩ := selectedPrefix v h
      exact ⟨small,by simp [Nat.testBit_or,bit]⟩
    · obtain ⟨small,bit⟩ := tail_fits t v h
      exact ⟨small,by simp [Nat.testBit_or,bit]⟩
  · obtain ⟨small,bit⟩ := fitOther v h
    exact ⟨small,by simp [Nat.testBit_or,sideSubset v small bit]⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludeSite_subset {x available v : Nat}
    (h : (xS cfg x available).testBit v=true) :
    available.testBit v=true := by
  simp only [xS,Nat.testBit_and,Bool.and_eq_true] at h
  exact h.1
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem excludeSite_nonadjacent {x available v : Nat} (hx : x<64) (hv : v<64)
    (h : (xS cfg x available).testBit v=true) : singleFlip 6 x v=false := by
  have all : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hv
  simp only [xS,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,
    Bool.and_eq_true,all,neighbors_exact hx] at h
  cases e : singleFlip 6 x v <;> simp_all
set_option maxHeartbeats 600000000 in
theorem child_side_subset {parent child av free : Nat} (hp : parent<64)
    (hsub : ∀ v < 64, (xS cfg parent av).testBit v=true → free.testBit v=true) :
    ∀ v < 64, (xS cfg child (xS cfg parent av)).testBit v=true →
      (trim parent free).testBit v=true := by
  intro v hv h
  have prev := excludeSite_subset h
  exact remains_free hp hv (hsub v hv prev) (excludeSite_nonadjacent hp hv prev)
end SnakeForestJointBudget
end
section
namespace SnakeForestExtremal
open SnakeForestJointBudget SFS SPP SnakePairParity
  SnakePairSecond SnakePairTail SnakePairFirst SnakePairPrunedFirst SnakePairUnfoldedRight
  SPL LeftToSolvePilot
def sideMasks (c : Config) : Nat → Nat → Nat → List Nat
  | 0,x,_ => [oneBit x]
  | k+1,x,free =>
    if parityBudget c x free (k+1) then
      (nextRight c x free).flatMap (fun t =>
        (sideMasks c k t.1 t.2).map (fun m => oneBit x ||| m))
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem side_masks_sound {x free : Nat} {xs : List Nat} (t : Tail x free xs) :
    oneBit x ||| drawn xs ∈ sideMasks cfg xs.length x free := by
  induction t with
  | nil => simp [sideMasks,drawn]
  | @cons x free y ys i dim xb step good rest ih =>
    have allowed := budget_sound x free (y::ys) good.1 good.2.1 good.2.2
    change parityBudget cfg x free (ys.length+1)=true at allowed
    simp only [List.length_cons,sideMasks,allowed,if_true,List.mem_flatMap]
    refine ⟨(y,trim x free),?_,?_⟩
    · apply List.mem_filterMap.mpr
      exact ⟨i,List.mem_range.mpr dim,by simp [step.symm,trim,(good.2.1 y (by simp)).2]⟩
    · exact List.mem_map.mpr ⟨oneBit y ||| drawn ys,ih,rfl⟩
def companions (c : Config) (r av : Nat) : List Nat :=
  (List.range (2^c.dim)).flatMap (fun z =>
    if av.testBit z then sideMasks c r z (av &&& (c.all ^^^ oneBit z)) else [])
set_option maxHeartbeats 600000000 in
theorem companions_sound {r av : Nat} (o : OtherPath r) (fit : Fits o av) :
    oneBit o.root ||| drawn o.suffix ∈ companions cfg r av := by
  have root := fit o.root (by simp)
  have n : 2^cfg.dim=64 := rfl
  unfold companions
  rw [n]
  apply List.mem_flatMap.mpr
  refine ⟨o.root,List.mem_range.mpr root.1,?_⟩
  simp only [root.2,if_true,←o.length]
  apply side_masks_sound
  apply suffix_has_trace root.1 o.induced (List.nodup_cons.mp o.nodup).2
  intro v h
  obtain ⟨bound,bit⟩ := fit v (by simp [h])
  have new : (oneBit o.root).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (fun e => (List.nodup_cons.mp o.nodup).1 (e ▸ h))
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  exact ⟨bound,by simp [Nat.testBit_and,Nat.testBit_xor,bit,inside,new]⟩
def eM (c : Config) (r edges : Nat) : Nat → State → Nat → List Nat
  | 0,s,av =>
    if extraBudget c r av then (companions c r av).map (fun m => s.selected ||| m) else []
  | k+1,s,av =>
    if (extraBudget c r av && parityBudget c s.x s.free (k+1)) && jointBudget c edges (s.selected ||| s.free) then
      (next c s).flatMap (fun t => eM c r edges k t (xS c t.x av))
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem extremal_masks_sound {edges x free selected used av : Nat}
    {xs : List Nat}
    (normal : NormalTail used x xs)
    (trace : Tail x free xs) {r : Nat} (o : OtherPath r)
    (fit : Fits o av)
    (sub : ∀ v < 64, av.testBit v=true → free.testBit v=true)
    (separate : ∀ u ∈ xs, ∀ v ∈ o.root::o.suffix, v≠u ∧ singleFlip 6 u v=false)
    (nonadjacent : ∀ v < 64, av.testBit v=true → singleFlip 6 x v=false)
    {pre : List Nat} {start : Bool}
    (prefixBits : ∀ v ∈ pre, v<64 ∧ selected.testBit v=true)
    (len : (pre++xs).length + (o.root::o.suffix).length = edges+2)
    (nd : ((pre++xs)++(o.root::o.suffix)).Nodup)
    (alt : Alternates start ((pre++xs).map color)) :
    (selected ||| drawn xs) ||| (oneBit o.root ||| drawn o.suffix) ∈
      eM cfg r edges xs.length ⟨x,free,selected,used⟩ av := by
  induction normal generalizing free selected av pre with
  | nil =>
    have budget := (available_can_host o fit).1
    simp only [List.length_nil,eM,budget,if_true,drawn,Nat.or_zero]
    exact List.mem_map.mpr ⟨oneBit o.root ||| drawn o.suffix,companions_sound o fit,rfl⟩
  | @cons used x y ys i dim canonical flip norm ih =>
    cases trace with
    | @cons _ _ _ _ j jdim hx step good rest =>
      have ob := fit o.root (by simp)
      have oalt := induced_alternates o.induced ob.1 (fun v h => (fit v (by simp [h])).1)
      have oalt' : Alternates (!color o.root) ((o.root::o.suffix).map color) := by
        change (color o.root = !(!color o.root)) ∧ _
        exact ⟨by simp,oalt⟩
      have joint := prefix_pool_sound (Tail.cons j jdim hx step good rest)
        prefixBits fit sub len nd alt oalt'
      have ok := budget_sound x free (y::ys) good.1 good.2.1 good.2.2
      change parityBudget cfg x free (ys.length+1)=true at ok
      have budget := (available_can_host o fit).1
      simp only [List.length_cons,eM,budget,ok,joint,Bool.and_self,if_true]
      let t : State := ⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩
      apply List.mem_flatMap.mpr
      refine ⟨t,?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
        simp [flip.symm,trim,t,(good.2.1 y (by simp)).2]
      · let av' := xS cfg y av
        have hy := (good.2.1 y (by simp)).1
        have fit' : Fits o av' := by
          intro v hv
          have h := fit v hv
          have sep := separate y (by simp) v hv
          exact ⟨h.1,excludeSite_preserves hy h.1 h.2 sep.1 sep.2⟩
        have sub' : ∀ v < 64, av'.testBit v=true → (trim x free).testBit v=true := by
          intro v hv h
          have prev := excludeSite_subset h
          exact remains_free hx hv (sub v hv prev) (nonadjacent v hv prev)
        have p' : ∀ v ∈ pre++[y], v<64 ∧ (selected ||| oneBit y).testBit v=true := by
          intro v h
          rcases List.mem_append.mp h with h | h
          · have b := prefixBits v h
            exact ⟨b.1,by simp [Nat.testBit_or,b.2]⟩
          · have same : v=y := by simpa using h
            subst v
            exact ⟨hy,by simp [Nat.testBit_or,oneBitTest]⟩
        have same : (pre++[y])++ys = pre++(y::ys) := by simp [List.append_assoc]
        have done := ih rest fit' sub'
          (fun u hu v hv => separate u (by simp [hu]) v hv)
          (fun v hv h => excludeSite_nonadjacent hy hv h)
          p' (by rw [same]; exact len) (by rw [same]; exact nd) (by rw [same]; exact alt)
        simpa only [drawn,Nat.or_assoc,t,av'] using done
end SnakeForestExtremal
end
section
namespace SnakeForestCert
open SnakePairRoute SnakePairPacking SnakeJointNormal SnakePairSecond SnakePairTail
  SPP SnakePairFirst SnakePairParity SPL SnakePairPrunedFirst
  SFS SnakeTwoForest SnakeCut SnakeOneCrossing LeftToSolvePilot
def startAvailable (c : Config) : Nat := xS c 0 c.all
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_impossible {a b : Nat}
    (checked : forestFailed l6 b a (starting l6) (startAvailable l6)=true) :
    ¬ Nonempty (Separate (@wordAdj 6) a b) := by
  rintro ⟨w⟩
  have firstWord := ordered_segment w.leftOrdered a 0 (by omega)
  have adj : AdjSeq (w.left 0) (q7Segment w.left 0 a) := by
    simpa [getW] using suffix_adj firstWord
  obtain ⟨f,iso,origin,norm⟩ := root_and_normalize (w.left 0) (q7Segment w.left 0 a) adj
  let l := f ∘ w.left
  let r := f ∘ w.right
  have orderedL : Ordered (@wordAdj 6) l :=
    ⟨fun _ _ h => w.leftOrdered.1 (iso.1 h),fun i j => (iso.2 _ _).trans (w.leftOrdered.2 i j)⟩
  have orderedR : Ordered (@wordAdj 6) r :=
    ⟨fun _ _ h => w.rightOrdered.1 (iso.1 h),fun i j => (iso.2 _ _).trans (w.rightOrdered.2 i j)⟩
  have lzero : pack (l 0) = 0 := by
    change pack (f (w.left 0)) = 0
    rw [origin,pack_zero]
  let ll := (q7Segment l 0 a).map pack
  let rr := (q7Segment r 0 b).map pack
  have lenL : ll.length = a := by simp [ll,q7Segment]
  have lenR : rr.length = b := by simp [rr,q7Segment]
  have lSuffix : InducedSuffix 0 ll := by
    have proof := packed_suffix (ordered_segment orderedL a 0 (by omega))
    change InducedSuffix (pack (getW l 0)) ll at proof
    have z : pack (getW l 0)=0 := by simpa [getW] using lzero
    rwa [z] at proof
  have rSuffix : InducedSuffix (pack (r 0)) rr := by
    have proof := packed_suffix (ordered_segment orderedR b 0 (by omega))
    change InducedSuffix (pack (getW r 0)) rr at proof
    have z : pack (getW r 0)=pack (r 0) := by simp [getW]
    rwa [z] at proof
  have lTrace : Tail 0 (starting cfg).free ll := by
    apply suffix_has_trace (by decide) lSuffix (numeric_segment_nodup orderedL a 0 (by omega))
    intro v hv
    obtain ⟨bound,nz⟩ := numeric_zero_avoided orderedL lzero hv
    have first : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    have zeroBit : (1:Nat).testBit v=false := by
      simpa [oneBit] using (oneBitTest 0 v).trans (decide_eq_false (Ne.symm nz))
    exact ⟨bound,by simp [starting,Nat.testBit_xor,first,zeroBit]⟩
  have lNorm : NormalTail 0 0 ll := by
    have h : NormalSeq 0 (l 0) (q7Segment l 0 a) := by
      rw [show q7Segment l 0 a = (q7Segment w.left 0 a).map f from segment_maps w.left f]
      exact norm
    simpa only [lzero,ll] using normal_pack h
  have rNoRepeat : (pack (r 0)::rr).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,numeric_segment_nodup orderedR b 0 (by omega)⟩
    intro repeated
    obtain ⟨j,pos,e⟩ := numeric_member r repeated
    have e' := orderedR.1 (pack_injective e)
    have zero := congrArg Fin.val e'
    change 0=j.val at zero
    omega
  let other : OtherPath b := ⟨pack (r 0),rr,lenR,rSuffix,rNoRepeat⟩
  have member (v : Nat) (hv : v ∈ other.root::other.suffix) :
      ∃ j, v=pack (r j) := by
    change v ∈ pack (r 0)::rr at hv
    rcases List.mem_cons.mp hv with same | rest
    · exact ⟨0,same⟩
    · obtain ⟨j,_,eq⟩ := numeric_member r rest
      exact ⟨j,eq⟩
  have apart (i : Fin (a+1)) (v : Nat) (hv : v ∈ other.root::other.suffix) :
      v≠pack (l i) ∧ singleFlip 6 (pack (l i)) v=false := by
    obtain ⟨j,rfl⟩ := member v hv
    constructor
    · intro e
      exact (w.apart i j).1 ((iso.1 (pack_injective e)).symm)
    · apply Bool.eq_false_iff.mpr
      intro e
      exact (w.apart i j).2 ((iso.2 _ _).mp ((packAdj _ _).mp e))
  have fit : Fits other (startAvailable cfg) := by
    intro v hv
    obtain ⟨j,eq⟩ := member v hv
    have bound : v<64 := eq ▸ pack_lt _
    have present : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    obtain ⟨different,notAdj⟩ := apart 0 v hv
    rw [lzero] at different notAdj
    exact ⟨bound,excludeSite_preserves (by decide) bound present different notAdj⟩
  have safe := rejects_no_separated_trace (selected:=1) lTrace lNorm other fit (by
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := numeric_member l hu
    exact apart i v hv)
  change forestFailed cfg b ll.length (starting cfg) (startAvailable cfg) = false at safe
  rw [lenL,show cfg=l6 from configure6_exact] at safe
  rw [safe] at checked
  cases checked
abbrev Node := State × Nat
def descend (c : Config) (n : Node) : List Node :=
  (next c n.1).map (fun t => (t,xS c t.x n.2))
def forestFrontier (c : Config) (r tail : Nat) : Nat → Node → List Node
  | 0,n => [n]
  | d+1,n =>
    if extraBudget c r n.2 && stay c (tail+d+1) n.1 then
      (descend c n).flatMap (forestFrontier c r tail d)
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exact_forest_frontier (c : Config) (r tail depth : Nat) (n : Node) :
    forestFailed c r (tail+depth) n.1 n.2 =
     (forestFrontier c r tail depth n).all (fun t => forestFailed c r tail t.1 t.2) := by
  induction depth generalizing n with
  | zero => simp [forestFrontier]
  | succ d ih =>
    change forestFailed c r (tail+d+1) n.1 n.2 = _
    rw [forestFailed,forestFrontier]
    by_cases h : (extraBudget c r n.2 && stay c (tail+d+1) n.1) = true
    · simp only [h,if_true,descend,List.all_flatMap,List.all_map]
      exact congrArg ((next c n.1).all) (funext fun i => ih (i,xS c i.x n.2))
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem forest_blocks {c : Config} {r tail depth : Nat} {n : Node} {rows : List Node}
    (listed : forestFrontier c r tail depth n = rows)
    (checked : ∀ x ∈ rows, forestFailed c r tail x.1 x.2=true) :
    forestFailed c r (tail+depth) n.1 n.2 = true := by
  rw [exact_forest_frontier,listed]
  exact List.all_eq_true.mpr checked
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem forest_layers (c : Config) (r tail d inner : Nat) (n : Node) :
    forestFrontier c r tail (inner+d) n =
    (forestFrontier c r (tail+inner) d n).flatMap (forestFrontier c r tail inner) := by
  induction d generalizing n with
  | zero => simp [forestFrontier]
  | succ k ih =>
    change (if extraBudget c r n.2 && stay c (tail+(inner+k)+1) n.1
      then (descend c n).flatMap (forestFrontier c r tail (inner+k)) else []) =
      (if extraBudget c r n.2 && stay c ((tail+inner)+k+1) n.1
        then (descend c n).flatMap (forestFrontier c r (tail+inner) k) else []).flatMap
          (forestFrontier c r tail inner)
    rw [Nat.add_assoc tail inner k]
    by_cases h : (extraBudget c r n.2 && stay c (tail+(inner+k)+1) n.1) = true
    · simp only [h,if_true,List.flatMap_assoc]
      exact congrArg (fun f => (descend c n).flatMap f) (funext ih)
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem separated_symmetric {a b : Nat} (h : Separate (@wordAdj 6) a b) :
    Nonempty (Separate (@wordAdj 6) b a) :=
  ⟨⟨h.right,h.left,h.rightOrdered,h.leftOrdered,fun j i => ⟨
    fun e => (h.apart i j).1 e.symm,
    fun e => (h.apart i j).2 (wordAdj_sym 6 e)⟩⟩⟩
end SnakeForestCert
end
section
namespace SnakeTwoJoin
open SPP SnakePairSecond SnakePairTail SnakePairParity SnakePairPrunedFirst
  SnakePairFastSecond SnakePairUnfoldedRight SFS LeftToSolvePilot
def retire (c : Config) (u free : Nat) : Nat := free &&& (c.all ^^^ oneBit u)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem retire_keeps {u v free : Nat} (bound : v < 64) (ne : v ≠ u)
    (fit : free.testBit v=true) : (retire cfg u free).testBit v=true := by
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  have out : (oneBit u).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (Ne.symm ne)
  simp [retire,Nat.testBit_and,Nat.testBit_xor,inside,out,fit]
def rejectOuter (c : Config) (rootR r : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,q => !safeSecondOn c r rootR q
  | k+1,x,p,q =>
    if permit c (k+1) x p then
      (nextRight c x p).all (fun t => rejectOuter c rootR r k t.1 t.2 (xS c t.1 q))
    else true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem outer_sound {x p q y : Nat} {l r : List Nat}
    (path : Tail x p l) (hy : y<64) (right : InducedSuffix y r) (nd : r.Nodup)
    (fit : ∀ v ∈ r, v<64 ∧ q.testBit v=true)
    (apart : ∀ u ∈ l, ∀ v ∈ r, v≠u ∧ singleFlip 6 u v=false) :
    rejectOuter cfg y r.length l.length x p q=false := by
  induction path generalizing q with
  | nil =>
    have yes := safeSecond_accepts_induced hy right nd fit
    simp [rejectOuter,on_cfg,yes]
  | @cons x p z l i bound hx step good rest ih =>
    have ok := stays (Tail.cons i bound hx step good rest) good (sel:=0) (used:=0)
    change permit cfg (l.length+1) x p=true at ok
    simp only [List.length_cons,rejectOuter,ok, if_true]
    apply Bool.eq_false_iff.mpr
    intro all
    have next : (z,trim x p) ∈ nextRight cfg x p := by
      apply List.mem_filterMap.mpr
      refine ⟨i,List.mem_range.mpr bound,?_⟩
      simp [step.symm,trim,(good.2.1 z (by simp)).2]
    have inside := List.all_eq_true.mp all _ next
    have kept : ∀ v ∈ r, v<64 ∧ (xS cfg z q).testBit v=true := by
      intro v hv
      have existing := fit v hv
      obtain ⟨different,noEdge⟩ := apart z (by simp) v hv
      exact ⟨existing.1,excludeSite_preserves (good.2.1 z (by simp)).1 existing.1
        existing.2 different noEdge⟩
    have false' := ih kept (fun u hu v hv => apart u (by simp [hu]) v hv)
    simp [false'] at inside
def armCheck (c : Config) (total mask endpoint a : Nat) : Bool :=
  let unused := c.all ^^^ mask
  rejectOuter c endpoint (total-a) a 0
    (xS c endpoint unused) (xS c 0 unused)
def endpointCheck (c : Config) (total mask endpoint : Nat) : Bool :=
  if endpoint=0 || !mask.testBit endpoint then true
  else (List.range (total+1)).all (armCheck c total mask endpoint)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem endpoint_from_arms {c : Config} {total mask endpoint : Nat}
    (arms : (List.range (total+1)).all (armCheck c total mask endpoint)=true) :
    endpointCheck c total mask endpoint=true := by
  simp [endpointCheck,arms]
def middlePass (c : Config) (total mask : Nat) : Bool :=
  (List.range (2^c.dim)).all (endpointCheck c total mask)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem endpoint_sound_at {a rem mask y : Nat} {l r : List Nat}
    (hy : y<64) (nz : y≠0) (inside : mask.testBit y=true)
    (lenL : l.length=a) (lenR : l.length+r.length=rem)
    (left : Tail 0 (xS cfg y (cfg.all ^^^ mask)) l)
    (right : InducedSuffix y r) (nd : r.Nodup)
    (geo : ∀ v ∈ r, v<64 ∧ (xS cfg 0 (cfg.all ^^^ mask)).testBit v=true)
    (apart : ∀ u ∈ l, ∀ v ∈ r, v≠u ∧ singleFlip 6 u v=false) :
    endpointCheck cfg rem mask y=false := by
  apply Bool.eq_false_iff.mpr
  intro ep
  simp only [endpointCheck,nz,decide_false,inside,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,if_false] at ep
  have bad := List.all_eq_true.mp ep a (List.mem_range.mpr (by omega))
  have no := outer_sound left hy right nd geo apart
  have v : rem-a=r.length := by omega
  unfold armCheck at bad
  rw [v,←lenL,no] at bad
  cases bad
end SnakeTwoJoin
end
section
namespace SnakeCenter
open SPP SnakePairSecond SnakePairPrunedFirst SnakePairFirst SnakePairTail
  SPL
def endpoints (c : Config) : Nat → State → List (Nat × Nat)
  | 0,s => [(s.selected,s.x)]
  | k+1,s =>
    if stay c (k+1) s then (next c s).flatMap (endpoints c k) else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_centers (c : Config) (tail cut : Nat) (s : State) :
    endpoints c (tail+cut) s = (q7Frontier c tail cut s).flatMap (endpoints c tail) := by
  induction cut generalizing s with
  | zero => simp [q7Frontier]
  | succ k ih =>
    change endpoints c (tail+k+1) s = _
    rw [endpoints,q7Frontier]
    by_cases h : stay c (tail+k+1) s = true
    · simp only [h,if_true,List.flatMap_assoc]
      exact congrArg (fun f => (next c s).flatMap f) (funext ih)
    · simp [h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem has_endpoint {x free used selected : Nat} {xs : List Nat}
    (path : Tail x free xs) (normal : NormalTail used x xs) :
    (selected ||| drawn xs, xs.getLastD x) ∈ endpoints cfg xs.length ⟨x,free,selected,used⟩ := by
  induction normal generalizing free selected with
  | nil => simp [drawn,endpoints]
  | @cons used x y ys i bound canonical flip nrm ih =>
    cases path with
    | @cons _ _ _ _ j hj xb step good tail =>
      have keep := stays (Tail.cons j hj xb step good tail) good (sel:=selected) (used:=used)
      simp only [List.length_cons] at keep
      have early := (good.2.1 y (by simp)).2
      simp only [List.length_cons,endpoints,keep,if_true,List.mem_flatMap]
      refine ⟨⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩,?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
        simp [flip.symm,early,trim]
      · have last : (y::ys).getLastD x = ys.getLastD y := List.getLastD_cons
        simpa only [drawn,Nat.or_assoc,last] using (ih tail (selected:=selected ||| oneBit y))
set_option maxHeartbeats 600000000 in
theorem checked_centers {a d : Nat} {s : State} {rows : List State}
    {pass : Nat × Nat → Bool}
    (cover : q7Frontier l6 a d s = rows)
    (checks : ∀ t ∈ rows, (endpoints l6 a t).all pass=true) :
    (endpoints l6 (a+d) s).all pass=true := by
  rw [split_centers,cover,List.all_flatMap]
  exact List.all_eq_true.mpr checks
end SnakeCenter
end
section
namespace SnakeCenterCert
open SnakeCut SnakeOneCrossing SnakeTwoCrossings SnakePairRoute SnakePairPacking
  SnakeJointNormal SnakePairSecond SnakePairTail SnakePairFirst SPP
  SnakePairPrunedFirst SnakePairLink SPL SnakeCenter SnakeTwoJoin
  SFS LeftToSolvePilot
def pathList {n : Nat} (p : Fin (n+1) → Word 6) : List Nat :=
  (q7Segment p 0 n).map pack
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pathList_length {n : Nat} (p : Fin (n+1) → Word 6) :
    (pathList p).length=n := by simp [pathList,q7Segment]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pathList_suffix {n : Nat} {p : Fin (n+1) → Word 6}
    (good : Ordered (@wordAdj 6) p) : InducedSuffix (pack (p 0)) (pathList p) := by
  have packed := packed_suffix (ordered_segment good n 0 (by omega))
  have z : getW p 0=p 0 := by simp [getW]
  rwa [z] at packed
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pathList_last {n : Nat} {p : Fin (n+1) → Word 6} (pos : 0<n) :
    (pathList p).getLastD (pack (p 0)) = pack (p ⟨n,by omega⟩) := by
  have getNe : n-1<n := by omega
  have last (xs : List Nat) (d : Nat) : xs.getLastD d = xs.getLast?.getD d := by
    cases xs with
    | nil => rfl
    | cons x xs => rw [List.getLast?_eq_some_getLast (by simp),List.getLastD.eq_def]; rfl
  rw [last,List.getLast?_eq_getElem?,pathList_length]
  unfold pathList q7Segment
  rw [List.getElem?_map,List.getElem?_ofFn,dif_pos getNe]
  simp only [Option.map_some,Option.getD_some,getW]
  rw [dif_pos (by omega)]
  exact congrArg pack (congrArg p (Fin.ext (by change 0+1+(n-1)=n; omega)))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem occupied_is_site {n : Nat} {p : Fin (n+1) → Word 6} (zero : pack (p 0)=0) {v : Nat} :
    ((1 : Nat) ||| drawn (pathList p)).testBit v=true ↔ ∃ i, v=pack (p i) := by
  rw [Nat.testBit_or,Bool.or_eq_true,drawn_spec]
  have zz : (1:Nat).testBit v=decide (0=v) := oneBitTest 0 v
  rw [zz,decide_eq_true_eq]
  constructor
  · rintro (eq|inside)
    · exact ⟨0,eq.symm.trans zero.symm⟩
    · obtain ⟨i,_,eq⟩ := numeric_member p inside
      exact ⟨i,eq⟩
  · rintro ⟨i,rfl⟩
    by_cases h : i.val=0
    · left
      rw [show i=0 from Fin.ext h,zero]
    · right
      unfold pathList q7Segment
      apply List.mem_map.mpr
      refine ⟨p i, List.mem_ofFn.mpr ?_,rfl⟩
      have hlt := i.isLt
      let j : Fin n := ⟨i.val-1,by omega⟩
      refine ⟨j,?_⟩
      have bound : 0+1+j.val<n+1 := by dsimp [j]; omega
      simp only [getW,dif_pos bound]
      congr 1
      exact Fin.ext (by dsimp [j]; omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem zero_starts {n : Nat} {p : Fin (n+1) → Word 6}
    (good : Ordered (@wordAdj 6) p) (zero : pack (p 0)=0) :
    Tail 0 (starting cfg).free (pathList p) := by
  have h := pathList_suffix good
  rw [zero] at h
  apply suffix_has_trace (by decide) h (numeric_segment_nodup good n 0 (by omega))
  intro v hv
  obtain ⟨bound,nz⟩ := numeric_zero_avoided good zero hv
  have vb : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  have zb : (1:Nat).testBit v=false :=
    (oneBitTest 0 v).trans (decide_eq_false (Ne.symm nz))
  exact ⟨bound,by simp [starting,Nat.testBit_xor,vb,zb]⟩
set_option maxHeartbeats 600000000 in
theorem complement_has {mask v : Nat} (bound : v<64) (notIn : mask.testBit v=false) :
    (cfg.all ^^^ mask).testBit v=true := by
  have vb : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  simp [Nat.testBit_xor,vb,notIn]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem no_center_length {b : Nat} (pos : 0<b)
    (checked : (endpoints l6 b (starting l6)).all
      (fun pair => endpointCheck l6 (49-b) pair.1 pair.2)=true)
    {a c : Nat} (size : a+b+c=49) : ¬ Nonempty (ThreeRuns (@wordAdj 6) a b c) := by
  rintro ⟨t⟩
  let aLast : Fin (a+1) := ⟨a,by omega⟩
  let bLast : Fin (b+1) := ⟨b,by omega⟩
  have middleAdj : AdjSeq (t.middle 0) (q7Segment t.middle 0 b) := by
    simpa [getW] using suffix_adj (ordered_segment t.middleOrdered b 0 (by omega))
  obtain ⟨f,iso,origin,normal⟩ := root_and_normalize (t.middle 0) (q7Segment t.middle 0 b) middleAdj
  let m := f ∘ t.middle
  let l := fun i : Fin (a+1) => f (t.left i.rev)
  let r := f ∘ t.right
  have preserved {k : Nat} {g' : Fin (k+1) → Word 6} (o : Ordered (@wordAdj 6) g') :
      Ordered (@wordAdj 6) (f ∘ g') :=
    ⟨fun _ _ h => o.1 (iso.1 h),fun i j => (iso.2 _ _).trans (o.2 i j)⟩
  have mo : Ordered (@wordAdj 6) m := preserved t.middleOrdered
  have lo : Ordered (@wordAdj 6) l := preserved (reverse_ordered t.leftOrdered)
  have ro : Ordered (@wordAdj 6) r := preserved t.rightOrdered
  have mzero : pack (m 0)=0 := by change pack (f (t.middle 0))=0; rw [origin,pack_zero]
  have mstart : l 0 = m 0 := by
    apply congrArg f
    apply (t.leftOverlap _ 0).mpr
    simp
  have mend : m bLast = r 0 :=
    congrArg f ((t.rightOverlap bLast 0).mpr ⟨rfl,rfl⟩)
  let tailM := pathList m
  let mask := 1 ||| drawn tailM
  let endpoint := pack (m bLast)
  have mNorm : NormalTail 0 0 tailM := by
    have h : NormalSeq 0 (m 0) (q7Segment m 0 b) := by
      rw [show q7Segment m 0 b = (q7Segment t.middle 0 b).map f from segment_maps t.middle f]
      exact normal
    simpa only [mzero,tailM,pathList] using normal_pack h
  have terminal := has_endpoint (zero_starts mo mzero) mNorm (selected:=1)
  have lastEq := pathList_last (p:=m) pos
  rw [mzero] at lastEq
  rw [pathList_length m,lastEq] at terminal
  change (mask,endpoint) ∈ endpoints cfg b (starting cfg) at terminal
  have literal : cfg=l6 := configure6_exact
  rw [literal] at terminal
  have yes := List.all_eq_true.mp checked _ terminal
  change endpointCheck l6 (49-b) mask endpoint=true at yes
  rw [←literal] at yes
  have endBound : endpoint<64 := pack_lt _
  have endNz : endpoint≠0 := by
    intro e
    have ix := mo.1 (pack_injective (e.trans mzero.symm))
    have ev := congrArg Fin.val ix
    change b=0 at ev
    omega
  have endInside : mask.testBit endpoint=true :=
    (occupied_is_site mzero).mpr ⟨bLast,rfl⟩
  have leftApart (u : Nat) (h : u ∈ pathList l) :
      u<64 ∧ (xS cfg endpoint (cfg.all ^^^ mask)).testBit u=true := by
    obtain ⟨i,ipos,rfl⟩ := numeric_member l h
    have vb := pack_lt (l i)
    have notIn : mask.testBit (pack (l i))=false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨j,eq⟩ := (occupied_is_site mzero).mp hit
      have h' := ((t.leftOverlap i.rev j).mp (iso.1 (pack_injective eq))).1
      simp [Fin.val_rev] at h'
      omega
    have sep := t.separated i.rev 0
    have sameEnd : endpoint = pack (r 0) := congrArg pack mend
    have different : pack (l i) ≠ endpoint := by
      rw [sameEnd]
      intro x
      exact sep.1 (iso.1 (pack_injective x))
    have noEdge : singleFlip 6 endpoint (pack (l i))=false := by
      rw [sameEnd]
      apply Bool.eq_false_iff.mpr
      intro x
      exact sep.2 (wordAdj_sym 6 ((iso.2 _ _).mp ((packAdj _ _).mp x)))
    exact ⟨vb,excludeSite_preserves endBound vb (complement_has vb notIn) different noEdge⟩
  have rightApart (u : Nat) (h : u ∈ pathList r) :
      u<64 ∧ (xS cfg 0 (cfg.all ^^^ mask)).testBit u=true := by
    obtain ⟨i,ipos,rfl⟩ := numeric_member r h
    have vb := pack_lt (r i)
    have notIn : mask.testBit (pack (r i))=false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨j,eq⟩ := (occupied_is_site mzero).mp hit
      have h' := ((t.rightOverlap j i).mp (iso.1 (pack_injective eq.symm))).2
      omega
    have sep := t.separated aLast i
    have rootWord : f (t.left aLast)=m 0 :=
      congrArg f ((t.leftOverlap aLast 0).mpr ⟨rfl,rfl⟩)
    have root : pack (f (t.left aLast))=0 := (congrArg pack rootWord).trans mzero
    have different : pack (r i) ≠ 0 := by
      intro x
      exact sep.1 (iso.1 (pack_injective (root.trans x.symm)))
    have noEdge : singleFlip 6 0 (pack (r i))=false := by
      apply Bool.eq_false_iff.mpr
      intro x
      rw [← root] at x
      exact sep.2 ((iso.2 _ _).mp ((packAdj _ _).mp x))
    exact ⟨vb,excludeSite_preserves (by decide) vb (complement_has vb notIn) different noEdge⟩
  have leftTrail : Tail 0 (xS cfg endpoint (cfg.all ^^^ mask)) (pathList l) := by
    apply suffix_has_trace (by decide) _ (numeric_segment_nodup lo a 0 (by omega)) leftApart
    have h := pathList_suffix lo
    rwa [mstart,mzero] at h
  have rightTrail : InducedSuffix endpoint (pathList r) := by
    have h := pathList_suffix ro
    rwa [←mend] at h
  have between (u : Nat) (hu : u ∈ pathList l) (v : Nat) (hv : v ∈ pathList r) :
      v≠u ∧ singleFlip 6 u v=false := by
    obtain ⟨i,_,rfl⟩ := numeric_member l hu
    obtain ⟨j,_,rfl⟩ := numeric_member r hv
    have sep := t.separated i.rev j
    exact ⟨fun e => sep.1 (iso.1 (pack_injective e.symm)),
      Bool.eq_false_iff.mpr (fun e => sep.2 ((iso.2 _ _).mp ((packAdj _ _).mp e)))⟩
  have no := endpoint_sound_at (rem:=49-b) endBound endNz endInside (pathList_length l)
    (by rw [pathList_length l,pathList_length r]; omega) leftTrail rightTrail
    (numeric_segment_nodup ro c 0 (by omega)) rightApart between
  rw [no] at yes
  cases yes
end SnakeCenterCert
end
section
namespace SnakeCenterExtend
open SnakeCenter SnakeCenterCert SPP SnakePairSecond SnakePairFirst
  SnakePairLink SnakePairTail SPL LeftToSolvePilot
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem alternate_prefix {c : Bool} {xs ys : List Bool}
    (h : Alternates c (xs ++ ys)) : Alternates c xs := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih => exact ⟨h.1,ih h.2⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem tail_prefix {x f : Nat} {xs : List Nat} {z : Nat}
    (h : Tail x f (xs ++ [z])) : Tail x f xs := by
  induction xs generalizing x f with
  | nil => exact .nil _ _
  | cons u us ih =>
    cases h with
    | cons i b hx st good rest =>
      refine .cons i b hx st ⟨?_,?_,?_⟩ (ih rest)
      · exact (List.nodup_append.mp good.1).1
      · exact fun v hv => good.2.1 v (List.mem_append_left _ hv)
      · apply alternate_prefix (ys:=[SnakePairParity.color z])
        have a := good.2.2
        change Alternates (SnakePairParity.color x) (((u::us)++[z]).map SnakePairParity.color) at a
        simpa only [List.map_append,List.map_cons,List.map_nil] using a
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem normal_prefix {x used : Nat} {xs : List Nat} {z : Nat}
    (h : NormalTail used x (xs ++ [z])) : NormalTail used x xs := by
  induction xs generalizing x used with
  | nil => exact .nil _ _
  | cons u us ih =>
    cases h with
    | cons i b canonical st rest => exact .cons i b canonical st (ih rest)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem induced_snoc {x : Nat} {xs : List Nat} {z : Nat}
    (h : InducedSuffix x (xs ++ [z])) :
    singleFlip 6 (xs.getLastD x) z = true ∧
      ∀ v ∈ x::xs, v ≠ xs.getLastD x → singleFlip 6 v z = false := by
  induction xs generalizing x with
  | nil => exact ⟨h.1, by simp⟩
  | cons u us ih =>
    obtain ⟨h1,h2⟩ := ih h.2.2
    rw [List.getLastD_cons]
    constructor
    · exact h1
    · intro v hv hn
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.2.1 z (List.mem_append_right _ (by simp))
      · exact h2 v hv hn
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem drawn_snoc (xs : List Nat) (z : Nat) :
    drawn (xs ++ [z]) = drawn xs ||| oneBit z := by
  induction xs with
  | nil => simp [drawn]
  | cons x xs ih => simp [drawn,ih,Nat.or_assoc]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem traced_prefix_row {xs : List Nat} {z : Nat}
    (tr : Tail 0 (starting cfg).free (xs ++ [z]))
    (no : NormalTail 0 0 (xs ++ [z])) :
    ((1 ||| drawn xs), xs.getLastD 0) ∈ endpoints l6 xs.length (starting l6) := by
  rw [← configure6_exact]
  exact has_endpoint (tail_prefix tr) (normal_prefix no) (selected:=1)
def extendRow (row : Nat × Nat) : List (Nat × Nat) :=
  (List.range 6).filterMap fun i =>
    let z := row.2 ^^^ 2^i
    if !row.1.testBit z && (l6.adj[z]! &&& row.1 == oneBit row.2) then
      some (row.1 ||| oneBit z,z)
    else none
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem flip_swap {x y : Nat} (h : singleFlip 6 x y = true) :
    singleFlip 6 y x = true := by
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  refine ⟨i,hi,?_⟩
  have e : x ^^^ 2 ^ i = y := by simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mp he)
  have e' : y ^^^ 2 ^ i = x := by rw [←e,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mpr e')
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem last_mem_head (a : Nat) (xs : List Nat) : xs.getLastD a ∈ a::xs := by
  induction xs generalizing a with
  | nil => simp
  | cons u us ih =>
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem a (ih u)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem snoc_in_extensions {xs : List Nat} {z : Nat} (bound : z<64)
    (route : InducedSuffix 0 (xs ++ [z])) (fresh : z ∉ (0::xs)) :
    (1 ||| drawn (xs ++ [z]),z) ∈ extendRow (1 ||| drawn xs,xs.getLastD 0) := by
  let m := 1 ||| drawn xs
  let h := xs.getLastD 0
  have occ (v : Nat) : m.testBit v = true ↔ v ∈ 0::xs := by
    have root := oneBitTest 0 v
    change (1:Nat).testBit v = _ at root
    rw [show m=1 ||| drawn xs from rfl,Nat.testBit_or,Bool.or_eq_true,root,
      drawn_spec,decide_eq_true_eq,List.mem_cons,eq_comm (a:=0)]
  have nz : m.testBit z=false := Bool.eq_false_iff.mpr (fun hz => fresh ((occ z).mp hz))
  obtain ⟨step,no⟩ := induced_snoc route
  change singleFlip 6 h z=true at step
  have mx : l6.adj[z]! &&& m = oneBit h := by
    apply Nat.eq_of_testBit_eq
    intro v
    rw [Nat.testBit_and,oneBitTest,←configure6_exact]
    change (cfg.adj[z]!.testBit v && m.testBit v) = decide (h=v)
    rw [neighbors_exact bound]
    by_cases eq : h=v
    · subst v
      rw [show decide (h=h)=true by simp,flip_swap step,(occ h).mpr (last_mem_head 0 xs)]
      decide
    · rw [decide_eq_false eq]
      cases hv : m.testBit v
      · simp
      · have bad : singleFlip 6 z v=false := Bool.eq_false_iff.mpr
            (fun e => by
              have hh := no v ((occ v).mp hv) (Ne.symm eq)
              rw [flip_swap e] at hh
              cases hh)
        simp [bad]
  obtain ⟨i,hi,he⟩ := List.any_eq_true.mp step
  have e : h ^^^ 2 ^ i = z := by simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mp he)
  unfold extendRow
  apply List.mem_filterMap.mpr
  refine ⟨i,hi,?_⟩
  change (if !(m.testBit (h ^^^ 2^i)) && (l6.adj[h ^^^ 2^i]! &&& m == oneBit h)
      then some (m ||| oneBit (h ^^^ 2^i),h ^^^ 2^i) else none) =
    some (1 ||| drawn (xs ++ [z]),z)
  rw [e,nz,mx,drawn_snoc]
  simp [m,Nat.or_assoc]
set_option maxHeartbeats 600000000 in
theorem covered_by_extension {n : Nat} {xs : List Nat} {z : Nat} {known : Nat × Nat → Bool}
    (len : xs.length=n) (bound : z<64)
    (trace : Tail 0 (starting cfg).free (xs ++ [z]))
    (norm : NormalTail 0 0 (xs ++ [z]))
    (route : InducedSuffix 0 (xs ++ [z])) (fresh : z ∉ (0::xs))
    (closed : ∀ p ∈ endpoints l6 n (starting l6), ∀ q ∈ extendRow p, known q=true) :
    known (1 ||| drawn (xs ++ [z]),z) = true := by
  have preRow := traced_prefix_row trace norm
  rw [len] at preRow
  exact closed _ preRow _ (snoc_in_extensions bound route fresh)
end SnakeCenterExtend
end
section
namespace SnakeForestInterior
open SFS SPP SnakePairCounts SnakePairParity
  SnakePairSecond SnakePairTail LeftToSolvePilot
def eligible (c : Config) (av x : Nat) : Bool :=
  av.testBit x && (2 ≤ popBytes c.bytes (av &&& c.adj[x]!))
def enoughInterior (c : Config) (r av : Nat) : Bool :=
  if r < 2 then true
  else r-1 ≤ (List.range (2^c.dim)).countP (eligible c av)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem has_two {av x a b : Nat} (hx : x<64) (ha : a<64) (hb : b<64)
    (distinct : a≠b) (ax : singleFlip 6 x a=true) (bx : singleFlip 6 x b=true)
    (af : av.testBit a=true) (bf : av.testBit b=true) (xf : av.testBit x=true) :
    eligible cfg av x = true := by
  have c8 : cfg.bytes=8 := rfl
  simp only [eligible,xf,Bool.true_and,decide_eq_true_eq,c8,popBytes_exact]
  change 2 ≤ countBits (av &&& cfg.adj[x]!) 64
  rw [countBits,List.countP_eq_length_filter]
  have nd : ([a,b] : List Nat).Nodup := by simp [distinct]
  apply nd.length_le_of_subset
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr ha, by
      rw [Nat.testBit_and,af,neighbors_exact hx,ax]; rfl⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr hb, by
      rw [Nat.testBit_and,bf,neighbors_exact hx,bx]; rfl⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem interior_ok {av x : Nat} {xs : List Nat}
    (ind : InducedSuffix x xs) (nd : (x::xs).Nodup)
    (fit : ∀ v ∈ x::xs, v<64 ∧ av.testBit v=true) :
    ∀ v ∈ xs.dropLast, eligible cfg av v = true := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    cases ys with
    | nil => simp
    | cons z zs =>
      intro v hv
      change v ∈ y :: (z::zs).dropLast at hv
      have fitY := fit y (by simp)
      rcases List.mem_cons.mp hv with e | h
      · subst v
        have fitX := fit x (by simp)
        have fitZ := fit z (by simp)
        have nxz : x≠z := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
        have d1 : singleFlip 6 y x=true := SnakeCenterExtend.flip_swap ind.1
        have d2 : singleFlip 6 y z=true := ind.2.2.1
        exact has_two fitY.1 fitX.1 fitZ.1 nxz d1 d2 fitX.2 fitZ.2 fitY.2
      · exact ih ind.2.2 (List.nodup_cons.mp nd).2
          (fun u hu => fit u (List.mem_cons_of_mem x hu)) v h
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem enoughInterior_sound {r av : Nat} (o : OtherPath r) (fit : Fits o av) :
    enoughInterior cfg r av=true := by
  unfold enoughInterior
  by_cases h : r<2
  · simp [h]
  · simp only [h,if_false,decide_eq_true_eq]
    have n : 2^cfg.dim=64 := rfl
    rw [n,List.countP_eq_length_filter]
    rw [←o.length,←List.length_dropLast]
    apply ((List.nodup_cons.mp o.nodup).2.sublist (List.dropLast_sublist o.suffix)).length_le_of_subset
    intro v hv
    exact List.mem_filter.mpr ⟨List.mem_range.mpr ((fit v
      (List.mem_cons_of_mem _ ((List.dropLast_sublist o.suffix).subset hv))).1),interior_ok o.induced o.nodup fit v hv⟩
end SnakeForestInterior
end
section
namespace SnakeInteriorFast
open SFS SPP SnakePairCounts SnakePairParity SnakePairSecond
  SnakePairTail LeftToSolvePilot
def lo (i : Nat) : Nat :=
  (#[6148914691236517205,3689348814741910323,1085102592571150095,
     71777214294589695,281470681808895,4294967295] : Array Nat)[i]?.getD 0
def shiftAxis (i av : Nat) : Nat :=
  ((av &&& lo i) <<< 2^i) ||| ((av &&& (18446744073709551615 ^^^ lo i)) >>> 2^i)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem axis_exact {i x av : Nat} (hi : i<6) (hx : x<64) :
    (shiftAxis i av).testBit x = av.testBit (x ^^^ 2^i) := by
  have side :
      ∀ (j : Fin 6) (z : Fin 64),
        if z.val.testBit j.val then
          2^j.val ≤ z.val ∧ (lo j.val).testBit (z.val-2^j.val)=true ∧
            z.val ^^^ 2^j.val=z.val-2^j.val ∧
            (18446744073709551615 ^^^ lo j.val).testBit (2^j.val+z.val)=false
        else
          (18446744073709551615 ^^^ lo j.val).testBit (2^j.val+z.val)=true ∧
            z.val ^^^ 2^j.val=2^j.val+z.val ∧
            (z.val < 2^j.val ∨ (lo j.val).testBit (z.val-2^j.val)=false) := by
    decide +kernel
  have h := side ⟨i,hi⟩ ⟨x,hx⟩
  simp only [shiftAxis,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Nat.testBit_and]
  cases b : x.testBit i with
  | false =>
    simp only [b,Bool.false_eq_true,if_false] at h
    obtain ⟨hit,eq,miss⟩ := h
    rw [eq,hit]
    rcases miss with lt | z
    · simp [decide_eq_false (Nat.not_le.mpr lt)]
    · simp [z]
  | true =>
    simp only [b,if_true] at h
    obtain ⟨bound,hit,eq,miss⟩ := h
    simp [eq,hit,miss,bound]
def seen (av : Nat) : List Nat → Nat × Nat
  | [] => (0,0)
  | i::xs =>
    let old := seen av xs
    let dir := shiftAxis i av
    (old.1 ||| dir, old.2 ||| (old.1 &&& dir))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem seen_one {av x i : Nat} {xs : List Nat} (mem : i∈xs)
    (bit : (shiftAxis i av).testBit x=true) :
    (seen av xs).1.testBit x = true := by
  induction xs with
  | nil => cases mem
  | cons j js ih =>
    rcases List.mem_cons.mp mem with e | h
    · subst j
      simp [seen,Nat.testBit_or,bit]
    · simp [seen,Nat.testBit_or,ih h]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem seen_two {av x i j : Nat} {xs : List Nat}
    (mi : i∈xs) (mj : j∈xs) (neq : i≠j)
    (bi : (shiftAxis i av).testBit x=true) (bj : (shiftAxis j av).testBit x=true) :
    (seen av xs).2.testBit x = true := by
  induction xs with
  | nil => cases mi
  | cons k ks ih =>
    rcases List.mem_cons.mp mi with ei | hi <;>
      rcases List.mem_cons.mp mj with ej | hj
    · exact False.elim (neq (ei.trans ej.symm))
    · subst k
      simp [seen,Nat.testBit_or,Nat.testBit_and,seen_one hj bj,bi]
    · subst k
      simp [seen,Nat.testBit_or,Nat.testBit_and,seen_one hi bi,bj]
    · simp [seen,Nat.testBit_or,ih hi hj]
def innerMask (c : Config) (av : Nat) : Nat := av &&& (seen av (List.range c.dim)).2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem two_in_mask {av x a b : Nat} (hx : x<64)
    (distinct : a≠b) (ax : singleFlip 6 x a=true) (bx : singleFlip 6 x b=true)
    (af : av.testBit a=true) (bf : av.testBit b=true) (xf : av.testBit x=true) :
    (innerMask cfg av).testBit x = true := by
  obtain ⟨i,hi,ia⟩ := List.any_eq_true.mp ax
  obtain ⟨j,hj,jb⟩ := List.any_eq_true.mp bx
  have e1 : x ^^^ 2^i = a := by simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp ia
  have e2 : x ^^^ 2^j = b := by simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp jb
  have ne : i≠j := fun e => distinct (e1.symm.trans (e ▸ e2))
  have bi : (shiftAxis i av).testBit x=true := by rw [axis_exact (List.mem_range.mp hi) hx,e1,af]
  have bj : (shiftAxis j av).testBit x=true := by rw [axis_exact (List.mem_range.mp hj) hx,e2,bf]
  change (av &&& (seen av (List.range 6)).2).testBit x=true
  simp [Nat.testBit_and,xf,seen_two hi hj ne bi bj]
def enoughFast (c : Config) (r av : Nat) : Bool :=
  if r<2 then true else
    let inner := innerMask c av
    r-1 ≤ popBytes c.bytes inner &&
      ((r-1)/2 ≤ popBytes c.bytes (inner &&& c.even) &&
        (r-1)/2 ≤ popBytes c.bytes (inner &&& c.odd))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem enoughFast_sound {r av : Nat} (o : OtherPath r) (fit : Fits o av) :
    enoughFast cfg r av=true := by
  have covers {x : Nat} {xs : List Nat}
      (ind : InducedSuffix x xs) (nd : (x::xs).Nodup)
      (ft : ∀ v ∈ x::xs, v<64 ∧ av.testBit v=true) :
      ∀ v ∈ xs.dropLast, (innerMask cfg av).testBit v = true := by
    induction xs generalizing x with
    | nil => simp
    | cons y ys ih =>
      cases ys with
      | nil => simp
      | cons z zs =>
        intro v hv
        change v ∈ y :: (z::zs).dropLast at hv
        rcases List.mem_cons.mp hv with e | h
        · subst v
          have fitX := ft x (by simp)
          have fitY := ft y (by simp)
          have fitZ := ft z (by simp)
          have nxz : x≠z := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
          exact two_in_mask fitY.1 nxz (SnakeCenterExtend.flip_swap ind.1) ind.2.2.1 fitX.2 fitZ.2 fitY.2
        · exact ih ind.2.2 (List.nodup_cons.mp nd).2
            (fun u hu => ft u (List.mem_cons_of_mem x hu)) v h
  unfold enoughFast
  by_cases h : r<2
  · simp [h]
  · have bytes : cfg.bytes=8 := rfl
    simp only [h,if_false,Bool.and_eq_true,decide_eq_true_eq,bytes,popBytes_exact]
    let inner := innerMask cfg av
    have sub := List.dropLast_sublist o.suffix
    have nd := (List.nodup_cons.mp o.nodup).2.sublist sub
    have inside : ∀ v ∈ o.suffix.dropLast, v<64 ∧ inner.testBit v=true := by
      intro v hv
      exact ⟨(fit v (List.mem_cons_of_mem _ (sub.subset hv))).1,covers o.induced o.nodup fit v hv⟩
    have cap : r-1 ≤ countBits inner 64 := by
      rw [←o.length,←List.length_dropLast,countBits,List.countP_eq_length_filter]
      exact nd.length_le_of_subset (fun v hv =>
        List.mem_filter.mpr ⟨List.mem_range.mpr (inside v hv).1,(inside v hv).2⟩)
    have alt := induced_alternates o.induced (fit o.root (by simp)).1 (fun v hv => (fit v (by simp [hv])).1)
    have alt' : Alternates (color o.root) (o.suffix.dropLast.map color) := by
      rw [List.map_dropLast,List.dropLast_eq_take]
      apply SnakeCenterExtend.alternate_prefix (ys:=(o.suffix.map color).drop ((o.suffix.map color).length-1))
      simpa only [List.take_append_drop] using alt
    have each (b : Bool) : (r-1)/2 ≤ countBits (inner &&& palette b) 64 := by
      rw [←o.length,←List.length_dropLast]
      exact Nat.le_trans (SnakeForestJointBudget.color_at_least_half alt' b) (fits_color _ inner b nd inside)
    exact ⟨cap,each false,each true⟩
end SnakeInteriorFast
end
section
namespace SFE
open SnakeInteriorFast SnakeForestJointBudget SFS SPP SnakePairParity
  SnakePairSecond SnakePairTail SnakePairFirst SnakePairPrunedFirst SnakePairUnfoldedRight
  SPL LeftToSolvePilot
def sideMasks (c : Config) : Nat → Nat → Nat → List Nat
  | 0,x,_ => [oneBit x]
  | k+1,x,free =>
    if parityBudget c x free (k+1) then
      (nextRight c x free).flatMap (fun t =>
        (sideMasks c k t.1 t.2).map (fun m => oneBit x ||| m))
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem side_masks_sound {x free : Nat} {xs : List Nat} (t : Tail x free xs) :
    oneBit x ||| drawn xs ∈ sideMasks cfg xs.length x free := by
  induction t with
  | nil => simp [sideMasks,drawn]
  | @cons x free y ys i dim xb step good rest ih =>
    have allowed := budget_sound x free (y::ys) good.1 good.2.1 good.2.2
    change parityBudget cfg x free (ys.length+1)=true at allowed
    simp only [List.length_cons,sideMasks,allowed,if_true,List.mem_flatMap]
    refine ⟨(y,trim x free),?_,?_⟩
    · apply List.mem_filterMap.mpr
      exact ⟨i,List.mem_range.mpr dim,by simp [step.symm,trim,(good.2.1 y (by simp)).2]⟩
    · exact List.mem_map.mpr ⟨oneBit y ||| drawn ys,ih,rfl⟩
def companions (c : Config) (r av : Nat) : List Nat :=
  (List.range (2^c.dim)).flatMap (fun z =>
    if av.testBit z then sideMasks c r z (av &&& (c.all ^^^ oneBit z)) else [])
set_option maxHeartbeats 600000000 in
theorem companions_sound {r av : Nat} (o : OtherPath r) (fit : Fits o av) :
    oneBit o.root ||| drawn o.suffix ∈ companions cfg r av := by
  have root := fit o.root (by simp)
  have n : 2^cfg.dim=64 := rfl
  unfold companions
  rw [n]
  apply List.mem_flatMap.mpr
  refine ⟨o.root,List.mem_range.mpr root.1,?_⟩
  simp only [root.2,if_true,←o.length]
  apply side_masks_sound
  apply suffix_has_trace root.1 o.induced (List.nodup_cons.mp o.nodup).2
  intro v h
  obtain ⟨bound,bit⟩ := fit v (by simp [h])
  have new : (oneBit o.root).testBit v=false := by
    rw [oneBitTest]
    exact decide_eq_false (fun e => (List.nodup_cons.mp o.nodup).1 (e ▸ h))
  have inside : cfg.all.testBit v=true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  exact ⟨bound,by simp [Nat.testBit_and,Nat.testBit_xor,bit,inside,new]⟩
def eM (c : Config) (r edges : Nat) : Nat → State → Nat → List Nat
  | 0,s,av =>
    if extraBudget c r av && enoughFast c r av then (companions c r av).map (fun m => s.selected ||| m) else []
  | k+1,s,av =>
    if (extraBudget c r av && parityBudget c s.x s.free (k+1)) && jointBudget c edges (s.selected ||| s.free) then
      (next c s).flatMap (fun t => eM c r edges k t (xS c t.x av))
    else []
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem extremal_masks_sound {edges x free selected used av : Nat}
    {xs : List Nat}
    (normal : NormalTail used x xs)
    (trace : Tail x free xs) {r : Nat} (o : OtherPath r)
    (fit : Fits o av)
    (sub : ∀ v < 64, av.testBit v=true → free.testBit v=true)
    (separate : ∀ u ∈ xs, ∀ v ∈ o.root::o.suffix, v≠u ∧ singleFlip 6 u v=false)
    (nonadjacent : ∀ v < 64, av.testBit v=true → singleFlip 6 x v=false)
    {pre : List Nat} {start : Bool}
    (prefixBits : ∀ v ∈ pre, v<64 ∧ selected.testBit v=true)
    (len : (pre++xs).length + (o.root::o.suffix).length = edges+2)
    (nd : ((pre++xs)++(o.root::o.suffix)).Nodup)
    (alt : Alternates start ((pre++xs).map color)) :
    (selected ||| drawn xs) ||| (oneBit o.root ||| drawn o.suffix) ∈
      eM cfg r edges xs.length ⟨x,free,selected,used⟩ av := by
  induction normal generalizing free selected av pre with
  | nil =>
    have budget := (available_can_host o fit).1
    have goodInterior := enoughFast_sound o fit
    simp only [List.length_nil,eM,budget,goodInterior,Bool.and_self,if_true,drawn,Nat.or_zero]
    exact List.mem_map.mpr ⟨oneBit o.root ||| drawn o.suffix,companions_sound o fit,rfl⟩
  | @cons used x y ys i dim canonical flip norm ih =>
    cases trace with
    | @cons _ _ _ _ j jdim hx step good rest =>
      have ob := fit o.root (by simp)
      have oalt := induced_alternates o.induced ob.1 (fun v h => (fit v (by simp [h])).1)
      have oalt' : Alternates (!color o.root) ((o.root::o.suffix).map color) := by
        change (color o.root = !(!color o.root)) ∧ _
        exact ⟨by simp,oalt⟩
      have joint := prefix_pool_sound (Tail.cons j jdim hx step good rest)
        prefixBits fit sub len nd alt oalt'
      have ok := budget_sound x free (y::ys) good.1 good.2.1 good.2.2
      change parityBudget cfg x free (ys.length+1)=true at ok
      have budget := (available_can_host o fit).1
      simp only [List.length_cons,eM,budget,ok,joint,Bool.and_self,if_true]
      let t : State := ⟨y,trim x free,selected ||| oneBit y,max (i+1) used⟩
      apply List.mem_flatMap.mpr
      refine ⟨t,?_,?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i,List.mem_range.mpr (by change i < min 6 (used+1); omega),?_⟩
        simp [flip.symm,trim,t,(good.2.1 y (by simp)).2]
      · let av' := xS cfg y av
        have hy := (good.2.1 y (by simp)).1
        have fit' : Fits o av' := by
          intro v hv
          have h := fit v hv
          have sep := separate y (by simp) v hv
          exact ⟨h.1,excludeSite_preserves hy h.1 h.2 sep.1 sep.2⟩
        have sub' : ∀ v < 64, av'.testBit v=true → (trim x free).testBit v=true := by
          intro v hv h
          have prev := excludeSite_subset h
          exact remains_free hx hv (sub v hv prev) (nonadjacent v hv prev)
        have p' : ∀ v ∈ pre++[y], v<64 ∧ (selected ||| oneBit y).testBit v=true := by
          intro v h
          rcases List.mem_append.mp h with h | h
          · have b := prefixBits v h
            exact ⟨b.1,by simp [Nat.testBit_or,b.2]⟩
          · have same : v=y := by simpa using h
            subst v
            exact ⟨hy,by simp [Nat.testBit_or,oneBitTest]⟩
        have same : (pre++[y])++ys = pre++(y::ys) := by simp [List.append_assoc]
        have done := ih rest fit' sub'
          (fun u hu v hv => separate u (by simp [hu]) v hv)
          (fun v hv h => excludeSite_nonadjacent hy hv h)
          p' (by rw [same]; exact len) (by rw [same]; exact nd) (by rw [same]; exact alt)
        simpa only [drawn,Nat.or_assoc,t,av'] using done
end SFE
end
section
namespace C3Geometry
open SFE SnakeForestJointBudget SnakeForestCert
open SnakePairRoute SnakePairPacking SnakeJointNormal SnakePairSecond SnakePairTail
  SPP SnakePairFirst SnakePairParity SPL SnakePairPrunedFirst
  SFS SnakeTwoForest SnakeCut SnakeOneCrossing LeftToSolvePilot
set_option maxHeartbeats 600000000 in
theorem cover_separate {a b edges : Nat} (w : Separate (@wordAdj 6) a b)
    (total : a+b=edges) :
    ∃ f : Word 6 → Word 6,
      (∀ x y, @wordAdj 6 (f x) (f y) ↔ @wordAdj 6 x y) ∧ Function.Injective f ∧
      let l := f ∘ w.left
      let r := f ∘ w.right
      let vs := pack (l 0) :: (q7Segment l 0 a).map pack
      let ws := pack (r 0) :: (q7Segment r 0 b).map pack
      drawn (vs++ws) ∈ eM l6 b edges a (starting l6) (startAvailable l6) := by
  have firstWord := ordered_segment w.leftOrdered a 0 (by omega)
  have adj : AdjSeq (w.left 0) (q7Segment w.left 0 a) := by
    simpa [getW] using suffix_adj firstWord
  obtain ⟨f,iso,origin,norm⟩ := root_and_normalize (w.left 0) (q7Segment w.left 0 a) adj
  let l := f ∘ w.left
  let r := f ∘ w.right
  have orderedL : Ordered (@wordAdj 6) l :=
    ⟨fun _ _ h => w.leftOrdered.1 (iso.1 h),fun i j => (iso.2 _ _).trans (w.leftOrdered.2 i j)⟩
  have orderedR : Ordered (@wordAdj 6) r :=
    ⟨fun _ _ h => w.rightOrdered.1 (iso.1 h),fun i j => (iso.2 _ _).trans (w.rightOrdered.2 i j)⟩
  have lzero : pack (l 0) = 0 := by
    change pack (f (w.left 0)) = 0
    rw [origin,pack_zero]
  let ll := (q7Segment l 0 a).map pack
  let rr := (q7Segment r 0 b).map pack
  have lenL : ll.length = a := by simp [ll,q7Segment]
  have lenR : rr.length = b := by simp [rr,q7Segment]
  have lSuffix : InducedSuffix 0 ll := by
    have proof := packed_suffix (ordered_segment orderedL a 0 (by omega))
    change InducedSuffix (pack (getW l 0)) ll at proof
    have z : pack (getW l 0)=0 := by simpa [getW] using lzero
    rwa [z] at proof
  have rSuffix : InducedSuffix (pack (r 0)) rr := by
    have proof := packed_suffix (ordered_segment orderedR b 0 (by omega))
    change InducedSuffix (pack (getW r 0)) rr at proof
    have z : pack (getW r 0)=pack (r 0) := by simp [getW]
    rwa [z] at proof
  have lTrace : Tail 0 (starting cfg).free ll := by
    apply suffix_has_trace (by decide) lSuffix (numeric_segment_nodup orderedL a 0 (by omega))
    intro v hv
    obtain ⟨bound,nz⟩ := numeric_zero_avoided orderedL lzero hv
    have first : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    have zeroBit : (1:Nat).testBit v=false := by
      simpa [oneBit] using (oneBitTest 0 v).trans (decide_eq_false (Ne.symm nz))
    exact ⟨bound,by simp [starting,Nat.testBit_xor,first,zeroBit]⟩
  have lNorm : NormalTail 0 0 ll := by
    have h : NormalSeq 0 (l 0) (q7Segment l 0 a) := by
      rw [show q7Segment l 0 a = (q7Segment w.left 0 a).map f from segment_maps w.left f]
      exact norm
    simpa only [lzero,ll] using normal_pack h
  have rNoRepeat : (pack (r 0)::rr).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,numeric_segment_nodup orderedR b 0 (by omega)⟩
    intro repeated
    obtain ⟨j,pos,e⟩ := numeric_member r repeated
    have e' := orderedR.1 (pack_injective e)
    have zero := congrArg Fin.val e'
    change 0=j.val at zero
    omega
  let other : OtherPath b := ⟨pack (r 0),rr,lenR,rSuffix,rNoRepeat⟩
  have member (v : Nat) (hv : v ∈ other.root::other.suffix) :
      ∃ j, v=pack (r j) := by
    change v ∈ pack (r 0)::rr at hv
    rcases List.mem_cons.mp hv with same | rest
    · exact ⟨0,same⟩
    · obtain ⟨j,_,eq⟩ := numeric_member r rest
      exact ⟨j,eq⟩
  have apart (i : Fin (a+1)) (v : Nat) (hv : v ∈ other.root::other.suffix) :
      v≠pack (l i) ∧ singleFlip 6 (pack (l i)) v=false := by
    obtain ⟨j,rfl⟩ := member v hv
    constructor
    · intro e
      exact (w.apart i j).1 ((iso.1 (pack_injective e)).symm)
    · apply Bool.eq_false_iff.mpr
      intro e
      exact (w.apart i j).2 ((iso.2 _ _).mp ((packAdj _ _).mp e))
  have fit : Fits other (startAvailable cfg) := by
    intro v hv
    obtain ⟨j,eq⟩ := member v hv
    have bound : v<64 := eq ▸ pack_lt _
    have present : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bound
    obtain ⟨different,notAdj⟩ := apart 0 v hv
    rw [lzero] at different notAdj
    exact ⟨bound,excludeSite_preserves (by decide) bound present different notAdj⟩
  have lNoRepeat : (0::ll).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,numeric_segment_nodup orderedL a 0 (by omega)⟩
    intro mem
    exact (numeric_zero_avoided orderedL lzero mem).2 rfl
  have joined : ((0::ll)++(other.root::other.suffix)).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨lNoRepeat,other.nodup,?_⟩
    intro u hu v hv same
    rcases List.mem_cons.mp hu with h | h
    · have bad := (apart 0 v hv).1
      rw [lzero] at bad
      exact bad (same.symm.trans h)
    · obtain ⟨i,_,e⟩ := numeric_member l h
      exact (apart i v hv).1 (same.symm.trans e)
  have startSubset : ∀ v < 64, (startAvailable cfg).testBit v=true →
      (starting cfg).free.testBit v=true := by
    intro v hv h
    change (xS cfg 0 cfg.all).testBit v = true at h
    have all : cfg.all.testBit v=true := by
      change (2^64-1).testBit v=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hv
    change (cfg.all ^^^ 1).testBit v=true
    simp only [xS,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,all,
      Bool.and_eq_true] at h
    cases b : (1:Nat).testBit v <;> simp_all [oneBit]
  have len : ([0]++ll).length + (other.root::other.suffix).length=edges+2 := by
    simp [lenL,other,lenR]
    omega
  have tailAlt := induced_alternates lSuffix (by decide)
    (fun v h => (tail_fits lTrace v h).1)
  have fullAlt : Alternates (!color 0) (([0]++ll).map color) := by
    change (color 0 = !(!color 0)) ∧ _
    exact ⟨by simp,tailAlt⟩
  have h := extremal_masks_sound (edges:=edges) (selected:=1) lNorm lTrace other fit startSubset
    (fun u hu v hv => by
      obtain ⟨i,_,rfl⟩ := numeric_member l hu
      exact apart i v hv)
    (fun v hv h => excludeSite_nonadjacent (by decide : 0<64) hv h)
    (pre:=[0]) (by
      intro v hv
      have e : v=0 := List.mem_singleton.mp hv
      subst v
      decide)
    len joined fullAlt
  refine ⟨f,fun x y => iso.2 x y,fun _ _ e => iso.1 e,?_⟩
  change drawn ((pack (l 0)::ll)++(other.root::other.suffix)) ∈
    eM l6 b edges a (starting l6) (startAvailable l6)
  have append_draw (p q : List Nat) : drawn (p++q)=drawn p ||| drawn q := by
    induction p with
    | nil => simp [drawn]
    | cons u us ih => simp [drawn,ih,Nat.or_assoc]
  rw [append_draw,lzero]
  simp only [drawn]
  change (1 ||| drawn ll) ||| (oneBit other.root ||| drawn other.suffix) ∈ _
  change _ ∈ eM cfg b edges ll.length (starting cfg) (startAvailable cfg) at h
  rwa [lenL,show cfg=l6 from configure6_exact] at h
end C3Geometry
end
section
namespace SnakeCross45
open SnakeCut
def render (s : Bool) : List Nat → List Bool
  | [] => []
  | a::as => List.replicate (a+1) s ++ render (!s) as
set_option maxHeartbeats 600000000 in
theorem change_shape (s : Bool) (xs : List Bool) :
    ∃ a lengths, lengths.length = changes s xs ∧
      xs = List.replicate a s ++ render (!s) lengths := by
  induction xs generalizing s with
  | nil => exact ⟨0, [], rfl, rfl⟩
  | cons b bs ih =>
    by_cases h : s=b
    · subst b
      obtain ⟨a, ls, hlen, hshape⟩ := ih s
      exact ⟨a+1, ls, by simpa [changes] using hlen, by simp [List.replicate_succ, hshape]⟩
    · have hb : b = !s := by cases s <;> cases b <;> simp_all
      subst b
      obtain ⟨a, ls, hlen, hshape⟩ := ih (!s)
      refine ⟨0, a::ls, ?_, ?_⟩
      · simp [changes, h, hlen, Nat.add_comm]
      · simp [render, List.replicate_succ, hshape]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem list4 {α : Type} (ls : List α) (h : ls.length=4) :
    ∃ a b c d, ls=[a,b,c,d] := by
  cases ls with
  | nil => simp at h
  | cons a ls =>
    cases ls with
    | nil => simp at h
    | cons b ls =>
      cases ls with
      | nil => simp at h
      | cons c ls =>
        cases ls with
        | nil => simp at h
        | cons d ls =>
          have hz : ls.length=0 := by simp only [List.length_cons] at h; omega
          rw [List.length_eq_zero_iff] at hz
          exact ⟨a,b,c,d,by rw [hz]⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem list5 {α : Type} (ls : List α) (h : ls.length=5) :
    ∃ a b c d e, ls=[a,b,c,d,e] := by
  cases ls with
  | nil => simp at h
  | cons a ls =>
    obtain ⟨b,c,d,e,rfl⟩ := list4 ls (by simp only [List.length_cons] at h; omega)
    exact ⟨a,b,c,d,e,rfl⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem shape4 (s : Bool) (xs : List Bool) (h : changes s xs=4) :
    ∃ a b c d e, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++
      List.replicate (c+1) s ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) s := by
  obtain ⟨a, ls, hl, he⟩ := change_shape s xs
  obtain ⟨b,c,d,e,rfl⟩ := list4 ls (hl.trans h)
  exact ⟨a,b,c,d,e,by simpa [render,List.append_assoc] using he⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem shape5 (s : Bool) (xs : List Bool) (h : changes s xs=5) :
    ∃ a b c d e f, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++
      List.replicate (c+1) s ++ List.replicate (d+1) (!s) ++ List.replicate (e+1) s ++
      List.replicate (f+1) (!s) := by
  obtain ⟨a, ls, hl, he⟩ := change_shape s xs
  obtain ⟨b,c,d,e,f,rfl⟩ := list5 ls (hl.trans h)
  exact ⟨a,b,c,d,e,f,by simpa [render,List.append_assoc] using he⟩
end SnakeCross45
end
section
namespace SnakeCross45
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings SnakeTwoCrossings SnakeTwoForest
def RunSide {V : Type} {e : Nat} (p : Fin (e+1) → Bool × V)
    (off len : Nat) (bound : off+len ≤ e) (side : Bool) : Prop :=
  ∀ i : Fin (len+1), (p (atRun off len bound i)).1=side
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem initial_run {V : Type} {e a : Nat} (p : Fin (e+1) → Bool × V)
    (bound : 0+a ≤ e) (R : List Bool)
    (shape : sideSequence p = List.replicate a (p 0).1 ++ R) :
    RunSide p 0 a bound (p 0).1 := by
  intro i
  cases j : i.val with
  | zero =>
    have eq : atRun 0 a bound i = 0 := Fin.ext (by simp [atRun,j])
    rw [eq]
  | succ k =>
    have small : k<a := by have := i.isLt; omega
    apply get_side p _ k (by simp [atRun,j])
    rw [shape, List.getElem?_append_left (by simpa), List.getElem?_replicate, if_pos small]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem later_run {V : Type} {e off len : Nat} (p : Fin (e+1) → Bool × V)
    (bound : off+len ≤ e) (L R : List Bool) (side : Bool)
    (offset : L.length+1=off)
    (shape : sideSequence p = L ++ List.replicate (len+1) side ++ R) :
    RunSide p off len bound side := by
  intro i
  apply get_side p _ (L.length+i.val) (by simp [atRun]; omega)
  rw [shape,List.getElem?_append_left (by simp only [List.length_append,List.length_replicate]; omega),
    List.getElem?_append_right (by omega)]
  rw [show L.length+i.val-L.length=i.val by omega,List.getElem?_replicate,if_pos i.isLt]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem interior_min {e a b c off : Nat} (p : Fin (e+1) → Bool × Word 6)
    (good : Ordered (productAdj (@wordAdj 6)) p) (s : Bool)
    (lb : off+a ≤ e) (mb : off+a+1+b ≤ e) (rb : (off+a+1)+b+1+c ≤ e)
    (l : RunSide p off a lb s) (m : RunSide p (off+a+1) b mb (!s))
    (r : RunSide p ((off+a+1)+b+1) c rb s) :
    2 ≤ b := by
  have rb' : RunSide p ((off+a+1)+b+1) c rb (!(!s)) := by simpa using r
  let i : Fin (a+1) := ⟨a,by omega⟩
  let j : Fin (b+1) := ⟨b,by omega⟩
  have left := (neighbor_runs p good lb mb s l m i 0).mpr ⟨rfl,rfl⟩
  have right := (neighbor_runs p good mb rb (!s) m rb' j 0).mpr ⟨rfl,rfl⟩
  have no := apart_runs p good lb rb (by omega) s l r i 0
  rw [left, ←right] at no
  have h := same_run p good mb (!s) m
  apply Decidable.byContradiction
  intro bad
  have cases : b=0 ∨ b=1 := by omega
  rcases cases with h0 | h1
  · have ij : (0 : Fin (b+1)) = j := Fin.ext (by simp [j,h0])
    exact no.1 (congrArg (fun t => (p (atRun (off+a+1) b mb t)).2) ij)
  · exact no.2 ((h.2 0 j).mpr (.inl (by simp [j,h1])))
end SnakeCross45
end
section
namespace SnakeCross3
open SnakeCut SnakeOneCrossing SnakeCrossingCaps SnakeAllCrossings SnakeTwoCrossings
open SnakeCross45 SnakeTwoForest
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem shape3 (s : Bool) (xs : List Bool) (h : changes s xs=3) :
    ∃ a b c d, xs = List.replicate a s ++ List.replicate (b+1) (!s) ++
      List.replicate (c+1) s ++ List.replicate (d+1) (!s) := by
  obtain ⟨a,ls,len,shape⟩ := change_shape s xs
  have len' : ls.length=3 := len.trans h
  obtain ⟨_,b,c,d,ls'⟩ := list4 (0::ls) (by simp [len'])
  have eq := (List.cons.inj ls').2
  subst ls
  exact ⟨a,b,c,d,by simpa [render,List.append_assoc] using shape⟩
set_option maxHeartbeats 600000000 in
theorem cut_order (axis : Fin 7) (w : Fin 52 → Word 7) (good : Ordered (@wordAdj 7) w) :
    Ordered (productAdj (@wordAdj 6)) (fun i => splitWord (swapWord axis (w i))) := by
  constructor
  · intro i j eq
    apply good.1
    have e := congrArg (@joinWord 6) eq
    simp only [join_split] at e
    simpa only [swapWord_invol] using congrArg (swapWord axis) e
  · intro i j
    exact (arbitrary_cut_adj axis (w i) (w j)).symm.trans (good.2 i j)
end SnakeCross3
end
section
namespace SnakeCross3Completion
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings
  SnakeCrossingCaps SnakeAllCrossings SnakeForestCert
def Shape (axis : Fin 7) (w : Fin 52 → Word 7) (a b c d : Nat) : Prop :=
  let p : Fin 52 → Bool × Word 6 := fun i => splitWord (swapWord axis (w i))
  let s := (p 0).1
  sideSequence p = List.replicate a s ++ List.replicate (b+1) (!s) ++
    List.replicate (c+1) s ++ List.replicate (d+1) (!s)
structure WindowData (p : Fin 52 → Bool × Word 6) (a b c d : Nat) where
  total : a+b+c+d=48
  ha : 0+a≤51
  hb : 0+a+1+b≤51
  hc : 0+a+1+b+1+c≤51
  hd : 0+a+1+b+1+c+1+d≤51
  ra : RunSide p 0 a ha (p 0).1
  rb : RunSide p (0+a+1) b hb (!(p 0).1)
  rc : RunSide p (0+a+1+b+1) c hc (p 0).1
  rd : RunSide p (0+a+1+b+1+c+1) d hd (!(p 0).1)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem windows (p : Fin 52 → Bool × Word 6) (a b c d : Nat)
    (shape : let s := (p 0).1
      sideSequence p = List.replicate a s ++ List.replicate (b+1) (!s) ++
        List.replicate (c+1) s ++ List.replicate (d+1) (!s)) : WindowData p a b c d := by
  let s := (p 0).1
  have shapeLen := congrArg List.length shape
  simp only [sideSequence,List.length_ofFn,List.length_append,List.length_replicate] at shapeLen
  have len : a+b+c+d=48 := by omega
  have ha : 0+a≤51 := by omega
  have hb : 0+a+1+b≤51 := by omega
  have hc : 0+a+1+b+1+c≤51 := by omega
  have hd : 0+a+1+b+1+c+1+d≤51 := by omega
  refine ⟨len,ha,hb,hc,hd,?_,?_,?_,?_⟩
  · exact initial_run p ha (List.replicate (b+1) (!s) ++ List.replicate (c+1) s ++
      List.replicate (d+1) (!s)) (by simpa only [List.append_assoc] using shape)
  · apply later_run p hb (List.replicate a s) (List.replicate (c+1) s ++ List.replicate (d+1) (!s)) (!s)
    · simp
    · simpa only [List.append_assoc] using shape
  · apply later_run p hc (List.replicate a s ++ List.replicate (b+1) (!s)) (List.replicate (d+1) (!s)) s
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc] using shape
  · apply later_run p hd (List.replicate a s ++ List.replicate (b+1) (!s) ++ List.replicate (c+1) s) [] (!s)
    · simp only [List.length_append,List.length_replicate]; omega
    · simpa only [List.append_assoc,List.append_nil] using shape
def SingletonBlocked : Prop :=
  ∀ (p : Fin 52 → Bool × Word 6) (ord : Ordered (productAdj (@wordAdj 6)) p)
    (s : Bool) (k : Nat) (short : k≤22)
    (hb : 0+0+1+k≤51) (hc : 0+0+1+k+1+26≤51)
    (hd : 0+0+1+k+1+26+1+(22-k)≤51),
    RunSide p 0 0 (by decide) s → RunSide p (0+0+1) k hb (!s) →
    RunSide p (0+0+1+k+1) 26 hc s → RunSide p (0+0+1+k+1+26+1) (22-k) hd (!s) → False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem singleton_reverse (blocked : SingletonBlocked)
    (p : Fin 52 → Bool × Word 6) (ord : Ordered (productAdj (@wordAdj 6)) p)
    {a c : Nat} (data : WindowData p a 26 c 0) : False := by
  have total := data.total
  let s := (p 0).1
  let q : Fin 52 → Bool × Word 6 := fun i => p i.rev
  have hb : 0+0+1+c≤51 := by omega
  have hc : 0+0+1+c+1+26≤51 := by omega
  have hd : 0+0+1+c+1+26+1+(22-c)≤51 := by omega
  apply blocked q (reverse_ordered ord) (!s) c (by omega) hb hc hd
  · intro i
    have eq : (atRun 0 0 (by decide : 0+0≤51) i).rev =
        atRun (0+a+1+26+1+c+1) 0 data.hd i.rev := Fin.ext (by simp [atRun]; omega)
    simpa [q,eq] using data.rd i.rev
  · intro i
    have eq : (atRun (0+0+1) c hb i).rev =
        atRun (0+a+1+26+1) c data.hc i.rev := Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa [q,eq,s] using data.rc i.rev
  · intro i
    have eq : (atRun (0+0+1+c+1) 26 hc i).rev =
        atRun (0+a+1) 26 data.hb i.rev := Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa [q,eq] using data.rb i.rev
  · intro i
    let j : Fin (a+1) := ⟨22-c-i.val, by have := i.isLt; omega⟩
    have eq : (atRun (0+0+1+c+1+26+1) (22-c) hd i).rev =
        atRun 0 a data.ha j := Fin.ext (by simp [atRun,Fin.val_rev,j]; omega)
    simpa [q,eq,s] using data.ra j
def LowerTotalBlocked (edges : Nat) : Prop :=
  ∀ (axis : Fin 7) (w : Fin 52 → Word 7), Ordered (@wordAdj 7) w →
    ∀ a b c d, Shape axis w a b c d →
      a+c ≤ edges → b+d ≤ edges → (a+c=edges ∨ b+d=edges) → False
def BalancedBlocked : Prop :=
  ∀ (axis : Fin 7) (w : Fin 52 → Word 7), Ordered (@wordAdj 7) w →
    ∀ a b c d, Shape axis w a b c d →
      (a=13 ∧ c=13) ∨ (b=13 ∧ d=13) → False
def Partition26 : Prop := ∀ a c, a+c=26 → Separate (@wordAdj 6) a c →
  (a=0 ∧ c=26) ∨ (a=13 ∧ c=13) ∨ (a=26 ∧ c=0)
end SnakeCross3Completion
end
section
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings SnakeCrossingCaps
open SnakeCross3Completion
namespace C3Banks
abbrev P := Fin 52 → Bool × Word 6
abbrev Good (p : P) := Ordered (productAdj (@wordAdj 6)) p
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reverse_windows {p : P} {a b c d : Nat} (r : WindowData p a b c d) :
    WindowData (fun i => p i.rev) d c b a := by
  have total := r.total
  have ha : 0+d ≤ 51 := by omega
  have hb : 0+d+1+c ≤ 51 := by omega
  have hc : 0+d+1+c+1+b ≤ 51 := by omega
  have hd : 0+d+1+c+1+b+1+a ≤ 51 := by omega
  have start : (p (0 : Fin 52).rev).1 = !(p 0).1 := by
    have eq : (0 : Fin 52).rev = atRun (0+a+1+b+1+c+1) d r.hd (0 : Fin (d+1)).rev :=
      Fin.ext (by simp [atRun]; omega)
    rw [eq]
    exact r.rd _
  refine ⟨by omega,ha,hb,hc,hd,?_,?_,?_,?_⟩
  · intro i
    have eq : (atRun 0 d ha i).rev = atRun (0+a+1+b+1+c+1) d r.hd i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start] using r.rd i.rev
  · intro i
    have eq : (atRun (0+d+1) c hb i).rev = atRun (0+a+1+b+1) c r.hc i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start,Bool.not_not] using r.rc i.rev
  · intro i
    have eq : (atRun (0+d+1+c+1) b hc i).rev = atRun (0+a+1) b r.hb i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start] using r.rb i.rev
  · intro i
    have eq : (atRun (0+d+1+c+1+b+1) a hd i).rev = atRun 0 a r.ha i.rev :=
      Fin.ext (by simp [atRun,Fin.val_rev]; omega)
    simpa only [eq,start,Bool.not_not] using r.ra i.rev
def Ranked (n short : Nat) : Prop :=
  ∀ {a b c d : Nat} (p : P), Good p → WindowData p a b c d →
    a+c=n → min a c=short → (n=24 → min a c ≤ min b d) → False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower {n : Nat} (hn : n=24 ∨ n=25)
    (all : ∀ i, i ≤ 12 → Ranked n i) : LowerTotalBlocked n := by
  intro axis w good a b c d shape ac bd hit
  let p : P := fun i => splitWord (swapWord axis (w i))
  have g : Good p := SnakeCross3.cut_order axis w good
  have r : WindowData p a b c d := windows p a b c d shape
  have len := r.total
  by_cases dir : a+c=n ∧ (n=24 → min a c ≤ min b d)
  · exact all (min a c) (by omega) p g r dir.1 rfl dir.2
  · exact all (min d b) (by omega) _ (reverse_ordered g) (reverse_windows r)
      (by omega) rfl (by omega)
end C3Banks
namespace SnakeCross3LowerCoverage
def RankedHeavy24Exclusion (short : Nat) : Prop :=
  ∀ {a b c d : Nat} (p : Fin 52 → Bool × Word 6)
    (ordered : Ordered (productAdj (@wordAdj 6)) p) (data : WindowData p a b c d),
    a+c=24 → min a c=short → min a c ≤ min b d → False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower24_of_ranked (bank : ∀ i, i ≤ 12 → RankedHeavy24Exclusion i) :
    LowerTotalBlocked 24 := by
  apply C3Banks.lower (Or.inl rfl)
  intro i hi a b c d p g r e k rank
  exact bank i hi p g r e k (rank rfl)
end SnakeCross3LowerCoverage
namespace C3Banks
def Heavy25Exclusion (i : Nat) : Prop :=
  ∀ {a b c d : Nat} (p : P), Good p → WindowData p a b c d →
    a+c=25 → min a c=i → False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower25_of_ranked (bank : ∀ i, i ≤ 12 → Heavy25Exclusion i) :
    LowerTotalBlocked 25 := by
  apply lower (Or.inr rfl)
  intro i hi a b c d p g r e k _
  exact bank i hi p g r e k
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank5_of_no_pair (no : Separate (@wordAdj 6) 20 5 → False) :
    Heavy25Exclusion 5 := by
  intro a b c d p g r e k
  have pair : Separate (@wordAdj 6) a c :=
    ⟨_,_,same_run p g r.ha _ r.ra, same_run p g r.hc _ r.rc,
      apart_runs p g r.ha r.hc (by omega) _ r.ra r.rc⟩
  have cases : (a=20 ∧ c=5) ∨ (a=5 ∧ c=20) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact no pair
  · exact (SnakeForestCert.separated_symmetric pair).elim no
end C3Banks
end
section
namespace SnakeFixedPort
open SnakeCenterExtend SPP SnakePairSecond SnakePairPrunedFirst
  SnakePairUnfoldedRight SnakePairTail SPL
def reaches (c : Config) (target : Nat) : Nat → Nat → Nat → Bool
  | 0,x,_ => x == target
  | k+1,x,p =>
    if p.testBit target && permit c (k+1) x p then
      (nextRight c x p).any (fun t => reaches c target k t.1 t.2)
    else false
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reaches_sound {x free : Nat} {xs : List Nat} (path : Tail x free xs) :
    reaches cfg (xs.getLastD x) xs.length x free = true := by
  induction path with
  | nil => simp [reaches]
  | @cons x p z l i bound hx step good rest ih =>
    have ok := stays (Tail.cons i bound hx step good rest) good (sel:=0) (used:=0)
    change permit cfg (l.length+1) x p=true at ok
    have hasTarget := (good.2.1 _ (last_mem_head z l)).2
    simp only [List.length_cons,reaches,ok,if_true,List.getLastD_cons,hasTarget,Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨(z,trim x p),?_,ih⟩
    apply List.mem_filterMap.mpr
    refine ⟨i,List.mem_range.mpr bound,?_⟩
    simp [step.symm,trim,(good.2.1 z (by simp)).2]
def portReject (len mask x y : Nat) : Bool :=
  !reaches l6 y len x ((l6.all ^^^ mask) ||| oneBit y)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem port_exclusion {len mask x y : Nat} {xs : List Nat}
    (fixed : portReject len mask x y=true) (size : xs.length=len) (last : xs.getLastD x=y)
    (hx : x<64) (route : InducedSuffix x xs) (nd : xs.Nodup)
    (fit : ∀ v ∈ xs, v<64 ∧ (((cfg.all ^^^ mask) ||| oneBit y).testBit v=true)) : False := by
  have tr := suffix_has_trace hx route nd fit
  have yes := reaches_sound tr
  rw [last,size] at yes
  change reaches (configure 6) y len x (((configure 6).all ^^^ mask) ||| oneBit y) = true at yes
  rw [configure6_exact] at yes
  unfold portReject at fixed
  rw [yes] at fixed
  cases fixed
end SnakeFixedPort
end
section
namespace SnakeFixedPortFast
open SnakeInteriorFast SFS SnakePairParity SPP SnakePairSecond
  SnakePairUnfoldedRight SnakePairTail SPL SnakePairPrunedFirst
def guard (c : Config) (target r x p : Nat) : Bool :=
  p.testBit target && parityBudget c x p r &&
    (if r % 4 = 0 then enoughFast c r (oneBit x ||| p) else true)
def reaches (c : Config) (target : Nat) : Nat → Nat → Nat → Bool
  | 0,x,_ => x == target
  | k+1,x,p =>
    if guard c target (k+1) x p then
      (nextRight c x p).any (fun t => reaches c target k t.1 t.2)
    else false
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem reaches_sound {x free : Nat} {xs : List Nat} (path : Tail x free xs)
    (ind : InducedSuffix x xs) (nd : (x::xs).Nodup) :
    reaches cfg (xs.getLastD x) xs.length x free = true := by
  induction path with
  | nil => simp [reaches]
  | @cons x p z l i bound hx step good rest ih =>
    have ok := budget_sound x p (z::l) good.1 good.2.1 good.2.2
    have hasTarget := (good.2.1 _ (SnakeCenterExtend.last_mem_head z l)).2
    let o : OtherPath (z::l).length := ⟨x,z::l,rfl,ind,nd⟩
    have fit : Fits o (oneBit x ||| p) := by
      intro v hv
      change v ∈ x::z::l at hv
      rcases List.mem_cons.mp hv with e | h
      · subst v
        exact ⟨hx,by simp [Nat.testBit_or,oneBitTest]⟩
      · obtain ⟨hv,hb⟩ := good.2.1 v h
        exact ⟨hv,by simp [Nat.testBit_or,hb]⟩
    have interior := enoughFast_sound o fit
    change parityBudget cfg x p (l.length+1)=true at ok
    have gd : guard cfg (l.getLastD z) (l.length+1) x p = true := by
      simp only [guard,hasTarget,ok,Bool.and_self,Bool.true_and]
      split
      · exact interior
      · rfl
    simp only [List.length_cons,reaches,List.getLastD_cons,gd,if_true]
    apply List.any_eq_true.mpr
    refine ⟨(z,trim x p),?_,ih ind.2.2 (List.nodup_cons.mp nd).2⟩
    apply List.mem_filterMap.mpr
    exact ⟨i,List.mem_range.mpr bound,by simp [step.symm,trim,(good.2.1 z (by simp)).2]⟩
def portReject (len mask x y : Nat) : Bool :=
  !reaches l6 y len x ((l6.all ^^^ mask) ||| oneBit y)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem port_exclusion {len mask x y : Nat} {xs : List Nat}
    (fixed : portReject len mask x y=true) (size : xs.length=len) (last : xs.getLastD x=y)
    (hx : x<64) (route : InducedSuffix x xs) (nd : (x::xs).Nodup)
    (fit : ∀ v ∈ xs, v<64 ∧ (((cfg.all ^^^ mask) ||| oneBit y).testBit v=true)) : False := by
  have tr := suffix_has_trace hx route (List.nodup_cons.mp nd).2 fit
  have yes := reaches_sound tr route nd
  rw [last,size] at yes
  change reaches (configure 6) y len x (((configure 6).all ^^^ mask) ||| oneBit y) = true at yes
  rw [configure6_exact] at yes
  unfold portReject at fixed
  rw [yes] at fixed
  cases fixed
end SnakeFixedPortFast
end
section
namespace SnakeCross3Ports
open SFS SFE SPP SnakePairParity
  SnakePairSecond SnakePairTail SnakePairPrunedFirst SPL SnakePairUnfoldedRight
  SnakeInteriorFast SnakePairFastSecond LeftToSolvePilot
def unroot (c : Config) (a x : Nat) := a &&& (c.all ^^^ oneBit x)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem unroot_fit {r a : Nat} (o : OtherPath r) (h : Fits o a) :
    ∀ v ∈ o.suffix, v < 64 ∧ (unroot cfg a o.root).testBit v = true := by
  intro v hv
  obtain ⟨bd,hit⟩ := h v (by simp [hv])
  have miss : (oneBit o.root).testBit v = false := by
    rw [oneBitTest]
    exact decide_eq_false (fun eq => (List.nodup_cons.mp o.nodup).1 (eq ▸ hv))
  have inside : cfg.all.testBit v = true := by
    change (2^64-1).testBit v=true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bd
  exact ⟨bd,by simp [unroot,Nat.testBit_and,Nat.testBit_xor,hit,inside,miss]⟩
def paired (c : Config) (target root r : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,x,_,av =>
    x == target && av.testBit root && enoughFast c r av && safeSecondOn c r root (unroot c av root)
  | k+1,x,p,av =>
    if SnakeFixedPortFast.guard c target (k+1) x p then
      (nextRight c x p).any (fun t => paired c target root r k t.1 t.2 (xS c t.1 av))
    else false
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem paired_sound {r x p av : Nat} {xs : List Nat} (path : Tail x p xs)
    (ind : InducedSuffix x xs) (nd : (x::xs).Nodup) (o : OtherPath r)
    (fit : Fits o av)
    (apart : ∀ u ∈ xs, ∀ v ∈ o.root::o.suffix, v ≠ u ∧ singleFlip 6 u v = false) :
    paired cfg (xs.getLastD x) o.root r xs.length x p av = true := by
  induction path generalizing av with
  | nil =>
    have hr := fit o.root (by simp)
    have dest := enoughFast_sound o fit
    have yes := safeSecond_accepts_induced hr.1 o.induced (List.nodup_cons.mp o.nodup).2 (unroot_fit o fit)
    simp only [List.getLastD_nil,List.length_nil,paired,BEq.rfl,hr.2,dest,Bool.and_self,Bool.true_and]
    rw [SnakePairFastSecond.on_cfg]
    rw [o.length] at yes
    exact yes
  | @cons x p z l i bound hx step good rest ih =>
    have ok := budget_sound x p (z::l) good.1 good.2.1 good.2.2
    have hasTarget := (good.2.1 _ (SnakeCenterExtend.last_mem_head z l)).2
    let k : OtherPath (z::l).length := ⟨x,z::l,rfl,ind,nd⟩
    have ff : Fits k (oneBit x ||| p) := by
      intro v hv
      change v ∈ x::z::l at hv
      rcases List.mem_cons.mp hv with e | h
      · subst v
        exact ⟨hx,by simp [Nat.testBit_or,oneBitTest]⟩
      · obtain ⟨hv,hb⟩ := good.2.1 v h
        exact ⟨hv,by simp [Nat.testBit_or,hb]⟩
    have interior := enoughFast_sound k ff
    change parityBudget cfg x p (l.length+1)=true at ok
    have gd : SnakeFixedPortFast.guard cfg (l.getLastD z) (l.length+1) x p = true := by
      simp only [SnakeFixedPortFast.guard,hasTarget,ok,Bool.and_self,Bool.true_and]
      split
      · exact interior
      · rfl
    have newFit : Fits o (xS cfg z av) := by
      intro v hv
      obtain ⟨bd,bit⟩ := fit v hv
      obtain ⟨ne,noadj⟩ := apart z (by simp) v hv
      exact ⟨bd,excludeSite_preserves (good.2.1 z (by simp)).1 bd bit ne noadj⟩
    simp only [List.length_cons,paired,List.getLastD_cons,gd,if_true]
    apply List.any_eq_true.mpr
    refine ⟨(z,trim x p),?_,ih ind.2.2 (List.nodup_cons.mp nd).2 newFit
      (fun u hu => apart u (by simp [hu]))⟩
    apply List.mem_filterMap.mpr
    exact ⟨i,List.mem_range.mpr bound,by simp [step.symm,trim,(good.2.1 z (by simp)).2]⟩
def unblocked (c : Config) (occupied ports : Nat) := (c.all ^^^ occupied) ||| ports
def passes (m x y z k : Nat) : Bool :=
  paired l6 y z (22-k) k x
    (unroot l6 (unblocked l6 m (oneBit y)) x)
    (xS l6 x (unblocked l6 m (oneBit z)))
def excludes (m x y z : Nat) : Bool :=
  (List.range 23).all (fun k => !passes m x y z k)
end SnakeCross3Ports
end
section
namespace SnakeCross3Ports
open SFS SPP SnakePairParity SnakePairSecond SnakePairTail
  SPL LeftToSolvePilot
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem allowed {m port v : Nat} (bound : v < 64)
    (h : m.testBit v = false ∨ v = port) :
    (unblocked cfg m (oneBit port)).testBit v = true := by
  have pos : cfg.all.testBit v = true := by
    change (2^64-1).testBit v = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true bound
  simp only [unblocked,Nat.testBit_or,Nat.testBit_xor,pos,oneBitTest]
  rcases h with h | rfl <;> simp [*]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem passes_sound {m k : Nat} (a : OtherPath k) (b : OtherPath (22-k))
    (allowedA : ∀ v ∈ a.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = a.suffix.getLastD a.root))
    (allowedB : ∀ v ∈ b.root::b.suffix, v < 64 ∧
      (m.testBit v = false ∨ v = b.root))
    (rootBound : a.root < 64)
    (apart : ∀ u ∈ a.root::a.suffix, ∀ v ∈ b.root::b.suffix,
      v ≠ u ∧ singleFlip 6 u v = false) :
    passes m a.root (a.suffix.getLastD a.root) b.root k = true := by
  let av := unblocked cfg m (oneBit (a.suffix.getLastD a.root))
  have fit : ∀ v ∈ a.suffix, v < 64 ∧ (unroot cfg av a.root).testBit v = true := by
    intro v hv
    obtain ⟨bd,good⟩ := allowedA v hv
    have hit := allowed bd good
    have miss : (oneBit a.root).testBit v = false := by
      rw [oneBitTest]
      exact decide_eq_false (fun eq => (List.nodup_cons.mp a.nodup).1 (eq ▸ hv))
    have pos : cfg.all.testBit v = true := by
      change (2^64-1).testBit v = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true bd
    have hit' : av.testBit v = true := hit
    exact ⟨bd,by simp only [unroot,Nat.testBit_and,Nat.testBit_xor,hit',pos,miss]; decide⟩
  have path := suffix_has_trace rootBound a.induced (List.nodup_cons.mp a.nodup).2 fit
  have host : Fits b (xS cfg a.root (unblocked cfg m (oneBit b.root))) := by
    intro v hv
    obtain ⟨bd,good⟩ := allowedB v hv
    obtain ⟨neq,noadj⟩ := apart a.root (by simp) v hv
    exact ⟨bd,excludeSite_preserves rootBound bd (allowed bd good) neq noadj⟩
  have val := paired_sound path a.induced a.nodup b host (fun u hu => apart u (by simp [hu]))
  rw [a.length] at val
  simp only [av] at val
  rw [show cfg = l6 from configure6_exact] at val
  simpa only [passes] using val
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem portColor {x : Nat} {xs : List Nat} (route : InducedSuffix x xs)
    (boundX : x < 64) (boundY : ∀ y ∈ xs, y < 64) :
    color (xs.getLastD x) = if xs.length % 2 = 0 then color x else !(color x) := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have byy := boundY y (by simp)
    have f : color y = !(color x) := (induced_alternates route boundX boundY).1
    have tail := ih route.2.2 byy (fun v hv => boundY v (by simp [hv]))
    rw [List.getLastD_cons,tail]
    by_cases even : ys.length % 2 = 0
    · have odd : (y::ys).length % 2 ≠ 0 := by simp only [List.length_cons]; omega
      simp [even,f] <;> omega
    · have even' : (y::ys).length % 2 = 0 := by simp only [List.length_cons]; omega
      simp [even,f] <;> omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem actualPortOdd {k : Nat} (a : OtherPath k) (start : a.root=25)
    (finish : a.suffix.getLastD a.root=0 ∨ a.suffix.getLastD a.root=10)
    (bound : ∀ v ∈ a.suffix, v<64) : k % 2 = 1 := by
  have p := portColor a.induced (by simp [start]) bound
  rw [a.length] at p
  have root : color a.root = true := start ▸ (by decide +kernel : color 25 = true)
  have last : color (a.suffix.getLastD a.root) = false := by
    rcases finish with h | h
    · rw [h]
      decide +kernel
    · rw [h]
      decide +kernel
  simp only [root,last,Bool.not_true] at p
  by_cases even : k%2=0
  · simp [even] at p
  · omega
end SnakeCross3Ports
end
section
namespace SnakeCross3PortColor
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairRoute SnakePairTail
  SnakePairParity SnakeForestJointBudget LeftToSolvePilot
def farSites (mask x y z : Nat) (wanted : Bool) : List Nat :=
  (List.range 64).filter fun v =>
    !mask.testBit v && !singleFlip 6 x v && !singleFlip 6 y v && !singleFlip 6 z v &&
      (color v == wanted)
def colorNeed (start edges : Nat) (wanted : Bool) : Nat :=
  if color start = wanted then edges/2+1 else (edges+1)/2
def colorCapacity (mask x y z remainingTail : Nat) (wanted : Bool) : Nat :=
  (farSites mask x y z wanted).length + 2 +
    (if remainingTail > 0 then 1 else (color z == wanted).toNat)
def splitFits (mask x y z interior tail : Nat) : Bool :=
  [false,true].all fun c => decide (colorNeed x interior c + colorNeed z tail c ≤
    colorCapacity mask x y z tail c)
def occupied {k : Nat} (w : Fin (k+1) → Word 6) := pack (w 0) :: (q7Segment w 0 k).map pack
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem occ_mem {k : Nat} (w : Fin (k+1) → Word 6) {v : Nat}
    (h : v ∈ occupied w) : ∃ i, v = pack (w i) := by
  rcases List.mem_cons.mp h with e | t
  · exact ⟨0,e⟩
  · obtain ⟨i,_,e⟩ := numeric_member w t
    exact ⟨i,e⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem occupied_nodup {k : Nat} (w : Fin (k+1) → Word 6)
    (ord : Ordered (@wordAdj 6) w) : (occupied w).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,numeric_segment_nodup ord k 0 (by omega)⟩
  intro repeat'
  obtain ⟨i,positive,eq⟩ := numeric_member w repeat'
  have equal := congrArg Fin.val (ord.1 (pack_injective eq))
  change 0=i.val at equal
  omega
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem occupied_color {k : Nat} (w : Fin (k+1) → Word 6)
    (ord : Ordered (@wordAdj 6) w) (wanted : Bool) :
    countColor wanted ((occupied w).map color) = colorNeed (pack (w 0)) k wanted := by
  have tail : InducedSuffix (pack (w 0)) ((q7Segment w 0 k).map pack) := by
    apply packed_suffix
    simpa [getW] using ordered_segment ord k 0 (by omega)
  have alt := induced_alternates tail (pack_lt _) (fun v mem => by
    obtain ⟨i,_,rfl⟩ := numeric_member w mem
    exact pack_lt (w i))
  obtain ⟨other,own⟩ := colorBudget _ _ alt
  have size : (((q7Segment w 0 k).map pack).map color).length = k := by simp [q7Segment]
  rw [size] at other own
  change (if color (pack (w 0)) = wanted then 1 else 0) +
    countColor wanted (((q7Segment w 0 k).map pack).map color) = _
  by_cases same : color (pack (w 0)) = wanted
  · rw [←same,own]
    simp [colorNeed,Nat.add_comm]
  · have away : wanted = !color (pack (w 0)) := by
      revert same
      cases wanted <;> cases color (pack (w 0)) <;> simp
    rw [away,other]
    simp [colorNeed]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem adjacent_color {u v : Word 6} (edge : wordAdj u v) :
    color (pack v) = !color (pack u) := by
  rw [color_lookup ⟨pack v, pack_lt v⟩, color_lookup ⟨pack u, pack_lt u⟩]
  exact singleFlip_changesParity ((packAdj u v).mpr edge)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem pair_count {u v : Word 6} (edge : wordAdj u v) (wanted : Bool) :
    (([pack u,pack v]).filter (fun s => color s == wanted)).length = 1 := by
  rw [←count_filtered]
  simp only [List.map_cons,List.map_nil]
  rw [adjacent_color edge]
  cases color (pack u) <;> cases wanted <;> decide
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem far_mem {mask x y z v : Nat} {wanted : Bool}
    (bound : v<64) (free : mask.testBit v=false)
    (xAway : singleFlip 6 x v=false) (yAway : singleFlip 6 y v=false)
    (zAway : singleFlip 6 z v=false) (colored : color v == wanted) :
    v ∈ farSites mask x y z wanted := by
  simp [farSites,bound,free,xAway,yAway,zAway,colored]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem packed_not_adj {u v : Word 6} (separate : ¬ wordAdj u v) :
    singleFlip 6 (pack u) (pack v) = false :=
  Bool.eq_false_iff.mpr (fun h => separate ((packAdj u v).mp h))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_fits_of_words {m k r : Nat} (mk : 2 ≤ k)
    (a : Fin (k+1) → Word 6) (b : Fin (r+1) → Word 6)
    (oa : Ordered (@wordAdj 6) a) (ob : Ordered (@wordAdj 6) b)
    (avoidA : ∀ i, i.val ≠ 0 → i.val ≠ k → m.testBit (pack (a i)) = false)
    (avoidB : ∀ i, i.val ≠ 0 → m.testBit (pack (b i)) = false)
    (apart : ∀ i j, a i ≠ b j ∧ ¬ wordAdj (a i) (b j)) :
    splitFits m (pack (a 0)) (pack (a (Fin.last k))) (pack (b 0)) k r = true := by
  apply List.all_eq_true.mpr
  intro wanted _
  rw [decide_eq_true_eq]
  let x := pack (a 0)
  let y := pack (a (Fin.last k))
  let z := pack (b 0)
  let first : Fin (k+1) := ⟨1,by omega⟩
  let prior : Fin (k+1) := ⟨k-1,by omega⟩
  let leftPorts := [x,pack (a first)]
  let rightPorts := [y,pack (a prior)]
  let tailPort := if hr : 0<r then [z,pack (b ⟨1,by omega⟩)] else [z]
  let slots := farSites m x y z wanted ++
    ((leftPorts ++ rightPorts ++ tailPort).filter fun v => color v == wanted)
  have lu := pair_count ((oa.2 0 first).mpr (Or.inl rfl)) wanted
  have ru := pair_count ((oa.2 (Fin.last k) prior).mpr (Or.inr (by
    change k-1+1=k
    omega))) wanted
  change (leftPorts.filter (fun v => color v == wanted)).length = 1 at lu
  change (rightPorts.filter (fun v => color v == wanted)).length = 1 at ru
  have tu : (tailPort.filter (fun v => color v == wanted)).length =
      if r>0 then 1 else (color z == wanted).toNat := by
    by_cases h : r>0
    · have p := pair_count ((ob.2 0 ⟨1,by omega⟩).mpr (Or.inl rfl)) wanted
      simpa only [tailPort,dif_pos h,if_pos h,z] using p
    · simp only [tailPort,dif_neg h,if_neg h,List.filter_cons,List.filter_nil]; cases e : (color z == wanted) <;> simp
  have nd : (occupied a ++ occupied b).Nodup := by
    refine List.nodup_append.mpr ⟨occupied_nodup a oa, occupied_nodup b ob, ?_⟩
    intro u hu v hv eq
    obtain ⟨i,rfl⟩ := occ_mem a hu
    obtain ⟨j,rfl⟩ := occ_mem b hv
    exact (apart i j).1 (pack_injective eq)
  have bound : ((occupied a ++ occupied b).filter (fun v => color v == wanted)).length ≤ slots.length := by
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro v hv
    obtain ⟨mem,col⟩ := List.mem_filter.mp hv
    apply List.mem_append.mpr
    by_cases near : v ∈ leftPorts ++ rightPorts ++ tailPort
    · exact .inr (List.mem_filter.mpr ⟨near,col⟩)
    left
    rcases List.mem_append.mp mem with ma|mb
    · obtain ⟨i,rfl⟩ := occ_mem a ma
      have not0 : i.val ≠ 0 := fun h => near (by rw [show i=0 from Fin.ext h]; simp [leftPorts,x])
      have not1 : i.val ≠ 1 := fun h => near (by rw [show i=first from Fin.ext h]; simp [leftPorts])
      have notk : i.val ≠ k := fun h => near (by rw [show i=Fin.last k from Fin.ext h]; simp [rightPorts,y])
      have notp : i.val ≠ k-1 := fun h => near (by rw [show i=prior from Fin.ext h]; simp [rightPorts])
      exact far_mem (pack_lt _) (avoidA i not0 notk)
        (packed_not_adj (fun h => by have := (oa.2 0 i).mp h; simp at this; omega))
        (packed_not_adj (fun h => by have := (oa.2 (Fin.last k) i).mp h; simp at this; omega))
        (packed_not_adj (fun h => (apart i 0).2 (wordAdj_sym 6 h))) col
    · obtain ⟨j,rfl⟩ := occ_mem b mb
      have not0 : j.val ≠ 0 := by
        intro h
        apply near
        rw [show j=0 from Fin.ext h]
        simp [tailPort,z]; split <;> simp
      have not1 : j.val ≠ 1 := by
        intro h
        have hr : r>0 := by omega
        apply near
        rw [show j=⟨1,by omega⟩ from Fin.ext h]
        simp [tailPort,hr]
      exact far_mem (pack_lt _) (avoidB j not0)
        (packed_not_adj (apart 0 j).2) (packed_not_adj (apart (Fin.last k) j).2)
        (packed_not_adj (fun h => by have := (ob.2 0 j).mp h; simp at this; omega)) col
  rw [← count_filtered,count_append_color,occupied_color a oa,occupied_color b ob] at bound
  simp only [slots,List.filter_append,List.length_append,lu,ru,tu] at bound
  simpa [colorCapacity,x,y,z,Nat.add_assoc] using bound
end SnakeCross3PortColor
namespace SnakeCross3PortColor
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairRoute SnakePairTail SnakePairParity
  LeftToSolvePilot
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem endParity {k : Nat} (hk : 0<k) (a : Fin (k+1) → Word 6)
    (oa : Ordered (@wordAdj 6) a) :
    color (pack (a (Fin.last k))) = if k%2=0 then color (pack (a 0)) else !color (pack (a 0)) := by
  have tail : InducedSuffix (pack (a 0)) ((q7Segment a 0 k).map pack) := by
    apply packed_suffix
    simpa [getW] using ordered_segment oa k 0 (by omega)
  have h := SnakeCross3Ports.portColor tail (pack_lt _) (fun v mem => by
    obtain ⟨i,_,rfl⟩ := numeric_member a mem
    exact pack_lt (a i))
  have length : (q7Segment a 0 k).length = k := by simp [q7Segment]
  have last : (q7Segment a 0 k).getLastD (a 0) = a (Fin.last k) := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some,q7Segment,List.getElem_ofFn,getW]
    rw [dif_pos (by simp; omega)]
    congr 1
    apply Fin.ext
    simp; omega
  rw [List.getLastD_map,last,List.length_map,length] at h
  exact h
def LightExcluded (short total m x y z : Nat) : Prop :=
  ∀ k, k ≤ total → 2 ≤ k → short ≤ min k (total-k) →
  ∀ (a : Fin (k+1) → Word 6) (b : Fin (total-k+1) → Word 6),
    Ordered (@wordAdj 6) a → Ordered (@wordAdj 6) b →
    pack (a 0)=x → pack (a (Fin.last k))=y → pack (b 0)=z →
    (∀ i, i.val ≠ 0 → i.val ≠ k → m.testBit (pack (a i)) = false) →
    (∀ i, i.val ≠ 0 → m.testBit (pack (b i)) = false) →
    (∀ i j, a i ≠ b j ∧ ¬ wordAdj (a i) (b j)) → False
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem row168 : LightExcluded 5 24 9683467679614196289 0 44 54 := by
  intro k hk mk rank a b oa ob hx hy hz ha hb apart
  have parity := endParity (by omega : 0 < k) a oa
  have bound := List.all_eq_true.mp (split_fits_of_words mk a b oa ob ha hb apart) true (by simp)
  rw [hx,hy] at parity
  rw [hx,hy,hz] at bound
  have odd : k%2 ≠ 0 := by
    intro e
    rw [if_pos e] at parity
    exact (by decide : color 44 ≠ color 0) parity
  have hr : 24-k>0 := by omega
  have sites : (farSites 9683467679614196289 0 44 54 true).length = 9 := by decide +kernel
  simp only [decide_eq_true_eq,colorCapacity,if_pos hr,sites,colorNeed,if_neg (by decide : color 0 ≠ true),
    if_neg (by decide : color 54 ≠ true)] at bound
  omega
end SnakeCross3PortColor
end
section
namespace C3Rows
open SnakeCut SnakeOneCrossing SnakeTwoForest SnakeCross45 SnakeTwoCrossings
  SnakeCrossingCaps SnakeCross3Completion SnakeCross3PortColor SnakePairPacking
  SnakeJointNormal SnakePairFirst SnakePairLink SnakePairRoute SnakeForestCert
  SFE SPL SPP C3Banks
def masks (n s : Nat) : List Nat :=
  eM l6 s n (n-s) (starting l6) (startAvailable l6)
def Support {a c : Nat} (H : Separate (@wordAdj 6) a c) (f : Word 6 → Word 6) (m : Nat) :=
  ∀ v, m.testBit (pack v) = true ↔
    (∃ i, v = f (H.left i)) ∨ (∃ j, v = f (H.right j))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem occurs {k : Nat} (p : Fin (k+1) → Word 6) (v : Word 6) :
    pack v ∈ occupied p ↔ ∃ i, v = p i := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := occ_mem p h
    exact ⟨i,pack_injective e⟩
  · rintro ⟨i,rfl⟩
    by_cases h : i.val=0
    · rw [show i=0 from Fin.ext h]; exact List.mem_cons_self
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨p i, List.mem_ofFn.mpr ⟨⟨i.val-1,by omega⟩,?_⟩,rfl⟩
    simp only [getW]
    rw [dif_pos (by omega)]
    congr 1
    exact Fin.ext (by simp; omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem normalized {a c n : Nat} (H : Separate (@wordAdj 6) a c) (sum : a+c=n) :
    ∃ f m, Isometry f ∧ Support H f m ∧ m ∈ masks n (min a c) := by
  rcases Nat.le_total c a with h|h
  · obtain ⟨f,ad,inj,mem⟩ := C3Geometry.cover_separate H sum
    refine ⟨f,drawn (occupied (f ∘ H.left) ++ occupied (f ∘ H.right)),⟨inj,ad⟩,?_,?_⟩
    · intro v; rw [drawn_spec,List.mem_append,occurs,occurs]; rfl
    · unfold masks; rw [Nat.min_eq_right h,show n-c=a by omega]; exact mem
  · let R : Separate (@wordAdj 6) c a :=
      ⟨H.right,H.left,H.rightOrdered,H.leftOrdered,fun i j =>
        ⟨(H.apart j i).1.symm,fun e => (H.apart j i).2 (wordAdj_sym 6 e)⟩⟩
    obtain ⟨f,ad,inj,mem⟩ := C3Geometry.cover_separate R (by omega : c+a=n)
    refine ⟨f,drawn (occupied (f ∘ H.right) ++ occupied (f ∘ H.left)),⟨inj,ad⟩,?_,?_⟩
    · intro v; rw [drawn_spec,List.mem_append,occurs,occurs,or_comm]; rfl
    · unfold masks; rw [Nat.min_eq_left h,show n-a=c by omega]; exact mem
def Marked (n s m x y z : Nat) : Prop :=
  ∃ (a c : Nat) (H : Separate (@wordAdj 6) a c) (f : Word 6 → Word 6),
    a+c=n ∧ min a c=s ∧ 2 ≤ c ∧ Isometry f ∧ Support H f m ∧
    pack (f (H.left (Fin.last a)))=x ∧ pack (f (H.right 0))=y ∧
    pack (f (H.right (Fin.last c)))=z
def Rows (n s : Nat) : Prop :=
  ∀ m ∈ masks n s, ∀ x y z, Marked n s m x y z →
    LightExcluded (if n=24 then s else 0) (48-n) m x y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem moved {k : Nat} {p : Fin (k+1) → Word 6} {f : Word 6 → Word 6}
    (iso : Isometry f) (h : Ordered (@wordAdj 6) p) : Ordered (@wordAdj 6) (f ∘ p) :=
  ⟨fun _ _ e => h.1 (iso.1 e),fun i j => (iso.2 _ _).trans (h.2 i j)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem useLight {s t m x y z k r : Nat} (cut : LightExcluded s t m x y z)
    (sum : k+r=t) (mk : 2 ≤ k) (rank : s ≤ min k r)
    (a : Fin (k+1) → Word 6) (b : Fin (r+1) → Word 6)
    (oa : Ordered (@wordAdj 6) a) (ob : Ordered (@wordAdj 6) b)
    (hx : pack (a 0)=x) (hy : pack (a (Fin.last k))=y) (hz : pack (b 0)=z)
    (ha : ∀ i, i.val ≠ 0 → i.val ≠ k → m.testBit (pack (a i)) = false)
    (hb : ∀ i, i.val ≠ 0 → m.testBit (pack (b i)) = false)
    (apart : ∀ i j, a i ≠ b j ∧ ¬ wordAdj (a i) (b j)) : False := by
  have e : r=t-k := by omega
  subst r
  exact cut k (by omega) mk rank a b oa ob hx hy hz ha hb apart
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem ranked_of_rows {n s : Nat} (rows : Rows n s) : Ranked n s := by
  intro a b c d p g r budget rank tie
  have total := r.total
  have mb := interior_min p g (p 0).1 r.ha r.hb r.hc r.ra r.rb r.rc
  have mc := interior_min p g (!(p 0).1) r.hb r.hc r.hd r.rb (by simpa using r.rc) r.rd
  let H : Separate (@wordAdj 6) a c :=
    ⟨_,_,same_run p g r.ha _ r.ra,same_run p g r.hc _ r.rc,
     apart_runs p g r.ha r.hc (by omega) _ r.ra r.rc⟩
  obtain ⟨f,m,iso,supp,mem⟩ := normalized H budget
  rw [rank] at mem
  let B := fun i : Fin (b+1) => (p (atRun (0+a+1) b r.hb i)).2
  let D := fun i : Fin (d+1) => (p (atRun (0+a+1+b+1+c+1) d r.hd i)).2
  have ab := neighbor_runs p g r.ha r.hb _ r.ra r.rb
  have bc := neighbor_runs p g r.hb r.hc _ r.rb (by intro j; simpa using r.rc j)
  have cd' := neighbor_runs p g r.hc r.hd _ r.rc r.rd
  have ad : ∀ i j, H.left i ≠ D j := by
    intro i j eq
    have step := (g.2 (atRun 0 a r.ha i) (atRun (0+a+1+b+1+c+1) d r.hd j)).mp
      (Or.inr ⟨by rw [r.ra i,r.rd j]; simp, eq⟩)
    simp only [atRun] at step
    omega
  have mark : Marked n s m (pack (f (B 0))) (pack (f (B (Fin.last b)))) (pack (f (D 0))) := by
    refine ⟨a,c,H,f,budget,rank,mc,iso,supp,?_,?_,?_⟩
    · exact congrArg (fun v => pack (f v)) ((ab (Fin.last a) 0).mpr ⟨rfl,rfl⟩)
    · exact congrArg (fun v => pack (f v)) ((bc (Fin.last b) 0).mpr ⟨rfl,rfl⟩).symm
    · exact congrArg (fun v => pack (f v)) ((cd' (Fin.last c) 0).mpr ⟨rfl,rfl⟩)
  refine useLight (rows m mem _ _ _ mark) (by omega : b+d=48-n) mb (by split <;> omega)
    (f ∘ B) (f ∘ D) (moved iso (same_run p g r.hb _ r.rb))
    (moved iso (same_run p g r.hd _ r.rd)) rfl rfl rfl ?_ ?_ ?_
  · intro i hi hj
    apply Bool.eq_false_iff.mpr
    intro bad
    rcases (supp (f (B i))).mp bad with ⟨j,h⟩|⟨j,h⟩
    · exact hi (((ab j i).mp (iso.1 h).symm).2)
    · exact hj (((bc i j).mp (iso.1 h)).1)
  · intro i hi
    apply Bool.eq_false_iff.mpr
    intro bad
    rcases (supp (f (D i))).mp bad with ⟨j,h⟩|⟨j,h⟩
    · exact ad j i (iso.1 h).symm
    · exact hi (((cd' j i).mp (iso.1 h).symm).2)
  · intro i j
    have ap := apart_runs p g r.hb r.hd (by omega) _ r.rb r.rd i j
    exact ⟨fun eq => ap.1 (iso.1 eq),fun edge => ap.2 ((iso.2 _ _).mp edge)⟩
open SnakePairParity LeftToSolvePilot
def FitsRoot (s t m x y z : Nat) : Prop :=
  ∃ k, k ≤ t ∧ 2 ≤ k ∧ s ≤ min k (t-k) ∧
    (color y = if k%2=0 then color x else !color x) ∧ splitFits m x y z k (t-k) = true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem light_of_impossible {s t m x y z : Nat} (h : ¬ FitsRoot s t m x y z) :
    LightExcluded s t m x y z := by
  intro k hk mk rank a b oa ob hx hy hz ha hb apart
  have parity := endParity (by omega : 0 < k) a oa
  have fit := split_fits_of_words mk a b oa ob ha hb apart
  rw [hx,hy] at parity
  rw [hx,hy,hz] at fit
  exact h ⟨k,hk,mk,rank,parity,fit⟩
def Remaining (n s : Nat) : Prop :=
  ∀ m ∈ masks n s, ∀ x y z, Marked n s m x y z →
    ¬ (n=24 ∧ s=5 ∧ m=9683467679614196289 ∧ x=0 ∧ y=44 ∧ z=54) →
    FitsRoot (if n=24 then s else 0) (48-n) m x y z →
    LightExcluded (if n=24 then s else 0) (48-n) m x y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rows_of_remaining {n s : Nat} (rest : Remaining n s) : Rows n s := by
  intro m mem x y z marked
  by_cases known : n=24 ∧ s=5 ∧ m=9683467679614196289 ∧ x=0 ∧ y=44 ∧ z=54
  · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := known
    exact row168
  by_cases fit : FitsRoot (if n=24 then s else 0) (48-n) m x y z
  · exact rest m mem x y z marked known fit
  exact light_of_impossible fit
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower_of_remaining {n : Nat} (h : n=24 ∨ n=25)
    (all : ∀ s, s≤12 → Remaining n s) : LowerTotalBlocked n :=
  C3Banks.lower h (fun s b => ranked_of_rows (rows_of_remaining (all s b)))
end C3Rows
end
section
namespace C3Sat
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairParity SnakePairLink
  SnakePairFirst SnakeCross3PortColor LeftToSolvePilot
def InRun {k : Nat} (a : Fin (k+1) → Word 6) (u : Nat) := ∃ i, pack (a i) = u
def claw (u v w t : Nat) : Bool :=
  v != w && w != t && v != t && singleFlip 6 u v && singleFlip 6 u w && singleFlip 6 u t
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem noClaw {k r u v w t : Nat}
    {a : Fin (k+1) → Word 6} {b : Fin (r+1) → Word 6}
    (oa : Ordered (@wordAdj 6) a) (sep : ∀ i j, ¬wordAdj (a i) (b j))
    (hu : InRun a u) (hv : InRun a v ∨ InRun b v) (hw : InRun a w ∨ InRun b w)
    (ht : InRun a t ∨ InRun b t) (h : claw u v w t = true) : False := by
  obtain ⟨i,rfl⟩ := hu
  simp only [claw,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨ne1,ne2⟩,ne3⟩,ev⟩,ew⟩,et⟩ := h
  have near : ∀ p, InRun a p ∨ InRun b p → singleFlip 6 (pack (a i)) p = true →
      ∃ j, pack (a j) = p ∧ (i.val+1=j.val ∨ j.val+1=i.val) := by
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩) e
    · exact ⟨j,rfl,(oa.2 i j).mp ((packAdj _ _).mp e)⟩
    · exact False.elim (sep i j ((packAdj _ _).mp e))
  obtain ⟨j,rfl,hj⟩ := near _ hv ev
  obtain ⟨l,rfl,hl⟩ := near _ hw ew
  obtain ⟨p,rfl,hp⟩ := near _ ht et
  have neq : ∀ x y, pack (a x) ≠ pack (a y) → x.val ≠ y.val :=
    fun _ _ h e => h (congrArg (fun i => pack (a i)) (Fin.ext e))
  have := neq _ _ ne1
  have := neq _ _ ne2
  have := neq _ _ ne3
  omega
def room (m x y z : Nat) : Bool :=
  let f := (farSites m x y z false).length
  let t := (farSites m x y z true).length
  decide (9 ≤ f ∧ 9 ≤ t ∧ 19 ≤ f + t)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem fits_room {k r m x y z : Nat} (len : k+r=23)
    (ok : splitFits m x y z k r = true) : room m x y z = true := by
  have f := List.all_eq_true.mp ok false (by simp)
  have t := List.all_eq_true.mp ok true (by simp)
  simp only [room,decide_eq_true_eq]
  simp only [colorNeed,colorCapacity] at f t
  cases hx : color x <;> cases hz : color z <;>
    by_cases hr : 0 < r <;> simp [hx,hz,hr] at f t <;> omega
abbrev Star := Nat × Nat × Nat × Nat
def refutes (m x y z : Nat) (stars : List Star) : Bool :=
  let forced := fun p => !room (m ||| drawn [p]) x y z
  stars.all (fun (u,v,w,t) => claw u v w t && forced v && forced w && forced t) &&
    !room (m ||| drawn (stars.map Prod.fst)) x y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem light {m x y z : Nat} (stars : List Star) (cert : refutes m x y z stars = true) :
    LightExcluded 0 23 m x y z := by
  intro k hk mk _ a b oa ob hx hy hz ha hb apart
  let used := fun u => InRun a u ∨ InRun b u
  have space : ∀ l : List Nat, (∀ u ∈ l, ¬ used u) → room (m ||| drawn l) x y z = true := by
    intro l h
    have free : ∀ u, used u → m.testBit u = false → (m ||| drawn l).testBit u = false := by
      intro u hu hm
      rw [Nat.testBit_or,hm,Bool.false_or]
      exact Bool.eq_false_iff.mpr (fun e => h u ((drawn_spec _ _).mp e) hu)
    rw [←hx,←hy,←hz]
    exact fits_room (by omega : k+(23-k)=23) (split_fits_of_words mk a b oa ob
      (fun i e f => free _ (.inl ⟨i,rfl⟩) (ha i e f))
      (fun i e => free _ (.inr ⟨i,rfl⟩) (hb i e)) apart)
  have must : ∀ v, (!room (m ||| drawn [v]) x y z) = true → used v := by
    intro v h
    apply Classical.byContradiction
    intro miss
    rw [space [v] (by simpa using miss)] at h
    contradiction
  obtain ⟨ok,bad⟩ := Bool.and_eq_true_iff.mp cert
  suffices room (m ||| drawn (stars.map Prod.fst)) x y z = true by rw [this] at bad; contradiction
  apply space
  intro u hu hit
  obtain ⟨⟨p,v,w,t⟩,hm,rfl⟩ := List.mem_map.mp hu
  have h := List.all_eq_true.mp ok _ hm
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨e,hv⟩,hw⟩,ht⟩ := h
  rcases hit with hit|hit
  · exact noClaw oa (fun i j => (apart i j).2) hit (must _ hv) (must _ hw) (must _ ht) e
  · exact noClaw ob (fun j i g => (apart i j).2 (wordAdj_sym 6 g)) hit
      (must _ hv).symm (must _ hw).symm (must _ ht).symm e
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem farSwap (m x y z : Nat) (c : Bool) :
    farSites m x y z c = farSites m y x z c ∧ farSites m x y z c = farSites m x z y c := by
  unfold farSites
  constructor <;> congr 1 <;> funext i <;> simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem sameStar {m x y z a b c : Nat} {stars : List Star}
    (h : ∀ mask col, farSites mask x y z col = farSites mask a b c col)
    (cert : refutes m x y z stars = true) : refutes m a b c stars = true := by
  simpa only [refutes,room,h] using cert
def batch (m x y z : Nat) := ∀ a b c,
    (a=x ∧ b=y ∧ c=z) ∨ (a=y ∧ b=x ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨
    (a=z ∧ b=x ∧ c=y) ∨ (a=y ∧ b=z ∧ c=x) ∨ (a=z ∧ b=y ∧ c=x) →
    LightExcluded 0 23 m a b c
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem six {m x y z : Nat} (stars : List Star) (cert : refutes m x y z stars = true) :
    batch m x y z := by
  have yxz := sameStar (fun n c => (farSwap n x y z c).1) cert
  have xzy := sameStar (fun n c => (farSwap n x y z c).2) cert
  have zxy := sameStar (fun n c => (farSwap n x z y c).1) xzy
  have yzx := sameStar (fun n c => (farSwap n y x z c).2) yxz
  have zyx := sameStar (fun n c => (farSwap n y z x c).1) yzx
  rintro a b c (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact light stars cert
  · exact light stars yxz
  · exact light stars xzy
  · exact light stars zxy
  · exact light stars yzx
  · exact light stars zyx
end C3Sat
end
section
namespace C3Sat
abbrev Entry := Nat × Nat × Nat × Nat × List Star
def entries : List Entry := [
(9267043763581407371,22,34,63, [(5,4,13,21), (9,8,11,13), (17,16,19,21), (24,8,16,56)]),
(9267051460162801803,22,34,63, [(5,4,13,21), (9,8,11,13), (17,16,19,21), (24,8,16,56)]),
(13917613168373575819,0,25,43, [(23,19,22,31), (30,14,22,31), (51,19,49,55), (54,22,52,55)]),
(13935032405212844171,34,56,63, [(5,4,13,21), (9,8,11,13), (17,16,19,21), (20,4,16,21)]),
(13953641827953586315,0,25,43, [(23,19,22,31), (30,14,22,31), (45,37,44,61), (60,44,52,61)]),
(13953641827953586315,25,36,43, [(6,2,14,22), (10,2,8,14), (23,19,22,31), (30,14,22,31)]),
(14096562001510969483,0,43,62, [(17,19,21,49), (23,19,21,31), (29,21,31,61), (51,19,49,50)]),
(14096562001510969483,43,48,62, [(6,2,4,14), (10,2,8,14), (23,19,21,31), (29,21,31,61)]),
(14096562001510977675,0,43,62, [(17,19,21,49), (23,19,21,31), (29,13,21,31), (45,13,44,61)]),
(14096562001510977675,43,48,62, [(5,4,13,21), (23,19,21,31), (29,13,21,31), (45,13,44,61)]),
(16223456040148316299,0,25,43, [(23,19,22,31), (30,14,22,31), (51,19,49,55), (54,22,52,55)]),
(16223456040148316299,25,36,43, [(6,2,14,22), (10,2,8,14), (23,19,22,31), (30,14,22,31)])
]
set_option maxHeartbeats 600000000 in
theorem certificates : entries.all (fun (m,x,y,z,l) => refutes m x y z l) = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem sealed : ∀ e ∈ entries, batch e.1 e.2.1 e.2.2.1 e.2.2.2.1 := by
  rintro ⟨m,x,y,z,l⟩ h
  exact six l (List.all_eq_true.mp certificates _ h)
open C3Rows SnakeCross3PortColor
def recorded (m x y z : Nat) : Prop :=
  ∃ a b c l, (m,a,b,c,l) ∈ entries ∧
    ((x=a ∧ y=b ∧ z=c) ∨ (x=b ∧ y=a ∧ z=c) ∨ (x=a ∧ y=c ∧ z=b) ∨
     (x=c ∧ y=a ∧ z=b) ∨ (x=b ∧ y=c ∧ z=a) ∨ (x=c ∧ y=b ∧ z=a))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem recorded_excluded {m x y z : Nat} (h : recorded m x y z) :
    LightExcluded 0 23 m x y z := by
  obtain ⟨a,b,c,l,e,perm⟩ := h
  exact sealed _ e x y z perm
def Rest25 (s : Nat) : Prop :=
  ∀ m ∈ masks 25 s, ∀ x y z, Marked 25 s m x y z →
    FitsRoot 0 23 m x y z → ¬ recorded m x y z → LightExcluded 0 23 m x y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem remaining25 {s : Nat} (rest : Rest25 s) : Remaining 25 s := by
  intro m mem x y z mark _ fit
  by_cases h : recorded m x y z
  · exact recorded_excluded h
  exact rest m mem x y z mark fit h
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower25 (rest : ∀ s, s ≤ 12 → Rest25 s) :
    SnakeCross3Completion.LowerTotalBlocked 25 :=
  lower_of_remaining (.inr rfl) (fun s hs => remaining25 (rest s hs))
end C3Sat
end
section
namespace C3Sat
open SnakeCut SnakeOneCrossing SnakePairPacking SnakePairFirst SnakePairLink
  SnakeCross3PortColor LeftToSolvePilot
inductive Tree where
| leaf
| cut (u v w t : Nat) (a b c d : Tree)
def verify (x y z : Nat) : Tree → Nat → Bool
| .leaf, m => !room m x y z
| .cut u v w t a b c d, m =>
    claw u v w t && verify x y z a (m ||| drawn [u]) &&
    verify x y z b (m ||| drawn [v]) && verify x y z c (m ||| drawn [w]) &&
    verify x y z d (m ||| drawn [t])
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem sound {m x y z : Nat} (tree : Tree) (cert : verify x y z tree m = true) :
    LightExcluded 0 23 m x y z := by
  induction tree generalizing m with
  | leaf =>
    intro k hk mk _ a b oa ob hx hy hz ha hb apart
    have ok := fits_room (by omega : k+(23-k)=23) (split_fits_of_words mk a b oa ob ha hb apart)
    rw [hx,hy,hz] at ok
    simp [verify,ok] at cert
  | cut u v w t _ _ _ _ iu iv iw it =>
    simp only [verify,Bool.and_eq_true] at cert
    obtain ⟨⟨⟨⟨e,cu⟩,cv⟩,cw⟩,ct⟩ := cert
    intro k hk mk rk a b oa ob hx hy hz ha hb apart
    have must : ∀ p, LightExcluded 0 23 (m ||| drawn [p]) x y z → InRun a p ∨ InRun b p := by
      intro p h
      apply Classical.byContradiction
      intro miss
      apply h k hk mk rk a b oa ob hx hy hz _ _ apart
      · intro i hi hj
        rw [Nat.testBit_or,ha i hi hj,Bool.false_or]
        exact Bool.eq_false_iff.mpr (fun bad =>
          miss (.inl ⟨i,List.mem_singleton.mp ((drawn_spec _ _).mp bad)⟩))
      · intro i hi
        rw [Nat.testBit_or,hb i hi,Bool.false_or]
        exact Bool.eq_false_iff.mpr (fun bad =>
          miss (.inr ⟨i,List.mem_singleton.mp ((drawn_spec _ _).mp bad)⟩))
    rcases must u (iu cu) with h|h
    · exact noClaw oa (fun i j => (apart i j).2) h (must v (iv cv)) (must w (iw cw)) (must t (it ct)) e
    · exact noClaw ob (fun j i g => (apart i j).2 (wordAdj_sym 6 g)) h
        (must v (iv cv)).symm (must w (iw cw)).symm (must t (it ct)).symm e
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem congrVerify {x y z a b c : Nat}
    (h : ∀ mask col, farSites mask x y z col = farSites mask a b c col)
    (tree : Tree) (m : Nat) : verify x y z tree m = verify a b c tree m := by
  induction tree generalizing m with
  | leaf => simp only [verify,room,h]
  | cut _ _ _ _ _ _ _ _ iu iv iw it => simp only [verify,iu,iv,iw,it]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem treeSix {x y z m : Nat} (tree : Tree) (cert : verify x y z tree m = true) :
    batch m x y z := by
  have yxz := (congrVerify (fun n c => (farSwap n x y z c).1) tree m).symm.trans cert
  have xzy := (congrVerify (fun n c => (farSwap n x y z c).2) tree m).symm.trans cert
  have zxy := (congrVerify (fun n c => (farSwap n x z y c).1) tree m).symm.trans xzy
  have yzx := (congrVerify (fun n c => (farSwap n y x z c).2) tree m).symm.trans yxz
  have zyx := (congrVerify (fun n c => (farSwap n y z x c).1) tree m).symm.trans yzx
  rintro a b c (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact sound tree cert
  · exact sound tree yxz
  · exact sound tree xzy
  · exact sound tree zxy
  · exact sound tree yzx
  · exact sound tree zyx
end C3Sat
end
section
namespace C3Sat
open C3Rows SnakeCross3PortColor
abbrev TreeEntry := Nat × Nat × Nat × Nat × Tree
def trees : List TreeEntry := [
(9267043763581407371,0,22,63, (.cut 56 58 60 24 .leaf (.cut 11 9 43 10 .leaf (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf))) (.cut 11 9 43 10 .leaf (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf))) (.cut 11 9 43 10 .leaf (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 58 60 57 .leaf .leaf .leaf .leaf) (.cut 56 58 60 57 .leaf .leaf .leaf .leaf) (.cut 56 58 60 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf) (.cut 35 39 43 33 .leaf .leaf .leaf .leaf))))),
(9267043901020360843,0,22,45, (.cut 58 56 59 62 (.cut 43 11 35 59 (.cut 56 57 60 24 .leaf (.cut 21 17 5 53 .leaf .leaf .leaf .leaf) (.cut 21 17 5 53 .leaf .leaf .leaf .leaf) (.cut 21 17 5 53 .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) .leaf .leaf .leaf)),
(9267043901020360843,0,22,63, (.cut 5 37 21 13 (.cut 56 58 60 24 .leaf (.cut 35 33 39 43 .leaf (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf)) (.cut 35 33 39 43 .leaf (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf)) (.cut 35 33 39 43 .leaf (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 11 9 43 10 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf))) .leaf .leaf .leaf)),
(9267051460162801803,0,22,63, (.cut 56 40 58 60 .leaf (.cut 56 58 60 24 .leaf (.cut 21 5 17 53 .leaf (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 58 60 57 .leaf .leaf .leaf .leaf) (.cut 56 58 60 57 .leaf .leaf .leaf .leaf) (.cut 56 58 60 57 .leaf .leaf .leaf .leaf))) (.cut 56 40 60 24 .leaf (.cut 21 5 17 53 .leaf (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf) (.cut 56 60 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 40 24 57 .leaf .leaf .leaf .leaf) (.cut 56 40 24 57 .leaf .leaf .leaf .leaf) (.cut 56 40 24 57 .leaf .leaf .leaf .leaf)) (.cut 44 40 46 60 .leaf (.cut 21 5 17 53 .leaf .leaf .leaf .leaf) (.cut 21 5 17 53 .leaf .leaf .leaf .leaf) (.cut 21 5 17 53 .leaf .leaf .leaf .leaf))) (.cut 56 40 58 24 .leaf (.cut 21 5 17 53 .leaf (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf) (.cut 56 58 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 40 24 57 .leaf .leaf .leaf .leaf) (.cut 56 40 24 57 .leaf .leaf .leaf .leaf) (.cut 56 40 24 57 .leaf .leaf .leaf .leaf)) (.cut 21 5 17 53 .leaf (.cut 56 40 58 57 .leaf .leaf .leaf .leaf) (.cut 56 40 58 57 .leaf .leaf .leaf .leaf) (.cut 56 40 58 57 .leaf .leaf .leaf .leaf))))),
(9267051597601755275,0,22,45, (.cut 58 56 62 59 (.cut 56 57 60 24 .leaf (.cut 21 17 5 53 .leaf (.cut 56 60 24 40 .leaf .leaf .leaf .leaf) (.cut 56 60 24 40 .leaf .leaf .leaf .leaf) (.cut 56 60 24 40 .leaf .leaf .leaf .leaf)) (.cut 21 17 5 53 .leaf (.cut 56 57 24 40 .leaf .leaf .leaf .leaf) (.cut 56 57 24 40 .leaf .leaf .leaf .leaf) (.cut 56 57 24 40 .leaf .leaf .leaf .leaf)) (.cut 56 57 60 40 .leaf (.cut 21 17 5 53 .leaf .leaf .leaf .leaf) (.cut 21 17 5 53 .leaf .leaf .leaf .leaf) (.cut 21 17 5 53 .leaf .leaf .leaf .leaf))) .leaf .leaf .leaf)),
(9267051597601755275,0,22,63, (.cut 56 40 58 60 .leaf (.cut 5 37 21 13 (.cut 56 58 60 24 .leaf (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) (.cut 5 37 21 13 (.cut 56 40 60 24 .leaf (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf) (.cut 5 37 21 13 (.cut 56 40 58 24 .leaf (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf) (.cut 37 33 39 53 .leaf .leaf .leaf .leaf)) .leaf .leaf .leaf))),
(13878729764828926091,0,22,42, (.cut 61 57 60 53 (.cut 39 35 38 47 .leaf (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)),
(13878737461410320523,0,22,42, (.cut 61 57 60 53 (.cut 39 35 38 47 .leaf (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 21 5 17 53 (.cut 56 57 60 24 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)),
(13946246667901915275,0,22,37, (.cut 41 43 9 57 (.cut 59 43 57 58 (.cut 11 43 9 10 (.cut 60 44 61 52 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)),
(13946246667901915275,0,37,62, (.cut 41 43 9 57 (.cut 11 43 9 10 (.cut 21 23 17 20 (.cut 43 59 35 47 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf .leaf)),
(13917613168373575819,0,25,63, (.cut 51 35 19 49 (.cut 22 6 23 30 .leaf (.cut 10 42 14 11 (.cut 22 23 30 54 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 10 14 42 11 (.cut 22 6 30 54 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 10 42 14 11 (.cut 22 6 23 54 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf)),
(13935032405212844171,0,56,63, (.cut 36 38 44 52 (.cut 21 5 17 20 .leaf (.cut 51 19 35 50 (.cut 21 17 20 23 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 51 35 19 50 (.cut 21 5 20 23 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) (.cut 51 19 35 50 (.cut 21 5 17 23 .leaf .leaf .leaf .leaf) .leaf .leaf .leaf)) .leaf .leaf .leaf))
]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem trees_verified : trees.all (fun (m,x,y,z,l) => verify x y z l m) = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem trees_sealed : ∀ e ∈ trees, batch e.1 e.2.1 e.2.2.1 e.2.2.2.1 := by
  rintro ⟨m,x,y,z,l⟩ h
  exact treeSix l (List.all_eq_true.mp trees_verified _ h)
def treeRecorded (m x y z : Nat) : Prop :=
  ∃ a b c l, (m,a,b,c,l) ∈ trees ∧
    ((x=a ∧ y=b ∧ z=c) ∨ (x=b ∧ y=a ∧ z=c) ∨ (x=a ∧ y=c ∧ z=b) ∨
     (x=c ∧ y=a ∧ z=b) ∨ (x=b ∧ y=c ∧ z=a) ∨ (x=c ∧ y=b ∧ z=a))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem treeRecorded_excluded {m x y z : Nat} (h : treeRecorded m x y z) :
    LightExcluded 0 23 m x y z := by
  obtain ⟨a,b,c,l,e,perm⟩ := h
  exact trees_sealed _ e x y z perm
def AfterTrees (s : Nat) : Prop :=
  ∀ m ∈ masks 25 s, ∀ x y z, Marked 25 s m x y z →
    FitsRoot 0 23 m x y z → ¬ recorded m x y z → ¬ treeRecorded m x y z → LightExcluded 0 23 m x y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem afterTrees {s : Nat} (rest : AfterTrees s) : Rest25 s := by
  intro m mem x y z mark fit prev
  by_cases h : treeRecorded m x y z
  · exact treeRecorded_excluded h
  exact rest m mem x y z mark fit prev h
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lowerAfterTrees (rest : ∀ s, s ≤ 12 → AfterTrees s) :
    SnakeCross3Completion.LowerTotalBlocked 25 :=
  lower25 (fun s hs => afterTrees (rest s hs))
end C3Sat
end
section
namespace C3Sat
open C3Rows SnakeCut SnakeOneCrossing SnakeTwoForest SnakePairPacking
  SnakeCross3PortColor LeftToSolvePilot SnakeForestCert
def nbr (m p : Nat) : List Nat :=
  (List.range 64).filter fun q => m.testBit q && singleFlip 6 p q
def ends (m : Nat) := (List.range 64).filter fun p => m.testBit p && decide ((nbr m p).length ≤ 1)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem unpacked {p : Nat} (hp : p<64) : ∃ w : Word 6, pack w=p := by
  let w : Word 6 := fun i => p.testBit i.val
  refine ⟨w,Nat.eq_of_testBit_eq ?_⟩
  intro i
  by_cases hi : i<6
  · exact pack_bit w ⟨i,hi⟩
  have le : 2^6 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt w) le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp le)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem endpoint {m k : Nat} {a : Fin (k+1) → Word 6} {i : Fin (k+1)}
    (ord : Ordered (@wordAdj 6) a) (e : i.val=0 ∨ i.val=k)
    (occ : m.testBit (pack (a i)) = true)
    (locality : ∀ w, m.testBit (pack w) = true → wordAdj (a i) w → ∃ j, w=a j) :
    pack (a i) ∈ ends m := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (pack_lt _),Bool.and_eq_true_iff.mpr ⟨occ,decide_eq_true ?_⟩⟩
  let j : Fin (k+1) := ⟨if i.val=0 then min k 1 else k-1,by split <;> omega⟩
  have sub : nbr m (pack (a i)) ⊆ [pack (a j)] := by
    intro v mem
    obtain ⟨bound,h⟩ := List.mem_filter.mp mem
    obtain ⟨w,rfl⟩ := unpacked (List.mem_range.mp bound)
    obtain ⟨bit,edge⟩ := Bool.and_eq_true_iff.mp h
    have adj := (packAdj _ _).mp edge
    obtain ⟨l,rfl⟩ := locality w bit adj
    have step := (ord.2 i l).mp adj
    have eq : l=j := Fin.ext (by simp only [j]; split <;> omega)
    simp [eq]
  exact List.Nodup.length_le_of_subset (List.nodup_range.filter _) sub
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem marked_ends {n s m x y z : Nat} (h : Marked n s m x y z) :
    x ∈ ends m ∧ y ∈ ends m ∧ z ∈ ends m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨a,c,H,f,_,_,mc,iso,supp,hx,hy,hz⟩ := h
  subst x y z
  have left : Ordered (@wordAdj 6) (f ∘ H.left) :=
    ⟨fun _ _ e => H.leftOrdered.1 (iso.1 e),fun i j => (iso.2 _ _).trans (H.leftOrdered.2 i j)⟩
  have right : Ordered (@wordAdj 6) (f ∘ H.right) :=
    ⟨fun _ _ e => H.rightOrdered.1 (iso.1 e),fun i j => (iso.2 _ _).trans (H.rightOrdered.2 i j)⟩
  have endR : ∀ j : Fin (c+1), j.val=0 ∨ j.val=c → pack (f (H.right j)) ∈ ends m := by
    intro j hj
    refine @endpoint m c (f ∘ H.right) j right hj ((supp (f (H.right j))).mpr (.inr ⟨j,rfl⟩)) ?_
    intro w bit edge
    rcases (supp w).mp bit with ⟨i,rfl⟩|r
    · exact False.elim ((H.apart i j).2 ((iso.2 _ _).mp (wordAdj_sym 6 edge)))
    · exact r
  refine ⟨@endpoint m a (f ∘ H.left) (Fin.last a) left (.inr rfl) ((supp (f (H.left (Fin.last a)))).mpr (.inl ⟨Fin.last a,rfl⟩)) ?_,
    endR 0 (.inl rfl),endR (Fin.last c) (.inr rfl),?_,?_,?_⟩
  · intro w bit edge
    rcases (supp w).mp bit with l|⟨j,rfl⟩
    · exact l
    · exact False.elim ((H.apart (Fin.last a) j).2 ((iso.2 _ _).mp edge))
  · exact fun e => (H.apart (Fin.last a) 0).1 (iso.1 (pack_injective e))
  · exact fun e => (H.apart (Fin.last a) (Fin.last c)).1 (iso.1 (pack_injective e))
  · intro e
    have eq := congrArg Fin.val (H.rightOrdered.1 (iso.1 (pack_injective e)))
    change 0=c at eq
    omega
end C3Sat
end
section
open SFE SPL
namespace Rechecked
def Near25P12MaskCoverccc8920e75a5_0Vals : List Nat := [9267043763581407371,9267043901020360843,9267051460162801803,9267051597601755275,9334593634823360651,9334595833846616203,13878694735075659915,13878702431657054347,13878729764828926091,13878737461410320523,13946246667901915275,13946279636070879371]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem Near25P12MaskCoverccc8920e75a5_0 : (eM l6 12 25 5 ⟨29,17293593269630140416,805359755,5⟩ 14987750260380794880).all Near25P12MaskCoverccc8920e75a5_0Vals.contains = true := by decide +kernel
end Rechecked
end
section
namespace C3Sat
open C3Rows SnakeCross3PortColor
abbrev Key := Nat × Nat × Nat × Nat
def scope := Rechecked.Near25P12MaskCoverccc8920e75a5_0Vals ++
  [13917613168373575819,13935032405212844171,13953641827953586315,
   14096562001510969483,14096562001510977675,16223456040148316299]
def candidates (m : Nat) : List Key :=
  let es := ends m
  es.flatMap fun x => es.flatMap fun y => es.filterMap fun z =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z then some (m,x,y,z) else none
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem ports_covered {n s m x y z : Nat} (mark : Marked n s m x y z) :
    (m,x,y,z) ∈ candidates m := by
  obtain ⟨hx,hy,hz,xy,xz,yz⟩ := marked_ends mark
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,
    List.mem_filterMap.mpr ⟨z,hz,if_pos ⟨xy,xz,yz⟩⟩⟩⟩
def orders {α : Type} (e : Nat × Nat × Nat × Nat × α) : List Key :=
  let (m,x,y,z,_) := e
  [(m,x,y,z),(m,y,x,z),(m,x,z,y),(m,z,x,y),(m,y,z,x),(m,z,y,x)]
def checkedKeys := entries.flatMap orders ++ trees.flatMap orders
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem key_excluded {m x y z : Nat} (h : (m,x,y,z) ∈ checkedKeys) :
    LightExcluded 0 23 m x y z := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨⟨n,a,b,c,l⟩,mem,k⟩ := List.mem_flatMap.mp h
    simp only [orders,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)
    all_goals exact sealed _ mem _ _ _ (by simp)
  · obtain ⟨⟨n,a,b,c,l⟩,mem,k⟩ := List.mem_flatMap.mp h
    simp only [orders,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at k
    rcases k with (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)
    all_goals exact trees_sealed _ mem _ _ _ (by simp)
def initial := scope.flatMap candidates
def capacity := initial.filter fun (m,x,y,z) => room m x y z
def pending := capacity.filter fun key => !checkedKeys.contains key
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem local_cover {s m x y z : Nat} (hm : m ∈ scope) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z ∨ (m,x,y,z) ∈ pending := by
  by_cases h : (m,x,y,z) ∈ checkedKeys
  · exact Or.inl (key_excluded h)
  by_cases fit : FitsRoot 0 23 m x y z
  · obtain ⟨k,hk,_,_,_,ok⟩ := fit
    exact Or.inr (List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨m,hm,ports_covered mark⟩,fits_room (by omega : k+(23-k)=23) ok⟩,
      by simp [h]⟩)
  exact Or.inl (light_of_impossible fit)
set_option maxHeartbeats 600000000 in
theorem counts : initial.length = 432 ∧ capacity.length = 330 ∧ pending.length = 186 := by decide +kernel
end C3Sat
end
section
namespace C3Sat
open C3Rows SnakeCut SnakePairPacking SnakeCross3PortColor LeftToSolvePilot
def cutOK (m d : Nat) := (List.range 64).all fun p =>
  !(m.testBit p) || (nbr m p).all fun q => d.testBit p == d.testBit q
set_option maxHeartbeats 600000000 in
theorem connected {n s m x y z d : Nat} (mark : Marked n s m x y z) (ok : cutOK m d = true) :
    d.testBit y = d.testBit z := by
  obtain ⟨a,c,H,f,_,_,_,iso,supp,_,hy,hz⟩ := mark
  let p := fun i => pack (f (H.right i))
  have mem (i) : m.testBit (p i) = true := (supp _).mpr (.inr ⟨i,rfl⟩)
  have chain (i : Fin (c+1)) : d.testBit (p 0) = d.testBit (p i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      apply ih.trans
      have good := List.all_eq_true.mp ok (p i.castSucc) (List.mem_range.mpr (pack_lt _))
      rw [mem,Bool.not_true,Bool.false_or] at good
      have edge := (H.rightOrdered.2 i.castSucc i.succ).mpr (Or.inl rfl)
      exact eq_of_beq (List.all_eq_true.mp good (p i.succ)
        (List.mem_filter.mpr ⟨List.mem_range.mpr (pack_lt _),
          Bool.and_eq_true_iff.mpr ⟨mem i.succ,(packAdj _ _).mpr ((iso.2 _ _).mpr edge)⟩⟩))
  rw [←hy,←hz]
  exact chain (Fin.last c)
def cuts : List (Nat × Nat) := [
(9267043763581407371,1044697227),
(9267043901020360843,1044697227),
(9267051460162801803,1044697227),
(9267051597601755275,1044697227),
(9334593634823360651,1044697227),
(9334595833846616203,1044697227),
(13878694735075659915,1044697227),
(13878702431657054347,1044697227),
(13878729764828926091,1044697227),
(13878737461410320523,1044697227),
(13946246667901915275,1044697227),
(13946279636070879371,1044697227),
(13917613168373575819,13844136104589045899),
(13935032405212844171,13853072454836342923),
(13953641827953586315,13880164764169056395),
(14096562001510969483,216454257599361163),
(14096562001510977675,216454257599369355),
(16223456040148316299,16149978976363786379)
]
set_option maxHeartbeats 600000000 in
theorem cuts_ok : cuts.all (fun (m,d) => cutOK m d) = true := by decide +kernel
def same (m y z : Nat) := cuts.all fun (a,d) => m != a || d.testBit y == d.testBit z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem same_of_marked {n s m x y z : Nat} (mark : Marked n s m x y z) : same m y z = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,d⟩ mem
  by_cases h : m=a
  · subst a
    have ok : cutOK m d = true := List.all_eq_true.mp cuts_ok _ mem
    simp [connected mark ok]
  · simp [h]
def residual := pending.filter fun (m,_,y,z) => same m y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem shard {s m x y z : Nat} (hm : m ∈ scope) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z ∨ (m,x,y,z) ∈ residual :=
  (local_cover hm mark).imp_right (fun mem => List.mem_filter.mpr ⟨mem,same_of_marked mark⟩)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem residual_size : residual.length = 62 := by decide +kernel
def OutsideOrPending (s : Nat) :=
  ∀ m ∈ masks 25 s, ∀ x y z, Marked 25 s m x y z → FitsRoot 0 23 m x y z →
    (m ∉ scope ∨ (m,x,y,z) ∈ residual) → LightExcluded 0 23 m x y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem remaining_of_shard {s : Nat} (rest : OutsideOrPending s) : Remaining 25 s := by
  intro m mem x y z mark _ fit
  by_cases h : m ∈ scope
  · exact (shard h mark).elim id (fun row => rest m mem x y z mark fit (.inr row))
  exact rest m mem x y z mark fit (.inl h)
end C3Sat
end
section
namespace C3Joint
open SnakeCut SnakeOneCrossing SPP SnakePairSecond SnakePairCounts
  SnakePairPacking SnakePairRoute SnakePairTail SPL SnakeCross3PortColor
  LeftToSolvePilot
def clip (c : Config) (x f : Nat) := f &&& (c.all ^^^ c.adj[x]!)
def finish (c : Config) : Nat → Nat → Nat → Bool
| 0,_,_ => true
| n+1,x,f => decide (n+1 ≤ popBytes 8 f) && (List.range 6).any fun i =>
  let v := x ^^^ 2^i
  f.testBit v && finish c n v (clip c x f)
def joint (c : Config) (y z : Nat) : Nat → Nat → Nat → Bool
| 0,x,_ => x == y
| n+1,x,f =>
  if x == y then finish c (n+1) z (clip c x f)
  else f.testBit y && decide (n+1 ≤ popBytes 8 f) && (List.range 6).any fun i =>
    let v := x ^^^ 2^i
    f.testBit v && !c.adj[z]!.testBit v && joint c y z n v (clip c x f)
def Fits (f : Nat) (xs : List Nat) := ∀ v ∈ xs, v<64 ∧ f.testBit v = true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem enough {xs : List Nat} {f : Nat} (nd : xs.Nodup) (fit : Fits f xs) :
    xs.length ≤ popBytes 8 f := by
  rw [popBytes_exact,countBits,List.countP_eq_length_filter]
  exact nd.length_le_of_subset (fun v hv =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (fit v hv).1,(fit v hv).2⟩)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem tail_sound {x f : Nat} {xs : List Nat} (path : Tail x f xs) :
    finish cfg xs.length x f = true := by
  induction path with
  | nil => rfl
  | @cons x f v xs i hi hx step good _ ih =>
    have size := enough good.1 good.2.1
    rw [List.length_cons] at size
    rw [List.length_cons,finish,decide_eq_true size,Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    simp only [←step,(good.2.1 v (by simp)).2,Bool.true_and]
    exact ih
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem joint_sound {x f z : Nat} {xs ys : List Nat}
    (hx : x<64) (hz : z<64) (pa : InducedSuffix x xs) (pb : InducedSuffix z ys)
    (nd : (x::(xs ++ ys)).Nodup) (fit : Fits f (xs ++ ys))
    (sep : ∀ u ∈ x::xs, ∀ v ∈ ys, singleFlip 6 u v=false)
    (away : ∀ u ∈ xs, singleFlip 6 z u=false) :
    joint cfg (xs.getLastD x) z (xs.length+ys.length) x f = true := by
  induction xs generalizing x f with
  | nil =>
    simp only [List.nil_append] at nd fit
    have ft : Fits (trim x f) ys := by
      intro v hv
      obtain ⟨b,g⟩ := fit v hv
      exact ⟨b,remains_free hx b g (sep x (by simp) v hv)⟩
    have ok := tail_sound (suffix_has_trace hz pb (List.nodup_cons.mp nd).2 ft)
    simp only [List.length_nil,Nat.zero_add,List.getLastD_nil]
    cases e : ys.length with
    | zero => simp [joint]
    | succ n => rw [e] at ok; rw [joint,if_pos (by simp)]; exact ok
  | cons v vs ih =>
    have head := fit v (by simp)
    have rest : Fits (trim x f) (vs ++ ys) := by
      intro u hu
      obtain ⟨b,g⟩ := fit u (List.mem_cons_of_mem _ hu)
      apply And.intro b
      apply remains_free hx b g
      rcases List.mem_append.mp hu with h|h
      · exact pa.2.1 u h
      · exact sep x (by simp) u h
    have recOK := ih head.1 pa.2.2 (List.nodup_cons.mp nd).2 rest
      (fun u hu => sep u (List.mem_cons_of_mem _ hu)) (fun u hu => away u (List.mem_cons_of_mem _ hu))
    have last : (v::vs).getLastD x ∈ v::vs := by
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast (by simp),Option.getD_some]
      exact List.getLast_mem _
    have ne : x ≠ (v::vs).getLastD x := fun e =>
      (List.nodup_cons.mp nd).1 (e.symm ▸ List.mem_append_left ys last)
    have size := enough (List.nodup_cons.mp nd).2 fit
    rw [List.length_append,List.length_cons,Nat.succ_add] at size
    rw [List.length_cons,Nat.succ_add,joint,if_neg (by simpa using ne),
      (fit _ (List.mem_append_left ys last)).2,decide_eq_true size,Bool.true_and,Bool.true_and]
    obtain ⟨i,hi,move⟩ := List.any_eq_true.mp pa.1
    have step : x ^^^ 2^i = v := by simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mp move)
    apply List.any_eq_true.mpr
    refine ⟨i,hi,?_⟩
    simp only [step,head.2,neighbors_exact hz,away v (by simp),Bool.not_false,Bool.true_and,
      List.getLastD_cons]
    exact recOK
def possible (m x y z : Nat) :=
  joint l6 y z 23 x ((l6.all ^^^ m) ||| oneBit y)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem path {k : Nat} {a : Fin (k+1) → Word 6} (oa : Ordered (@wordAdj 6) a) :
    InducedSuffix (pack (a 0)) ((q7Segment a 0 k).map pack) := by
  apply packed_suffix
  simpa [getW] using ordered_segment oa k 0 (by omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exclude {m x y z : Nat} (cert : possible m x y z = false) :
    LightExcluded 0 23 m x y z := by
  intro k hk mk _ a b oa ob hx hy hz ha hb apart
  subst x y z
  let f := (cfg.all ^^^ m) ||| oneBit (pack (a (Fin.last k)))
  let xs := (q7Segment a 0 k).map pack
  let ys := (q7Segment b 0 (23-k)).map pack
  have free (u : Nat) (hu : u < 64) (h : m.testBit u = false) : f.testBit u = true := by
    have all : cfg.all.testBit u = true := by
      change ((2^64)-1).testBit u = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hu
    simp [f,Nat.testBit_or,Nat.testBit_xor,all,h]
  have fit : Fits f (xs ++ ys) := by
    intro v hv
    rcases List.mem_append.mp hv with l|r
    · obtain ⟨i,hi,rfl⟩ := numeric_member a l
      refine ⟨pack_lt _,?_⟩
      by_cases last : i.val=k
      · rw [show i=Fin.last k from Fin.ext last]
        simp [f,Nat.testBit_or,oneBitTest]
      exact free _ (pack_lt _) (ha i (by omega) last)
    · obtain ⟨i,hi,rfl⟩ := numeric_member b r
      exact ⟨pack_lt _,free _ (pack_lt _) (hb i (by omega))⟩
  have getA : ∀ u ∈ pack (a 0)::xs, ∃ i, u=pack (a i) := fun _ h => occ_mem a h
  have nd : (pack (a 0)::(xs ++ ys)).Nodup := by
    change ((pack (a 0)::xs) ++ ys).Nodup
    apply List.nodup_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨?_,numeric_segment_nodup oa k 0 (by omega)⟩,
      numeric_segment_nodup ob _ 0 (by omega),?_⟩
    · intro h
      obtain ⟨i,hi,eq⟩ := numeric_member a h
      have := congrArg Fin.val (oa.1 (pack_injective eq))
      simp at this; omega
    · intro u hu v hv eq
      obtain ⟨i,rfl⟩ := getA _ hu
      obtain ⟨j,_,rfl⟩ := numeric_member b hv
      exact (apart i j).1 (pack_injective eq)
  have sep : ∀ u ∈ pack (a 0)::xs, ∀ v ∈ ys, singleFlip 6 u v=false := by
    intro u hu v hv
    obtain ⟨i,rfl⟩ := getA _ hu
    obtain ⟨j,_,rfl⟩ := numeric_member b hv
    exact Bool.eq_false_iff.mpr (fun e => (apart i j).2 ((packAdj _ _).mp e))
  have away : ∀ u ∈ xs, singleFlip 6 (pack (b 0)) u=false := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := numeric_member a hu
    exact Bool.eq_false_iff.mpr (fun e => (apart i 0).2 (wordAdj_sym 6 ((packAdj _ _).mp e)))
  have last : (q7Segment a 0 k).getLastD (a 0) = a (Fin.last k) := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getElem?_eq_getElem
      (by simp [q7Segment]; omega)]
    simp only [Option.getD_some,q7Segment,List.getElem_ofFn,getW]
    rw [dif_pos (by simp; omega)]
    congr 1
    apply Fin.ext
    simp; omega
  have ok := joint_sound (pack_lt _) (pack_lt _) (path oa) (path ob) nd fit sep away
  rw [List.getLastD_map,last,show (q7Segment a 0 k |>.map pack).length +
      (q7Segment b 0 (23-k) |>.map pack).length = 23 by simp [q7Segment]; omega] at ok
  unfold f cfg at ok
  rw [configure6_exact] at ok
  exact Bool.false_ne_true (cert.symm.trans ok)
end C3Joint
end
section
namespace C3Joint
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem first : possible 9267043763581407371 34 0 22 = false := by decide +kernel
end C3Joint
end
section
namespace C3Joint
def rowsB : List (Nat × Nat × Nat × Nat) := [
  (9267043763581407371,34,22,0),
  (9267043901020360843,22,45,63),
  (9267043901020360843,22,63,45),
  (9267051460162801803,34,0,22),
  (9267051460162801803,34,22,0),
  (9267051597601755275,22,45,63),
  (9267051597601755275,22,63,45),
  (9334593634823360651,22,34,63),
  (9334593634823360651,22,63,34),
  (9334593634823360651,34,0,22),
  (9334593634823360651,34,22,0),
  (9334593634823360651,63,0,22),
  (9334593634823360651,63,22,0),
  (9334595833846616203,22,45,63),
  (9334595833846616203,22,63,45)]
set_option maxHeartbeats 600000000 in
theorem checkedB : rowsB.all (fun (m,x,y,z) => !possible m x y z) = true := by
  decide +kernel
end C3Joint
end
section
namespace C3Joint
def rowsC : List (Nat × Nat × Nat × Nat) := [
  (9334595833846616203,45,0,22),
  (9334595833846616203,45,22,0),
  (9334595833846616203,63,0,22),
  (9334595833846616203,63,22,0),
  (13878694735075659915,0,41,62),
  (13878694735075659915,0,62,41),
  (13878694735075659915,41,0,22),
  (13878694735075659915,41,22,0),
  (13878694735075659915,62,0,22),
  (13878694735075659915,62,22,0),
  (13878702431657054347,0,41,62),
  (13878702431657054347,0,62,41),
  (13878702431657054347,41,0,22),
  (13878702431657054347,41,22,0),
  (13878702431657054347,62,0,22)]
set_option maxHeartbeats 600000000 in
theorem checkedC : rowsC.all (fun (m,x,y,z) => !possible m x y z) = true := by
  decide +kernel
end C3Joint
end
section
namespace C3Joint
def rowsD : List (Nat × Nat × Nat × Nat) := [
  (13878702431657054347,62,22,0),
  (13878729764828926091,0,42,62),
  (13878729764828926091,0,62,42),
  (13878729764828926091,62,0,22),
  (13878729764828926091,62,22,0),
  (13878737461410320523,0,42,62),
  (13878737461410320523,0,62,42),
  (13878737461410320523,62,0,22),
  (13878737461410320523,62,22,0),
  (13946246667901915275,62,0,22),
  (13946246667901915275,62,22,0),
  (13946279636070879371,0,38,62),
  (13946279636070879371,0,62,38),
  (13946279636070879371,22,38,62),
  (13946279636070879371,22,62,38)]
set_option maxHeartbeats 600000000 in
theorem checkedD : rowsD.all (fun (m,x,y,z) => !possible m x y z) = true := by
  decide +kernel
end C3Joint
end
section
namespace C3Joint
def rowsE : List (Nat × Nat × Nat × Nat) := [
  (13946279636070879371,38,0,22),
  (13946279636070879371,38,22,0),
  (13946279636070879371,62,0,22),
  (13946279636070879371,62,22,0),
  (13917613168373575819,63,25,43),
  (13917613168373575819,63,43,25),
  (13935032405212844171,0,34,56),
  (13935032405212844171,0,56,34),
  (13953641827953586315,25,0,36),
  (13953641827953586315,25,36,0),
  (14096562001510969483,62,0,48),
  (14096562001510969483,62,48,0),
  (14096562001510977675,62,0,48),
  (14096562001510977675,62,48,0),
  (16223456040148316299,25,0,36),
  (16223456040148316299,25,36,0)]
set_option maxHeartbeats 600000000 in
theorem checkedE : rowsE.all (fun (m,x,y,z) => !possible m x y z) = true := by
  decide +kernel
end C3Joint
end
section
namespace C3Joint
open C3Rows C3Sat SnakeCross3PortColor SFE SPL
def tested : List Key := (9267043763581407371,34,0,22)::(rowsB ++ rowsC ++ rowsD ++ rowsE)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem matches_ledger : C3Sat.residual = tested := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem tested_ok : tested.all (fun (m,x,y,z) => !possible m x y z) = true := by
  simp only [tested,List.all_cons,List.all_append,first,checkedB,checkedC,checkedD,checkedE]
  rfl
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem local_exclusion {s m x y z : Nat} (hm : m ∈ scope) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  rcases shard hm mark with done|pending
  · exact done
  rw [matches_ledger] at pending
  have h : (!possible m x y z) = true := List.all_eq_true.mp tested_ok _ pending
  exact exclude (by simpa using h)
def stem12 :=
  eM l6 12 25 5 ⟨29,17293593269630140416,805359755,5⟩ 14987750260380794880
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem stem12_closed {m x y z : Nat} (hm : m ∈ stem12) (mark : Marked 25 12 m x y z) :
    LightExcluded 0 23 m x y z := by
  have covered := List.all_eq_true.mp Rechecked.Near25P12MaskCoverccc8920e75a5_0 m hm
  exact local_exclusion (List.mem_append_left _ (List.contains_iff_mem.mp covered)) mark
def Outside (s : Nat) : Prop :=
  ∀ m ∈ masks 25 s, m ∉ scope → ∀ x y z, Marked 25 s m x y z →
    FitsRoot 0 23 m x y z → LightExcluded 0 23 m x y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem remaining {s : Nat} (outside : Outside s) : Remaining 25 s := by
  intro m mem x y z mark _ fit
  by_cases hm : m ∈ scope
  · exact local_exclusion hm mark
  exact outside m mem hm x y z mark fit
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower (outside : ∀ s, s ≤ 12 → Outside s) :
    SnakeCross3Completion.LowerTotalBlocked 25 :=
  lower_of_remaining (.inr rfl) (fun s hs => remaining (outside s hs))
end C3Joint
end
section
namespace C3Extra
open C3Sat C3Rows C3Joint SnakeCross3PortColor SnakePairParity LeftToSolvePilot
def mask25 := 696100211161089163
def mask24 := 9683467679614196289
def live (m d : Nat) : List Key :=
  (candidates m).filter fun (_,_,y,z) => d.testBit y == d.testBit z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem live_mem {n s m x y z d : Nat} (mark : Marked n s m x y z) (ok : cutOK m d = true) :
    (m,x,y,z) ∈ live m d :=
  List.mem_filter.mpr ⟨ports_covered mark,beq_iff_eq.mpr (connected mark ok)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem donor25 : (live mask25 911525003).all
    (fun (m,x,y,z) => !possible m x y z) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem mask000_closed {s x y z : Nat} (mark : Marked 25 s mask25 x y z) :
    LightExcluded 0 23 mask25 x y z := by
  have h := List.all_eq_true.mp donor25 _ (live_mem mark (by decide +kernel : cutOK mask25 911525003 = true))
  exact exclude (by simpa using h)
def splitOK (s t m x y z k : Nat) : Bool :=
  decide (2 ≤ k ∧ s ≤ min k (t-k)) &&
  (color y == (if k%2=0 then color x else !color x)) &&
  splitFits m x y z k (t-k)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rejects {s t m x y z : Nat}
    (proof : (List.range (t+1)).any (splitOK s t m x y z) = false) :
    LightExcluded s t m x y z := by
  apply light_of_impossible
  rintro ⟨k,hk,mk,rank,col,cap⟩
  have ok : splitOK s t m x y z k = true := by simp [splitOK,mk,rank,col,cap]
  exact Bool.false_ne_true (proof.symm.trans (List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by omega),ok⟩))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem donor24 : (candidates mask24).all
    (fun (m,x,y,z) => !(List.range 25).any (splitOK 5 24 m x y z)) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank5_mask_closed {x y z : Nat} (mark : Marked 24 5 mask24 x y z) :
    LightExcluded 5 24 mask24 x y z := by
  have h := List.all_eq_true.mp donor24 _ (ports_covered mark)
  exact rejects (by simpa using h)
end C3Extra
end
section
namespace C3Stem
open SFE SPL SPP SFS
def masks20 : List Nat := [9334593634287538315,11640434444477976715,11640438567646580875,11640447346559733899,11568391006652256395,11568383310070861963,11640438705085534347,13946246667366092939,11640403658152398987,11640438773805011083,13946279635535057035,11640438825344618635,11640448531970707595,11568381248486559883,11640437743012860043,11568388945067954315,9334595833310793867,11639875892571066507,16213844264119226507,11638187042710802571,11640157367547777163,11604410045505523851,2417066805669712011]
set_option maxHeartbeats 600000000 in
theorem covers20 :
    (eM l6 12 25 5 ⟨20,17293593269630140416,269537419,5⟩
      (xS l6 20 17293593269630140416)).all masks20.contains = true := by
  decide +kernel
end C3Stem
end
section
namespace C3Stem
open SFE SPL SPP SFS
def masks24 : List Nat := []
set_option maxHeartbeats 600000000 in
theorem covers24 :
    (eM l6 12 25 5 ⟨24,17293593269630140416,285266059,5⟩
      (xS l6 24 17293593269630140416)).all masks24.contains = true := by
  decide +kernel
end C3Stem
end
section
namespace C3Stem
open SFE SPL SPP SFS
def masks60 : List Nat := []
set_option maxHeartbeats 600000000 in
theorem covers60 :
    (eM l6 12 25 5 ⟨60,17293593269630140416,1152921504875335819,6⟩
      (xS l6 60 17293593269630140416)).all masks60.contains = true := by
  decide +kernel
end C3Stem
end
section
open SFE SPL SPP SFS
namespace C3Stem
def parent : State := ⟨28,18446514774791684096,268488843,5⟩
def av := 17293593269630140416
def branch (t : State) :=
  eM l6 12 25 5 t (xS l6 t.x av)
def parentMasks := eM l6 12 25 6 parent av
set_option maxHeartbeats 600000000 in
theorem children : next l6 parent =
    [⟨29,17293593269630140416,805359755,5⟩,
     ⟨24,17293593269630140416,285266059,5⟩,
     ⟨20,17293593269630140416,269537419,5⟩,
     ⟨60,17293593269630140416,1152921504875335819,6⟩] := by
  rfl
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem parent_covered {m : Nat} (h : m ∈ parentMasks) :
    m ∈ C3Joint.stem12 ∨ m ∈ masks20 := by
  unfold parentMasks at h
  rw [eM] at h
  split at h
  · rw [children] at h
    obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact Or.inl mem
    · have := List.contains_iff_mem.mp (List.all_eq_true.mp covers24 m mem)
      simp [masks24] at this
    · exact Or.inr (List.contains_iff_mem.mp (List.all_eq_true.mp covers20 m mem))
    · have := List.contains_iff_mem.mp (List.all_eq_true.mp covers60 m mem)
      simp [masks60] at this
  · simp at h
end C3Stem
end
section
namespace C3Stem
open C3Extra C3Rows C3Sat C3Joint SnakeCross3PortColor
def accepted (m d : Nat) := cutOK m d && (live m d).all
  (fun (_,x,y,z) => !room m x y z || !possible m x y z)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem applyCheck {m d x y z s : Nat} (cert : accepted m d = true)
    (mark : Marked 25 s m x y z) : LightExcluded 0 23 m x y z := by
  unfold accepted at cert
  obtain ⟨ok,checks⟩ := Bool.and_eq_true_iff.mp cert
  have h : (!room m x y z || !possible m x y z) = true :=
    List.all_eq_true.mp checks (m,x,y,z) (live_mem (d:=d) mark ok)
  rcases Bool.or_eq_true_iff.mp h with h|h
  · apply light_of_impossible
    rintro ⟨k,hk,_,_,_,fit⟩
    rw [fits_room (by omega : k+(23-k)=23) fit] at h
    contradiction
  exact exclude (by simpa using h)
end C3Stem
end
section
namespace C3Stem
def group0 : List (Nat × Nat) := [(9334593634287538315,508874891), (11640434444477976715,508874891), (11640438567646580875,508874891), (11640447346559733899,508874891)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem group0_checked : group0.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
end C3Stem
end
section
namespace C3Stem
def group1 : List (Nat × Nat) := [(11568391006652256395,508874891), (11568383310070861963,508874891), (11640438705085534347,508874891), (13946246667366092939,508874891)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem group1_checked : group1.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
end C3Stem
end
section
namespace C3Stem
def group2 : List (Nat × Nat) := [(11640403658152398987,508874891), (11640438773805011083,508874891), (13946279635535057035,508874891), (11640438825344618635,508874891)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem group2_checked : group2.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
end C3Stem
end
section
namespace C3Stem
def group3 : List (Nat × Nat) := [(11640448531970707595,508874891), (11568381248486559883,508874891), (11640437743012860043,508874891), (11568388945067954315,508874891)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem group3_checked : group3.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
end C3Stem
end
section
namespace C3Stem
def group4 : List (Nat × Nat) := [(9334595833310793867,508874891), (11639875892571066507,508874891), (16213844264119226507,508874891), (11638187042710802571,508874891)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem group4_checked : group4.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
end C3Stem
end
section
namespace C3Stem
def group5 : List (Nat × Nat) := [(11640157367547777163,508874891), (11604410045505523851,508874891), (2417066805669712011,508874891)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem group5_checked : group5.all (fun (m,d) => accepted m d) = true := by
  decide +kernel
end C3Stem
end
section
namespace C3Stem
open C3Rows C3Joint C3Extra C3Sat SnakeCross3PortColor
def groups := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem groups_cover : groups.map Prod.fst = masks20 := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem groups_checked : groups.all (fun (m,d) => accepted m d) = true := by
  simp only [groups,List.all_append,group0_checked,group1_checked,group2_checked,
    group3_checked,group4_checked,group5_checked,Bool.and_self]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem sibling_closed {s m x y z : Nat} (hm : m ∈ masks20) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  rw [←groups_cover] at hm
  obtain ⟨⟨a,d⟩,h,rfl⟩ := List.mem_map.mp hm
  exact applyCheck (d:=d) (List.all_eq_true.mp groups_checked (a,d) h) mark
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem parent_closed {m x y z : Nat} (hm : m ∈ parentMasks) (mark : Marked 25 12 m x y z) :
    LightExcluded 0 23 m x y z := by
  rcases parent_covered hm with h|h
  · exact stem12_closed h mark
  · exact sibling_closed h mark
def bank := scope ++ masks20 ++ [mask25]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem bank_size : bank.length = 42 ∧ bank.Nodup := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem bank_closed {s m x y z : Nat} (hm : m ∈ bank) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  simp only [bank,List.mem_append,List.mem_singleton] at hm
  rcases hm with (h|h)|rfl
  · exact local_exclusion h mark
  · exact sibling_closed h mark
  · exact mask000_closed mark
def Outside25 (s : Nat) : Prop :=
  ∀ m ∈ masks 25 s, m ∉ bank → ∀ x y z, Marked 25 s m x y z →
    FitsRoot 0 23 m x y z → LightExcluded 0 23 m x y z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem remaining25_of_outside {s : Nat} (outside : Outside25 s) : Remaining 25 s := by
  intro m mem x y z mark _ fit
  by_cases hm : m ∈ bank
  · exact bank_closed hm mark
  exact outside m mem hm x y z mark fit
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem lower25_of_outside (rest : ∀ s, s ≤ 12 → Outside25 s) :
    SnakeCross3Completion.LowerTotalBlocked 25 :=
  lower_of_remaining (.inr rfl) (fun s hs => remaining25_of_outside (rest s hs))
end C3Stem
end
section
namespace C3Affine
open C3Rows C3Stem SnakeCut SnakeOneCrossing SnakePairPacking SnakePairSymmetry
  SnakeJointNormal SnakeCross3PortColor
abbrev Moves := List (Fin 6 × Fin 6)
def perm : Moves → Word 6 → Word 6
| [], w => w
| (i,j)::ps, w => perm ps (swap i j w)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem perm_ok (ps : Moves) : Isometry (perm ps) ∧ Function.Surjective (perm ps) := by
  induction ps with
  | nil => exact ⟨⟨fun _ _ e => e, fun _ _ => Iff.rfl⟩,fun w => ⟨w,rfl⟩⟩
  | cons ij ps ih =>
    obtain ⟨i,j⟩ := ij
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro u v e
      have h : swap i j u = swap i j v := ih.1.1 e
      simpa only [swap_invol] using congrArg (swap i j) h
    · intro u v
      exact (ih.1.2 _ _).trans (swap_preserves_adjacency i j u v)
    · intro w
      obtain ⟨v,rfl⟩ := ih.2 w
      exact ⟨swap i j v,by simp only [perm,swap_invol]⟩
def bits (n : Nat) : Word 6 := fun i => n.testBit i.val
def move (b : Nat) (ps : Moves) (u : Word 6) := translate (bits b) (perm ps u)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem move_ok (b : Nat) (ps : Moves) :
    Isometry (move b ps) ∧ Function.Surjective (move b ps) := by
  obtain ⟨ip,sp⟩ := perm_ok ps
  have it := translate_isometry (bits b)
  refine ⟨⟨fun _ _ e => ip.1 (it.1 e),fun _ _ => (it.2 _ _).trans (ip.2 _ _)⟩,?_⟩
  intro w
  obtain ⟨u,hu⟩ := sp (translate (bits b) w)
  refine ⟨u,?_⟩
  unfold move
  rw [hu]
  funext i
  change ((w i).xor (bits b i)).xor (bits b i) = w i
  cases w i <;> cases bits b i <;> rfl
def Exact (m d : Nat) (g : Word 6 → Word 6) : Prop :=
  ∀ w, d.testBit (pack (g w)) = m.testBit (pack w)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem transferAny {n r t m d s x y z : Nat} {g : Word 6 → Word 6}
    (iso : Isometry g) (onto : Function.Surjective g) (exactMask : Exact m d g)
    (donor : ∀ x y z, Marked n s d x y z → LightExcluded r t d x y z)
    (mark : Marked n s m x y z) : LightExcluded r t m x y z := by
  obtain ⟨a,c,H,f,sum,rank,mc,fi,supp,hx,hy,hz⟩ := mark
  subst x y z
  have transported : Support H (g ∘ f) d := by
    intro w
    obtain ⟨v,rfl⟩ := onto w
    rw [exactMask,supp]
    simp only [Function.comp_apply,iso.1.eq_iff]
  have both : Isometry (g ∘ f) :=
    ⟨fun _ _ e => fi.1 (iso.1 e),fun _ _ => (iso.2 _ _).trans (fi.2 _ _)⟩
  have ord {k : Nat} {p : Fin (k+1) → Word 6} (op : Ordered (@wordAdj 6) p) :
      Ordered (@wordAdj 6) (g ∘ p) :=
    ⟨fun _ _ e => op.1 (iso.1 e),fun i j => (iso.2 _ _).trans (op.2 i j)⟩
  intro k hk mk rk l r ol or' ex ey ez al ar sep
  apply donor _ _ _ ⟨a,c,H,g ∘ f,sum,rank,mc,both,transported,rfl,rfl,rfl⟩
    k hk mk rk (g ∘ l) (g ∘ r) (ord ol) (ord or')
  · exact congrArg (fun v => pack (g v)) (pack_injective ex)
  · exact congrArg (fun v => pack (g v)) (pack_injective ey)
  · exact congrArg (fun v => pack (g v)) (pack_injective ez)
  · intro i hi hj
    exact (exactMask _).trans (al i hi hj)
  · intro i hi
    exact (exactMask _).trans (ar i hi)
  · exact fun i j => ⟨fun e => (sep i j).1 (iso.1 e),
      fun h => (sep i j).2 ((iso.2 _ _).mp h)⟩
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem transfer {m d s x y z : Nat} {g : Word 6 → Word 6}
    (iso : Isometry g) (onto : Function.Surjective g) (exactMask : Exact m d g)
    (donor : ∀ x y z, Marked 25 s d x y z → LightExcluded 0 23 d x y z)
    (mark : Marked 25 s m x y z) : LightExcluded 0 23 m x y z :=
  transferAny iso onto exactMask donor mark
abbrev Entry := Nat × Nat × Nat × Moves
def valid (donors : List Nat) (e : Entry) :=
  donors.contains e.2.1 && (List.range 64).all fun v =>
    e.2.1.testBit (pack (move e.2.2.1 e.2.2.2 (bits v))) == e.1.testBit v
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem useAny {N r t m d b : Nat} {ps : Moves} {donors : List Nat} (h : valid donors (m,d,b,ps) = true)
    {s x y z : Nat} (donor : ∀ n ∈ donors, ∀ u v w, Marked N s n u v w → LightExcluded r t n u v w)
    (mark : Marked N s m x y z) : LightExcluded r t m x y z := by
  unfold valid at h
  obtain ⟨hd,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨iso,onto⟩ := move_ok b ps
  refine transferAny iso onto ?_ (donor d (List.contains_iff_mem.mp hd)) mark
  intro w
  have eq : bits (pack w) = w := funext (pack_bit w)
  have e : d.testBit (pack (move b ps (bits (pack w)))) = m.testBit (pack w) :=
    eq_of_beq (List.all_eq_true.mp hh (pack w) (List.mem_range.mpr (pack_lt w)))
  rwa [eq] at e
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem useValid {m d b : Nat} {ps : Moves} {donors : List Nat} (h : valid donors (m,d,b,ps) = true)
    {s x y z : Nat} (donor : ∀ n ∈ donors, ∀ u v w, Marked 25 s n u v w → LightExcluded 0 23 n u v w)
    (mark : Marked 25 s m x y z) : LightExcluded 0 23 m x y z :=
  useAny h donor mark
end C3Affine
end
section
namespace C3Low
open C3Affine SnakePairPacking
def images : List Entry := [
  (6416057651187454091,4836493474666926283,52, [(0,1), (1,3), (2,4), (3,4)]),
  (6459300360183129227,4836493474131103947,31, [(0,1), (1,4), (2,4), (3,4), (4,5)]),
  (5306730682117301387,4871959319082717387,55, [(0,1), (1,4), (2,4), (4,5)]),
  (7576544892970905739,14079546784190842059,28, [(0,1), (1,5), (2,4), (3,5), (4,5)]),
  (5306730680776175755,14081798566824658123,28, [(0,1), (1,5), (2,4), (3,5), (4,5)]),
  (14494073920542781579,10638799968620798155,13, [(0,3), (1,5), (2,5), (3,4)]),
  (15098896592720404619,129247816228065419,56, [(0,1), (1,2), (2,3), (4,5)]),
  (15575446785024377995,9323346661663363211,56, [(0,1), (1,4), (3,4)]),
  (14494285045248074891,7501632847057571979,22, [(0,2), (1,4), (3,4), (4,5)]),
  (6423834513117586571,7569184779883827339,22, [(0,2), (1,4), (3,4), (4,5)]),
  (15099490328999150731,14089552614883905675,45, [(0,1), (1,2), (2,3)]),
  (13946274017837359243,14018057970799399051,62, [(1,3), (4,5)]),
  (13946256563090268299,14018065667380793483,62, [(1,3), (4,5)]),
  (14422526380164039819,14024498909914910859,62, [(1,2), (2,4), (3,4)]),
  (14422526379929158795,14024506606496305291,62, [(1,2), (2,4), (3,4)]),
  (6451523498252996747,7569184779348005003,61, [(0,2), (1,3), (2,4)]),
  (10487518439442515083,15177428111102103691,22, [(0,2), (1,3), (4,5)]),
  (11027950394726974603,15177420414520709259,22, [(0,2), (1,3), (4,5)]),
  (6416264376536564875,15170979475405197451,22, [(0,2), (1,3), (4,5)]),
  (5875832421252105355,15170987171986591883,22, [(0,2), (1,3), (4,5)]),
  (5875841200165258379,1282169320298041483,25, [(0,1), (2,3), (4,5)]),
  (10487527218355668107,10476268165733339275,25, [(0,1), (2,3), (4,5)]),
  (14498788507436491915,7504997352639349899,22, [(0,2), (1,2), (2,4), (3,4), (4,5)]),
  (14498858806388499595,7576474541976765579,22, [(0,2), (1,2), (2,5), (3,5)]),
  (14024506606496297099,14422560464789619851,62, [(1,3), (2,3), (3,4)]),
  (14024498909914902667,14422560465024500875,62, [(1,3), (2,3), (3,4)]),
  (16223455988608447627,11640410255324923019,43, [(0,1), (2,4)]),
  (13953641776413717643,11640410255591261323,43, [(0,1), (2,4)]),
  (10487588791006823563,15177428111102095499,22, [(0,2), (1,3), (4,5)]),
  (11028020746291283083,15177420414520701067,22, [(0,2), (1,3), (4,5)]),
  (5263417621557317771,9841873047476281483,55, [(0,4), (1,3), (2,3), (3,4)]),
  (4876587165641905291,14498295993874031755,37, [(0,1), (1,3), (2,4), (3,5), (4,5)]),
  (4876587303078761611,5277175757906420875,37, [(0,1), (1,3), (2,5), (3,4)])
]
def sources := images.map (fun e => e.1)
set_option maxHeartbeats 600000000 in
theorem certified : images.all (fun e => (List.range 64).all fun v =>
    e.2.1.testBit (pack (move e.2.2.1 e.2.2.2 (bits v))) == e.1.testBit v) = true := by
  decide +kernel
end C3Low
end
section
namespace C3Low
open C3Stem
def donor10 : List (Nat × Nat) := [(9841873047476281483,9841872910037328011), (14498295993874031755,14498295993874030731), (5277175757906420875,5277175757906419851)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass10_0 : accepted 9841873047476281483 9841872910037328011 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass10_1 : accepted 14498295993874031755 14498295993874030731 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass10_2 : accepted 5277175757906420875 5277175757906419851 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked10 : donor10.all (fun (m,d) => accepted m d) = true := by
  simp only [donor10,List.all_cons,List.all_nil,pass10_0,pass10_1,pass10_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Stem
def donor0 : List (Nat × Nat) := [(4836493474666926283,224807456239538379), (4836493474131103947,224807455703716043), (4871959319082717387,260273300655329483)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass0_0 : accepted 4836493474666926283 224807456239538379 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass0_1 : accepted 4836493474131103947 224807455703716043 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass0_2 : accepted 4871959319082717387 260273300655329483 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked0 : donor0.all (fun (m,d) => accepted m d) = true := by
  simp only [donor0,List.all_cons,List.all_nil,pass0_0,pass0_1,pass0_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Stem
def donor1 : List (Nat × Nat) := [(14079546784190842059,225198879731107019), (14081798566824658123,225198879731107019), (10638799968620798155,10638799968619749579)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass1_0 : accepted 14079546784190842059 225198879731107019 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass1_1 : accepted 14081798566824658123 225198879731107019 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass1_2 : accepted 10638799968620798155 10638799968619749579 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked1 : donor1.all (fun (m,d) => accepted m d) = true := by
  simp only [donor1,List.all_cons,List.all_nil,pass1_0,pass1_1,pass1_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Stem
def donor2 : List (Nat × Nat) := [(129247816228065419,129197015354888331), (9323346661663363211,99974624808587403), (7501632847057571979,2889946828630184075)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass2_0 : accepted 129247816228065419 129197015354888331 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass2_1 : accepted 9323346661663363211 99974624808587403 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass2_2 : accepted 7501632847057571979 2889946828630184075 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked2 : donor2.all (fun (m,d) => accepted m d) = true := by
  simp only [donor2,List.all_cons,List.all_nil,pass2_0,pass2_1,pass2_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Stem
def donor3 : List (Nat × Nat) := [(7569184779883827339,2957498761456439435), (14089552614883905675,216213962769092747), (14018057970799399051,14018016790652965003)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass3_0 : accepted 7569184779883827339 2957498761456439435 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass3_1 : accepted 14089552614883905675 216213962769092747 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass3_2 : accepted 14018057970799399051 14018016790652965003 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked3 : donor3.all (fun (m,d) => accepted m d) = true := by
  simp only [donor3,List.all_cons,List.all_nil,pass3_0,pass3_1,pass3_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Stem
def donor4 : List (Nat × Nat) := [(14018065667380793483,14018016790652965003), (14024498909914910859,14024217434938200203), (14024506606496305291,14024225131519594635)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass4_0 : accepted 14018065667380793483 14018016790652965003 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass4_1 : accepted 14024498909914910859 14024217434938200203 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass4_2 : accepted 14024506606496305291 14024225131519594635 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked4 : donor4.all (fun (m,d) => accepted m d) = true := by
  simp only [donor4,List.all_cons,List.all_nil,pass4_0,pass4_1,pass4_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Stem
def donor5 : List (Nat × Nat) := [(7569184779348005003,2957498760920617099), (15177428111102103691,15177146636125393035), (15177420414520709259,15177138939543998603)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass5_0 : accepted 7569184779348005003 2957498760920617099 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass5_1 : accepted 15177428111102103691 15177146636125393035 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass5_2 : accepted 15177420414520709259 15177138939543998603 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked5 : donor5.all (fun (m,d) => accepted m d) = true := by
  simp only [donor5,List.all_cons,List.all_nil,pass5_0,pass5_1,pass5_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Stem
def donor6 : List (Nat × Nat) := [(15170979475405197451,15170938295258763403), (15170987171986591883,15170938295258763403), (1282169320298041483,1282118519424864395)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass6_0 : accepted 15170979475405197451 15170938295258763403 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass6_1 : accepted 15170987171986591883 15170938295258763403 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass6_2 : accepted 1282169320298041483 1282118519424864395 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked6 : donor6.all (fun (m,d) => accepted m d) = true := by
  simp only [donor6,List.all_cons,List.all_nil,pass6_0,pass6_1,pass6_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Stem
def donor7 : List (Nat × Nat) := [(10476268165733339275,1252896128878563467), (7504997352639349899,2893311334211961995), (7576474541976765579,2964788523549377675)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass7_0 : accepted 10476268165733339275 1252896128878563467 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass7_1 : accepted 7504997352639349899 2893311334211961995 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass7_2 : accepted 7576474541976765579 2964788523549377675 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked7 : donor7.all (fun (m,d) => accepted m d) = true := by
  simp only [donor7,List.all_cons,List.all_nil,pass7_0,pass7_1,pass7_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Stem
def donor8 : List (Nat × Nat) := [(14422560464789619851,14422560464785425547), (14422560465024500875,14422560465020306571), (11640410255324923019,11640409757108716683)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass8_0 : accepted 14422560464789619851 14422560464785425547 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass8_1 : accepted 14422560465024500875 14422560465020306571 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass8_2 : accepted 11640410255324923019 11640409757108716683 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked8 : donor8.all (fun (m,d) => accepted m d) = true := by
  simp only [donor8,List.all_cons,List.all_nil,pass8_0,pass8_1,pass8_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Stem
def donor9 : List (Nat × Nat) := [(11640410255591261323,11640409757375054987), (15177428111102095499,15177146636125384843), (15177420414520701067,15177138939543990411)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass9_0 : accepted 11640410255591261323 11640409757375054987 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass9_1 : accepted 15177428111102095499 15177146636125384843 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem pass9_2 : accepted 15177420414520701067 15177138939543990411 = true := by decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked9 : donor9.all (fun (m,d) => accepted m d) = true := by
  simp only [donor9,List.all_cons,List.all_nil,pass9_0,pass9_1,pass9_2,Bool.and_self]
end C3Low
end
section
namespace C3Low
open C3Affine (valid useValid)
open C3Stem C3Rows SnakeCross3PortColor SnakePairPacking
def extra := donor0 ++ donor1 ++ donor2 ++ donor3 ++ donor4 ++ donor5 ++
  donor6 ++ donor7 ++ donor8 ++ donor9 ++ donor10
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem extra_checked : extra.all (fun (m,d) => accepted m d) = true := by
  simp only [extra,List.all_append,checked0,checked1,checked2,checked3,checked4,
    checked5,checked6,checked7,checked8,checked9,checked10,Bool.and_self]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem additional {m x y z s : Nat} (hm : m ∈ extra.map Prod.fst) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  obtain ⟨⟨a,d⟩,h,rfl⟩ := List.mem_map.mp hm
  exact applyCheck (d:=d) (List.all_eq_true.mp extra_checked (a,d) h) mark
def donors := extra.map Prod.fst
def available := donors ++ sources
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem manifest : available.length = 66 ∧ available.Nodup ∧ sources.length = 33 := by
  decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem donor_excluded {s : Nat} : ∀ m ∈ donors, ∀ x y z, Marked 25 s m x y z →
    LightExcluded 0 23 m x y z := by
  intro m hm x y z mark
  exact additional hm mark
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem references : images.all (fun e => donors.contains e.2.1) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem transferred {m x y z s : Nat} (hm : m ∈ sources) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  obtain ⟨⟨a,d,b,ps⟩,h,rfl⟩ := List.mem_map.mp hm
  have good : valid donors (a,d,b,ps) = true :=
    Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp references _ h,List.all_eq_true.mp certified _ h⟩
  exact useValid good donor_excluded mark
set_option maxHeartbeats 600000000 in
theorem covered {m x y z s : Nat} (hm : m ∈ available) (mark : Marked 25 s m x y z) :
    LightExcluded 0 23 m x y z := by
  rcases List.mem_append.mp hm with h|h
  · exact donor_excluded _ h _ _ _ mark
  · exact transferred h mark
end C3Low
end
section
namespace C3Rank12
open SFE SPL SPP SFS
  SnakeForestCert C3Rows C3Stem
abbrev Node := State × Nat
def front : Nat → Node → List Node
| 0,v => [v]
| k+1,v => (next l6 v.1).flatMap fun t => front k (t,xS l6 t.x v.2)
def below (v : Node) := eM l6 12 25 6 v.1 v.2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_front (k : Nat) (v : Node) {m : Nat}
    (mem : m ∈ eM l6 12 25 (6+k) v.1 v.2) :
    ∃ w ∈ front k v, m ∈ below w := by
  induction k generalizing v with
  | zero => exact ⟨v,List.mem_cons_self,mem⟩
  | succ k ih =>
    rw [Nat.add_succ,eM] at mem
    split at mem
    · obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp mem
      obtain ⟨w,hw,hit⟩ := ih (t,xS l6 t.x v.2) child
      exact ⟨w,List.mem_flatMap.mpr ⟨t,ht,hw⟩,hit⟩
    · simp at mem
def stems := front 7 (starting l6,startAvailable l6)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem from_root {m : Nat} (h : m ∈ masks 25 12) : ∃ w ∈ stems, m ∈ below w :=
  split_front 7 (starting l6,startAvailable l6) h
end C3Rank12
end
section
namespace C3Low
open SFE SFS SPP SPL SnakeForestCert SnakeForestJointBudget
def collect : Nat → State → Nat → List Nat
| 0,s,av => eM l6 0 25 0 s av
| k+1,s,av =>
  let front := if k+1 ≤ 8 then eM l6 (k+1) 25 0 s av else []
  if jointBudget l6 25 (s.selected ||| s.free) then
    front ++ (next l6 s).flatMap (fun t => collect k t (xS l6 t.x av))
  else front
open C3Rank12 C3Rows
set_option maxHeartbeats 600000000 in
theorem collects {r n : Nat} (hr : r ≤ 8) (s : State) (a m : Nat)
    (h : m ∈ eM l6 r 25 n s a) : m ∈ collect (r+n) s a := by
  induction n generalizing s a with
  | zero =>
    rw [Nat.add_zero]
    cases r with
    | zero => exact h
    | succ r =>
      rw [collect,if_pos hr]
      split
      · exact List.mem_append_left _ h
      · exact h
  | succ n ih =>
    rw [eM] at h
    split at h
    · rename_i ok
      have budget := (Bool.and_eq_true_iff.mp ok).2
      obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp h
      rw [Nat.add_succ,collect,if_pos budget]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,ih t _ hm⟩)
    · simp at h
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem descend {r n : Nat} (hr : r ≤ 8) (v : C3Rank12.Node) (m : Nat) (k : Nat)
    (h : m ∈ eM l6 r 25 (n+k) v.1 v.2) :
    ∃ w ∈ front k v, m ∈ collect (r+n) w.1 w.2 := by
  induction k generalizing v with
  | zero => exact ⟨v,List.mem_cons_self,collects hr _ _ _ h⟩
  | succ k ih =>
    rw [Nat.add_succ,eM] at h
    split at h
    · obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp h
      obtain ⟨w,hw,hit⟩ := ih (t,xS l6 t.x v.2) child
      exact ⟨w,List.mem_flatMap.mpr ⟨t,ht,hw⟩,hit⟩
    · simp at h
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem low_front {r m : Nat} (hr : r ≤ 8) (h : m ∈ masks 25 r) :
    ∃ w ∈ stems, m ∈ collect 18 w.1 w.2 := by
  unfold masks at h
  rw [show 25-r=18-r+7 by omega] at h
  have u := descend (n:=18-r) hr (starting l6,startAvailable l6) m 7 h
  rw [show r+(18-r)=18 by omega] at u
  exact u
set_option maxHeartbeats 600000000 in
theorem children {s : State} {a : Nat} {l : List Nat}
    (kids : ∀ t ∈ next l6 s,
      (collect 17 t (xS l6 t.x a)).all l.contains = true) :
    (collect 18 s a).all l.contains = true := by
  apply List.all_eq_true.mpr
  intro m mem
  rw [collect,if_neg (by decide : ¬ 17+1 ≤ 8)] at mem
  split at mem
  · rw [List.nil_append] at mem
    obtain ⟨t,h,u⟩ := List.mem_flatMap.mp mem
    exact List.all_eq_true.mp (kids t h) m u
  · simp at mem
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r00 : State × Nat := (⟨13,18446655239545421824,28875,4⟩,18446620054636462080)
def l00 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f00_0 :
    (collect 17 ⟨29,18446620054636462080,536899787,5⟩
      (xS l6 29 r00.2)).all l00.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c00 :
    (collect 18 r00.1 r00.2).all l00.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r00.1 = [⟨29,18446620054636462080,536899787,5⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact f00_0
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r01 : State × Nat := (⟨28,18446655239545421824,268456139,5⟩,17293733734383878144)
def l01 : List Nat := [4836493474666926283,4836493474131103947,4871959319082717387]
open SFS
set_option maxHeartbeats 600000000 in
theorem f01_0 :
    (collect 17 ⟨29,17293733734383878144,805327051,5⟩
      (xS l6 29 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_1 :
    (collect 17 ⟨24,17293733734383878144,285233355,5⟩
      (xS l6 24 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_2 :
    (collect 17 ⟨20,17293733734383878144,269504715,5⟩
      (xS l6 20 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_3 :
    (collect 17 ⟨60,17293733734383878144,1152921504875303115,6⟩
      (xS l6 60 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c01 :
    (collect 18 r01.1 r01.2).all l01.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r01.1 = [⟨29,17293733734383878144,805327051,5⟩,⟨24,17293733734383878144,285233355,5⟩,⟨20,17293733734383878144,269504715,5⟩,⟨60,17293733734383878144,1152921504875303115,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f01_0
  · exact f01_1
  · exact f01_2
  · exact f01_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r02 : State × Nat := (⟨26,18446668433886289920,67126475,5⟩,18158438057583321088)
def l02 : List Nat := [14079546784190842059,14081798566824658123]
open SFS
set_option maxHeartbeats 600000000 in
theorem f02_0 :
    (collect 17 ⟨27,18158438057583321088,201344203,5⟩
      (xS l6 27 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_1 :
    (collect 17 ⟨24,18158438057583321088,83903691,5⟩
      (xS l6 24 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_2 :
    (collect 17 ⟨18,18158438057583321088,67388619,5⟩
      (xS l6 18 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_3 :
    (collect 17 ⟨58,18158438057583321088,288230376218838219,6⟩
      (xS l6 58 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c02 :
    (collect 18 r02.1 r02.2).all l02.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r02.1 = [⟨27,18158438057583321088,201344203,5⟩,⟨24,18158438057583321088,83903691,5⟩,⟨18,18158438057583321088,67388619,5⟩,⟨58,18158438057583321088,288230376218838219,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f02_0
  · exact f02_1
  · exact f02_2
  · exact f02_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r03 : State × Nat := (⟨31,13834986811089494016,3221242059,5⟩,4611614773563629568)
def l03 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f03_0 :
    (collect 17 ⟨29,4611614773563629568,3758112971,5⟩
      (xS l6 29 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f03_1 :
    (collect 17 ⟨27,4611614773563629568,3355459787,5⟩
      (xS l6 27 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f03_2 :
    (collect 17 ⟨63,4611614773563629568,9223372040076017867,6⟩
      (xS l6 63 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c03 :
    (collect 18 r03.1 r03.2).all l03.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r03.1 = [⟨29,4611614773563629568,3758112971,5⟩,⟨27,4611614773563629568,3355459787,5⟩,⟨63,4611614773563629568,9223372040076017867,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f03_0
  · exact f03_1
  · exact f03_2
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r04 : State × Nat := (⟨28,13834986811089494016,1342193867,5⟩,12682065305927950336)
def l04 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f04_0 :
    (collect 17 ⟨29,12682065305927950336,1879064779,5⟩
      (xS l6 29 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_1 :
    (collect 17 ⟨24,12682065305927950336,1358971083,5⟩
      (xS l6 24 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_2 :
    (collect 17 ⟨20,12682065305927950336,1343242443,5⟩
      (xS l6 20 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_3 :
    (collect 17 ⟨60,12682065305927950336,1152921505949040843,6⟩
      (xS l6 60 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c04 :
    (collect 18 r04.1 r04.2).all l04.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r04.1 = [⟨29,12682065305927950336,1879064779,5⟩,⟨24,12682065305927950336,1358971083,5⟩,⟨20,12682065305927950336,1343242443,5⟩,⟨60,12682065305927950336,1152921505949040843,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f04_0
  · exact f04_1
  · exact f04_2
  · exact f04_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r05 : State × Nat := (⟨26,13834986811089494016,1140867275,5⟩,13546756434786525184)
def l05 : List Nat := [10638799968620798155]
open SFS
set_option maxHeartbeats 600000000 in
theorem f05_0 :
    (collect 17 ⟨27,13546756434786525184,1275085003,5⟩
      (xS l6 27 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_1 :
    (collect 17 ⟨24,13546756434786525184,1157644491,5⟩
      (xS l6 24 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_2 :
    (collect 17 ⟨18,13546756434786525184,1141129419,5⟩
      (xS l6 18 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_3 :
    (collect 17 ⟨58,13546756434786525184,288230377292579019,6⟩
      (xS l6 58 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c05 :
    (collect 18 r05.1 r05.2).all l05.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r05.1 = [⟨27,13546756434786525184,1275085003,5⟩,⟨24,13546756434786525184,1157644491,5⟩,⟨18,13546756434786525184,1141129419,5⟩,⟨58,13546756434786525184,288230377292579019,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f05_0
  · exact f05_1
  · exact f05_2
  · exact f05_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r06 : State × Nat := (⟨62,13834986811089494016,4611686019501146315,6⟩,3152448494966677504)
def l06 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f06_0 :
    (collect 17 ⟨63,3152448494966677504,13835058056355922123,6⟩
      (xS l6 63 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_1 :
    (collect 17 ⟨60,3152448494966677504,5764607524107993291,6⟩
      (xS l6 60 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_2 :
    (collect 17 ⟨58,3152448494966677504,4899916395652858059,6⟩
      (xS l6 58 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_3 :
    (collect 17 ⟨54,3152448494966677504,4629700418010628299,6⟩
      (xS l6 54 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c06 :
    (collect 18 r06.1 r06.2).all l06.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r06.1 = [⟨63,3152448494966677504,13835058056355922123,6⟩,⟨60,3152448494966677504,5764607524107993291,6⟩,⟨58,3152448494966677504,4899916395652858059,6⟩,⟨54,3152448494966677504,4629700418010628299,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f06_0
  · exact f06_1
  · exact f06_2
  · exact f06_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r07 : State × Nat := (⟨28,18446514774791684096,268488843,5⟩,17293593269630140416)
def l07 : List Nat := [129247816228065419,9323346661663363211,7501632847057571979,7569184779883827339,14089552614883905675,14018057970799399051,14018065667380793483,14024498909914910859,14024506606496305291,7569184779348005003,15177428111102103691,15177420414520709259,15170979475405197451,15170987171986591883,1282169320298041483,10476268165733339275]
open SFS
set_option maxHeartbeats 600000000 in
theorem f07_0 :
    (collect 17 ⟨29,17293593269630140416,805359755,5⟩
      (xS l6 29 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_1 :
    (collect 17 ⟨24,17293593269630140416,285266059,5⟩
      (xS l6 24 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_2 :
    (collect 17 ⟨20,17293593269630140416,269537419,5⟩
      (xS l6 20 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_3 :
    (collect 17 ⟨60,17293593269630140416,1152921504875335819,6⟩
      (xS l6 60 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c07 :
    (collect 18 r07.1 r07.2).all l07.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r07.1 = [⟨29,17293593269630140416,805359755,5⟩,⟨24,17293593269630140416,285266059,5⟩,⟨20,17293593269630140416,269537419,5⟩,⟨60,17293593269630140416,1152921504875335819,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f07_0
  · exact f07_1
  · exact f07_2
  · exact f07_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r08 : State × Nat := (⟨26,18446527969132544000,67159179,5⟩,18158297592829575168)
def l08 : List Nat := [7504997352639349899,7576474541976765579,14422560464789619851,14422526379929158795,15575446785024377995,14422560465024500875,14422526380164039819,15099490328999150731,11640410255324923019,11640410255591261323]
open SFS
set_option maxHeartbeats 600000000 in
theorem f08_0 :
    (collect 17 ⟨27,18158297592829575168,201376907,5⟩
      (xS l6 27 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_1 :
    (collect 17 ⟨24,18158297592829575168,83936395,5⟩
      (xS l6 24 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_2 :
    (collect 17 ⟨18,18158297592829575168,67421323,5⟩
      (xS l6 18 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_3 :
    (collect 17 ⟨58,18158297592829575168,288230376218870923,6⟩
      (xS l6 58 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c08 :
    (collect 18 r08.1 r08.2).all l08.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r08.1 = [⟨27,18158297592829575168,201376907,5⟩,⟨24,18158297592829575168,83936395,5⟩,⟨18,18158297592829575168,67421323,5⟩,⟨58,18158297592829575168,288230376218870923,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f08_0
  · exact f08_1
  · exact f08_2
  · exact f08_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r09 : State × Nat := (⟨28,13834846348479037440,1342226571,5⟩,12681924843317493760)
def l09 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f09_0 :
    (collect 17 ⟨29,12681924843317493760,1879097483,5⟩
      (xS l6 29 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_1 :
    (collect 17 ⟨24,12681924843317493760,1359003787,5⟩
      (xS l6 24 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_2 :
    (collect 17 ⟨20,12681924843317493760,1343275147,5⟩
      (xS l6 20 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_3 :
    (collect 17 ⟨60,12681924843317493760,1152921505949073547,6⟩
      (xS l6 60 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c09 :
    (collect 18 r09.1 r09.2).all l09.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r09.1 = [⟨29,12681924843317493760,1879097483,5⟩,⟨24,12681924843317493760,1359003787,5⟩,⟨20,12681924843317493760,1343275147,5⟩,⟨60,12681924843317493760,1152921505949073547,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f09_0
  · exact f09_1
  · exact f09_2
  · exact f09_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r10 : State × Nat := (⟨26,13834846348479037440,1140899979,5⟩,13546615972176068608)
def l10 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f10_0 :
    (collect 17 ⟨27,13546615972176068608,1275117707,5⟩
      (xS l6 27 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_1 :
    (collect 17 ⟨24,13546615972176068608,1157677195,5⟩
      (xS l6 24 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_2 :
    (collect 17 ⟨18,13546615972176068608,1141162123,5⟩
      (xS l6 18 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_3 :
    (collect 17 ⟨58,13546615972176068608,288230377292611723,6⟩
      (xS l6 58 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c10 :
    (collect 18 r10.1 r10.2).all l10.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r10.1 = [⟨27,13546615972176068608,1275117707,5⟩,⟨24,13546615972176068608,1157677195,5⟩,⟨18,13546615972176068608,1141162123,5⟩,⟨58,13546615972176068608,288230377292611723,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f10_0
  · exact f10_1
  · exact f10_2
  · exact f10_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r11 : State × Nat := (⟨22,13834846348479037440,1077985419,5⟩,13816831949968244736)
def l11 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f11_0 :
    (collect 17 ⟨20,13816831949968244736,1079033995,5⟩
      (xS l6 20 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f11_1 :
    (collect 17 ⟨18,13816831949968244736,1078247563,5⟩
      (xS l6 18 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f11_2 :
    (collect 17 ⟨54,13816831949968244736,18014399587467403,6⟩
      (xS l6 54 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c11 :
    (collect 18 r11.1 r11.2).all l11.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r11.1 = [⟨20,13816831949968244736,1079033995,5⟩,⟨18,13816831949968244736,1078247563,5⟩,⟨54,13816831949968244736,18014399587467403,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f11_0
  · exact f11_1
  · exact f11_2
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r12 : State × Nat := (⟨62,13834846348479037440,4611686019501179019,6⟩,3152308032356220928)
def l12 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f12_0 :
    (collect 17 ⟨63,3152308032356220928,13835058056355954827,6⟩
      (xS l6 63 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_1 :
    (collect 17 ⟨60,3152308032356220928,5764607524108025995,6⟩
      (xS l6 60 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_2 :
    (collect 17 ⟨58,3152308032356220928,4899916395652890763,6⟩
      (xS l6 58 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_3 :
    (collect 17 ⟨54,3152308032356220928,4629700418010661003,6⟩
      (xS l6 54 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c12 :
    (collect 18 r12.1 r12.2).all l12.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r12.1 = [⟨63,3152308032356220928,13835058056355954827,6⟩,⟨60,3152308032356220928,5764607524108025995,6⟩,⟨58,3152308032356220928,4899916395652890763,6⟩,⟨54,3152308032356220928,4629700418010661003,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f12_0
  · exact f12_1
  · exact f12_2
  · exact f12_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r13 : State × Nat := (⟨28,18446549959700644864,268480651,5⟩,17293628454002230272)
def l13 : List Nat := [13953641776413717643,16223455988608447627,14494073920542781579,14024498909914902667,14024506606496297099,5306730680776175755,7576544892970905739,15177428111102095499,15177420414520701067]
open SFS
set_option maxHeartbeats 600000000 in
theorem f13_0 :
    (collect 17 ⟨30,17293628454002230272,1342222475,5⟩
      (xS l6 30 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_1 :
    (collect 17 ⟨24,17293628454002230272,285257867,5⟩
      (xS l6 24 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_2 :
    (collect 17 ⟨20,17293628454002230272,269529227,5⟩
      (xS l6 20 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_3 :
    (collect 17 ⟨60,17293628454002230272,1152921504875327627,6⟩
      (xS l6 60 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c13 :
    (collect 18 r13.1 r13.2).all l13.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r13.1 = [⟨30,17293628454002230272,1342222475,5⟩,⟨24,17293628454002230272,285257867,5⟩,⟨20,17293628454002230272,269529227,5⟩,⟨60,17293628454002230272,1152921504875327627,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f13_0
  · exact f13_1
  · exact f13_2
  · exact f13_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r14 : State × Nat := (⟨28,16140724542637343744,805347467,5⟩,14987803036938929152)
def l14 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f14_0 :
    (collect 17 ⟨30,14987803036938929152,1879089291,5⟩
      (xS l6 30 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_1 :
    (collect 17 ⟨24,14987803036938929152,822124683,5⟩
      (xS l6 24 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_2 :
    (collect 17 ⟨20,14987803036938929152,806396043,5⟩
      (xS l6 20 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_3 :
    (collect 17 ⟨60,14987803036938929152,1152921505412194443,6⟩
      (xS l6 60 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c14 :
    (collect 18 r14.1 r14.2).all l14.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r14.1 = [⟨30,14987803036938929152,1879089291,5⟩,⟨24,14987803036938929152,822124683,5⟩,⟨20,14987803036938929152,806396043,5⟩,⟨60,14987803036938929152,1152921505412194443,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f14_0
  · exact f14_1
  · exact f14_2
  · exact f14_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r15 : State × Nat := (⟨25,16140724542637343744,570466443,5⟩,15996609354410492928)
def l15 : List Nat := [9841873047476281483,14498858806388499595,14498295993874031755,14494285045248074891,14498788507436491915,5277175757906420875,6459300360183129227,6423834513117586571,5306730682117301387]
open SFS
set_option maxHeartbeats 600000000 in
theorem f15_0 :
    (collect 17 ⟨24,15996609354410492928,587243659,5⟩
      (xS l6 24 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f15_1 :
    (collect 17 ⟨27,15996609354410492928,704684171,5⟩
      (xS l6 27 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f15_2 :
    (collect 17 ⟨57,15996609354410492928,144115188646322315,6⟩
      (xS l6 57 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c15 :
    (collect 18 r15.1 r15.2).all l15.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r15.1 = [⟨24,15996609354410492928,587243659,5⟩,⟨27,15996609354410492928,704684171,5⟩,⟨57,15996609354410492928,144115188646322315,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f15_0
  · exact f15_1
  · exact f15_2
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r16 : State × Nat := (⟨21,16140724542637343744,539009163,5⟩,16131717343381554176)
def l16 : List Nat := [15098896592720404619,13946256563090268299,13946274017837359243]
open SFS
set_option maxHeartbeats 600000000 in
theorem f16_0 :
    (collect 17 ⟨20,16131717343381554176,540057739,5⟩
      (xS l6 20 r16.2)).all l16.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f16_1 :
    (collect 17 ⟨53,16131717343381554176,9007199793750155,6⟩
      (xS l6 53 r16.2)).all l16.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c16 :
    (collect 18 r16.1 r16.2).all l16.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r16.1 = [⟨20,16131717343381554176,540057739,5⟩,⟨53,16131717343381554176,9007199793750155,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f16_0
  · exact f16_1
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r17 : State × Nat := (⟨61,16140724542637343744,2305843009750605963,6⟩,5611308613845124096)
def l17 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f17_0 :
    (collect 17 ⟨60,5611308613845124096,3458764514357452939,6⟩
      (xS l6 60 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_1 :
    (collect 17 ⟨63,5611308613845124096,11529215046605381771,6⟩
      (xS l6 63 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_2 :
    (collect 17 ⟨57,5611308613845124096,2449958197826461835,6⟩
      (xS l6 57 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_3 :
    (collect 17 ⟨53,5611308613845124096,2314850209005346955,6⟩
      (xS l6 53 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c17 :
    (collect 18 r17.1 r17.2).all l17.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r17.1 = [⟨60,5611308613845124096,3458764514357452939,6⟩,⟨63,5611308613845124096,11529215046605381771,6⟩,⟨57,5611308613845124096,2449958197826461835,6⟩,⟨53,5611308613845124096,2314850209005346955,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f17_0
  · exact f17_1
  · exact f17_2
  · exact f17_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r18 : State × Nat := (⟨28,4611544679697355776,3489693835,5⟩,3458623175072678912)
def l18 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f18_0 :
    (collect 17 ⟨24,3458623175072678912,3506471051,5⟩
      (xS l6 24 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_1 :
    (collect 17 ⟨20,3458623175072678912,3490742411,5⟩
      (xS l6 20 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_2 :
    (collect 17 ⟨12,3458623175072678912,3489697931,5⟩
      (xS l6 12 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_3 :
    (collect 17 ⟨60,3458623175072678912,1152921508096540811,6⟩
      (xS l6 60 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c18 :
    (collect 18 r18.1 r18.2).all l18.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r18.1 = [⟨24,3458623175072678912,3506471051,5⟩,⟨20,3458623175072678912,3490742411,5⟩,⟨12,3458623175072678912,3489697931,5⟩,⟨60,3458623175072678912,1152921508096540811,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f18_0
  · exact f18_1
  · exact f18_2
  · exact f18_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r19 : State × Nat := (⟨26,4611544679697355776,3288367243,5⟩,4323314303528603648)
def l19 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f19_0 :
    (collect 17 ⟨24,4323314303528603648,3305144459,5⟩
      (xS l6 24 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_1 :
    (collect 17 ⟨18,4323314303528603648,3288629387,5⟩
      (xS l6 18 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_2 :
    (collect 17 ⟨10,4323314303528603648,3288368267,5⟩
      (xS l6 10 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_3 :
    (collect 17 ⟨58,4323314303528603648,288230379440078987,6⟩
      (xS l6 58 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c19 :
    (collect 18 r19.1 r19.2).all l19.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r19.1 = [⟨24,4323314303528603648,3305144459,5⟩,⟨18,4323314303528603648,3288629387,5⟩,⟨10,4323314303528603648,3288368267,5⟩,⟨58,4323314303528603648,288230379440078987,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f19_0
  · exact f19_1
  · exact f19_2
  · exact f19_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r20 : State × Nat := (⟨22,4611544679697355776,3225452683,5⟩,4593530281186563072)
def l20 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f20_0 :
    (collect 17 ⟨20,4593530281186563072,3226501259,5⟩
      (xS l6 20 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f20_1 :
    (collect 17 ⟨18,4593530281186563072,3225714827,5⟩
      (xS l6 18 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f20_2 :
    (collect 17 ⟨54,4593530281186563072,18014401734934667,6⟩
      (xS l6 54 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c20 :
    (collect 18 r20.1 r20.2).all l20.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r20.1 = [⟨20,4593530281186563072,3226501259,5⟩,⟨18,4593530281186563072,3225714827,5⟩,⟨54,4593530281186563072,18014401734934667,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f20_0
  · exact f20_1
  · exact f20_2
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r21 : State × Nat := (⟨62,4611544679697355776,4611686021648646283,6⟩,3152308031685137408)
def l21 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f21_0 :
    (collect 17 ⟨60,3152308031685137408,5764607526255493259,6⟩
      (xS l6 60 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_1 :
    (collect 17 ⟨58,3152308031685137408,4899916397800358027,6⟩
      (xS l6 58 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_2 :
    (collect 17 ⟨54,3152308031685137408,4629700420158128267,6⟩
      (xS l6 54 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_3 :
    (collect 17 ⟨46,3152308031685137408,4611756390392823947,6⟩
      (xS l6 46 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c21 :
    (collect 18 r21.1 r21.2).all l21.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r21.1 = [⟨60,3152308031685137408,5764607526255493259,6⟩,⟨58,3152308031685137408,4899916397800358027,6⟩,⟨54,3152308031685137408,4629700420158128267,6⟩,⟨46,3152308031685137408,4611756390392823947,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f21_0
  · exact f21_1
  · exact f21_2
  · exact f21_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r22 : State × Nat := (⟨28,6917387688946701312,2952822923,5⟩,5764466184322024448)
def l22 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f22_0 :
    (collect 17 ⟨24,5764466184322024448,2969600139,5⟩
      (xS l6 24 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_1 :
    (collect 17 ⟨20,5764466184322024448,2953871499,5⟩
      (xS l6 20 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_2 :
    (collect 17 ⟨12,5764466184322024448,2952827019,5⟩
      (xS l6 12 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_3 :
    (collect 17 ⟨60,5764466184322024448,1152921507559669899,6⟩
      (xS l6 60 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c22 :
    (collect 18 r22.1 r22.2).all l22.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r22.1 = [⟨24,5764466184322024448,2969600139,5⟩,⟨20,5764466184322024448,2953871499,5⟩,⟨12,5764466184322024448,2952827019,5⟩,⟨60,5764466184322024448,1152921507559669899,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f22_0
  · exact f22_1
  · exact f22_2
  · exact f22_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r23 : State × Nat := (⟨25,6917387688946701312,2717941899,5⟩,6773272500854068224)
def l23 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f23_0 :
    (collect 17 ⟨24,6773272500854068224,2734719115,5⟩
      (xS l6 24 r23.2)).all l23.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f23_1 :
    (collect 17 ⟨57,6773272500854068224,144115190793797771,6⟩
      (xS l6 57 r23.2)).all l23.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c23 :
    (collect 18 r23.1 r23.2).all l23.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r23.1 = [⟨24,6773272500854068224,2734719115,5⟩,⟨57,6773272500854068224,144115190793797771,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f23_0
  · exact f23_1
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r24 : State × Nat := (⟨21,6917387688946701312,2686484619,5⟩,6908380489690911744)
def l24 : List Nat := [6416057651187454091,6451523498252996747,5263417621557317771,5875841200165258379,5875832421252105355,6416264376536564875]
open SFS
set_option maxHeartbeats 600000000 in
theorem f24_0 :
    (collect 17 ⟨20,6908380489690911744,2687533195,5⟩
      (xS l6 20 r24.2)).all l24.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f24_1 :
    (collect 17 ⟨53,6908380489690911744,9007201941225611,6⟩
      (xS l6 53 r24.2)).all l24.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c24 :
    (collect 18 r24.1 r24.2).all l24.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r24.1 = [⟨20,6908380489690911744,2687533195,5⟩,⟨53,6908380489690911744,9007201941225611,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f24_0
  · exact f24_1
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r25 : State × Nat := (⟨61,6917387688946701312,2305843011898081419,6⟩,5611308612637168640)
def l25 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f25_0 :
    (collect 17 ⟨60,5611308612637168640,3458764516504928395,6⟩
      (xS l6 60 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_1 :
    (collect 17 ⟨57,5611308612637168640,2449958199973937291,6⟩
      (xS l6 57 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_2 :
    (collect 17 ⟨53,5611308612637168640,2314850211152822411,6⟩
      (xS l6 53 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_3 :
    (collect 17 ⟨45,5611308612637168640,2305878196270170251,6⟩
      (xS l6 45 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c25 :
    (collect 18 r25.1 r25.2).all l25.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r25.1 = [⟨60,5611308612637168640,3458764516504928395,6⟩,⟨57,5611308612637168640,2449958199973937291,6⟩,⟨53,5611308612637168640,2314850211152822411,6⟩,⟨45,5611308612637168640,2305878196270170251,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f25_0
  · exact f25_1
  · exact f25_2
  · exact f25_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r26 : State × Nat := (⟨26,8646769946060395520,2348843147,5⟩,8358539569891643392)
def l26 : List Nat := [4876587165641905291,4876587303078761611]
open SFS
set_option maxHeartbeats 600000000 in
theorem f26_0 :
    (collect 17 ⟨24,8358539569891643392,2365620363,5⟩
      (xS l6 24 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_1 :
    (collect 17 ⟨18,8358539569891643392,2349105291,5⟩
      (xS l6 18 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_2 :
    (collect 17 ⟨10,8358539569891643392,2348844171,5⟩
      (xS l6 10 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_3 :
    (collect 17 ⟨58,8358539569891643392,288230378500554891,6⟩
      (xS l6 58 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c26 :
    (collect 18 r26.1 r26.2).all l26.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r26.1 = [⟨24,8358539569891643392,2365620363,5⟩,⟨18,8358539569891643392,2349105291,5⟩,⟨10,8358539569891643392,2348844171,5⟩,⟨58,8358539569891643392,288230378500554891,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f26_0
  · exact f26_1
  · exact f26_2
  · exact f26_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r27 : State × Nat := (⟨25,8646769946060395520,2315288715,5⟩,8502654757967762432)
def l27 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f27_0 :
    (collect 17 ⟨24,8502654757967762432,2332065931,5⟩
      (xS l6 24 r27.2)).all l27.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f27_1 :
    (collect 17 ⟨57,8502654757967762432,144115190391144587,6⟩
      (xS l6 57 r27.2)).all l27.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c27 :
    (collect 18 r27.1 r27.2).all l27.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r27.1 = [⟨24,8502654757967762432,2332065931,5⟩,⟨57,8502654757967762432,144115190391144587,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f27_0
  · exact f27_1
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r28 : State × Nat := (⟨59,8646769946060395520,576460754585157771,6⟩,8212163785926120448)
def l28 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f28_0 :
    (collect 17 ⟨58,8212163785926120448,864691130736869515,6⟩
      (xS l6 58 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_1 :
    (collect 17 ⟨57,8212163785926120448,720575942661013643,6⟩
      (xS l6 57 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_2 :
    (collect 17 ⟨51,8212163785926120448,578712554398843019,6⟩
      (xS l6 51 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_3 :
    (collect 17 ⟨43,8212163785926120448,576469550678179979,6⟩
      (xS l6 43 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c28 :
    (collect 18 r28.1 r28.2).all l28.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r28.1 = [⟨58,8212163785926120448,864691130736869515,6⟩,⟨57,8212163785926120448,720575942661013643,6⟩,⟨51,8212163785926120448,578712554398843019,6⟩,⟨43,8212163785926120448,576469550678179979,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f28_0
  · exact f28_1
  · exact f28_2
  · exact f28_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r29 : State × Nat := (⟨62,1693212121501012992,13835058057429680267,6⟩,233975473488794624)
def l29 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f29_0 :
    (collect 17 ⟨60,233975473488794624,14987979562036527243,6⟩
      (xS l6 60 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_1 :
    (collect 17 ⟨58,233975473488794624,14123288433581392011,6⟩
      (xS l6 58 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_2 :
    (collect 17 ⟨54,233975473488794624,13853072455939162251,6⟩
      (xS l6 54 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_3 :
    (collect 17 ⟨46,233975473488794624,13835128426173857931,6⟩
      (xS l6 46 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c29 :
    (collect 18 r29.1 r29.2).all l29.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r29.1 = [⟨60,233975473488794624,14987979562036527243,6⟩,⟨58,233975473488794624,14123288433581392011,6⟩,⟨54,233975473488794624,13853072455939162251,6⟩,⟨46,233975473488794624,13835128426173857931,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f29_0
  · exact f29_1
  · exact f29_2
  · exact f29_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r30 : State × Nat := (⟨61,1693212121501012992,11529215048215986315,6⟩,387133045191480320)
def l30 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f30_0 :
    (collect 17 ⟨60,387133045191480320,12682136552822833291,6⟩
      (xS l6 60 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_1 :
    (collect 17 ⟨57,387133045191480320,11673330236291842187,6⟩
      (xS l6 57 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_2 :
    (collect 17 ⟨53,387133045191480320,11538222247470727307,6⟩
      (xS l6 53 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_3 :
    (collect 17 ⟨45,387133045191480320,11529250232588075147,6⟩
      (xS l6 45 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c30 :
    (collect 18 r30.1 r30.2).all l30.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r30.1 = [⟨60,387133045191480320,12682136552822833291,6⟩,⟨57,387133045191480320,11673330236291842187,6⟩,⟨53,387133045191480320,11538222247470727307,6⟩,⟨45,387133045191480320,11529250232588075147,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f30_0
  · exact f30_1
  · exact f30_2
  · exact f30_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r31 : State × Nat := (⟨59,1693212121501012992,9799832791305715851,6⟩,1258605961366737920)
def l31 : List Nat := [11028020746291283083,11027950394726974603]
open SFS
set_option maxHeartbeats 600000000 in
theorem f31_0 :
    (collect 17 ⟨58,1258605961366737920,10088063167457427595,6⟩
      (xS l6 58 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_1 :
    (collect 17 ⟨57,1258605961366737920,9943947979381571723,6⟩
      (xS l6 57 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_2 :
    (collect 17 ⟨51,1258605961366737920,9802084591119401099,6⟩
      (xS l6 51 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_3 :
    (collect 17 ⟨43,1258605961366737920,9799841587398738059,6⟩
      (xS l6 43 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c31 :
    (collect 18 r31.1 r31.2).all l31.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r31.1 = [⟨58,1258605961366737920,10088063167457427595,6⟩,⟨57,1258605961366737920,9943947979381571723,6⟩,⟨51,1258605961366737920,9802084591119401099,6⟩,⟨43,1258605961366737920,9799841587398738059,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f31_0
  · exact f31_1
  · exact f31_2
  · exact f31_3
end C3Low
end
section
namespace C3Low
open SFE SPL SPP
def r32 : State × Nat := (⟨55,1693212121501012992,9259400836021256331,6⟩,1663938723923104768)
def l32 : List Nat := [10487527218355668107,10487588791006823563,10487518439442515083]
open SFS
set_option maxHeartbeats 600000000 in
theorem f32_0 :
    (collect 17 ⟨54,1663938723923104768,9277415234530738315,6⟩
      (xS l6 54 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f32_1 :
    (collect 17 ⟨53,1663938723923104768,9268408035275997323,6⟩
      (xS l6 53 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f32_2 :
    (collect 17 ⟨51,1663938723923104768,9261652635834941579,6⟩
      (xS l6 51 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c32 :
    (collect 18 r32.1 r32.2).all l32.contains = true := by
  apply children
  intro t ht
  rw [show next l6 r32.1 = [⟨54,1663938723923104768,9277415234530738315,6⟩,⟨53,1663938723923104768,9268408035275997323,6⟩,⟨51,1663938723923104768,9261652635834941579,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f32_0
  · exact f32_1
  · exact f32_2
end C3Low
end
section
namespace C3Low
open C3Rank12 (Node stems)
open C3Rows C3Stem SnakeCross3PortColor
def below (v : Node) := collect 18 v.1 v.2
def table : List (Node × List Nat) := [
  (r00,l00),
  (r01,l01),
  (r02,l02),
  (r03,l03),
  (r04,l04),
  (r05,l05),
  (r06,l06),
  (r07,l07),
  (r08,l08),
  (r09,l09),
  (r10,l10),
  (r11,l11),
  (r12,l12),
  (r13,l13),
  (r14,l14),
  (r15,l15),
  (r16,l16),
  (r17,l17),
  (r18,l18),
  (r19,l19),
  (r20,l20),
  (r21,l21),
  (r22,l22),
  (r23,l23),
  (r24,l24),
  (r25,l25),
  (r26,l26),
  (r27,l27),
  (r28,l28),
  (r29,l29),
  (r30,l30),
  (r31,l31),
  (r32,l32)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem root_list : stems.length = 33 ∧
    stems.all (fun v => (table.map Prod.fst).contains v) = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked : table.all (fun p => (below p.1).all p.2.contains) = true := by
  simp only [table,List.all_cons,List.all_nil,below,Bool.and_self,
    c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem routed : table.all (fun p => p.2.all available.contains) = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem low_covered {r m : Nat} (hr : r ≤ 8) (hm : m ∈ masks 25 r) : m ∈ available := by
  obtain ⟨v,hv,mem⟩ := low_front hr hm
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp root_list.2 v hv)
  obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp hit
  have localMem : m ∈ l := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked (t,l) ht) m mem)
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp routed (t,l) ht) m localMem)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem low_outside {r : Nat} (hr : r ≤ 8) : Outside25 r := by
  intro m hm _ x y z mark _
  exact covered (low_covered hr hm) mark
end C3Low
end
section
namespace C3Rank09
open SFE SPL SPP SFS
  SnakeForestCert C3Rows C3Stem
abbrev Node := State × Nat
def front : Nat → Node → List Node
| 0,v => [v]
| k+1,v => (next l6 v.1).flatMap fun t => front k (t,xS l6 t.x v.2)
def below (v : Node) := eM l6 9 25 9 v.1 v.2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_front (k : Nat) (v : Node) {m : Nat}
    (mem : m ∈ eM l6 9 25 (9+k) v.1 v.2) :
    ∃ w ∈ front k v, m ∈ below w := by
  induction k generalizing v with
  | zero => exact ⟨v,List.mem_cons_self,mem⟩
  | succ k ih =>
    rw [Nat.add_succ,eM] at mem
    split at mem
    · obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp mem
      obtain ⟨w,hw,hit⟩ := ih (t,xS l6 t.x v.2) child
      exact ⟨w,List.mem_flatMap.mpr ⟨t,ht,hw⟩,hit⟩
    · simp at mem
def stems := front 7 (starting l6,startAvailable l6)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem from_root {m : Nat} (h : m ∈ masks 25 9) : ∃ w ∈ stems, m ∈ below w :=
  split_front 7 (starting l6,startAvailable l6) h
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP SFS
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem byChildren {s : State} {a : Nat} {l : List Nat}
    (kids : ∀ t ∈ next l6 s,
      (eM l6 9 25 8 t (xS l6 t.x a)).all l.contains = true) :
    (eM l6 9 25 9 s a).all l.contains = true := by
  apply List.all_eq_true.mpr
  intro m mem
  rw [eM] at mem
  split at mem
  · obtain ⟨t,h,u⟩ := List.mem_flatMap.mp mem
    exact List.all_eq_true.mp (kids t h) m u
  · simp at mem
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r00 : State × Nat := (⟨13,18446655239545421824,28875,4⟩,18446620054636462080)
def l00 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f00_0 :
    (eM l6 9 25 8 ⟨29,18446620054636462080,536899787,5⟩
      (xS l6 29 r00.2)).all l00.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c00 :
    (eM l6 9 25 9 r00.1 r00.2).all l00.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r00.1 = [⟨29,18446620054636462080,536899787,5⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact f00_0
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r01 : State × Nat := (⟨28,18446655239545421824,268456139,5⟩,17293733734383878144)
def l01 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f01_0 :
    (eM l6 9 25 8 ⟨29,17293733734383878144,805327051,5⟩
      (xS l6 29 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_1 :
    (eM l6 9 25 8 ⟨24,17293733734383878144,285233355,5⟩
      (xS l6 24 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_2 :
    (eM l6 9 25 8 ⟨20,17293733734383878144,269504715,5⟩
      (xS l6 20 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_3 :
    (eM l6 9 25 8 ⟨60,17293733734383878144,1152921504875303115,6⟩
      (xS l6 60 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c01 :
    (eM l6 9 25 9 r01.1 r01.2).all l01.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r01.1 = [⟨29,17293733734383878144,805327051,5⟩,⟨24,17293733734383878144,285233355,5⟩,⟨20,17293733734383878144,269504715,5⟩,⟨60,17293733734383878144,1152921504875303115,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f01_0
  · exact f01_1
  · exact f01_2
  · exact f01_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r02 : State × Nat := (⟨26,18446668433886289920,67126475,5⟩,18158438057583321088)
def l02 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f02_0 :
    (eM l6 9 25 8 ⟨27,18158438057583321088,201344203,5⟩
      (xS l6 27 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_1 :
    (eM l6 9 25 8 ⟨24,18158438057583321088,83903691,5⟩
      (xS l6 24 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_2 :
    (eM l6 9 25 8 ⟨18,18158438057583321088,67388619,5⟩
      (xS l6 18 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_3 :
    (eM l6 9 25 8 ⟨58,18158438057583321088,288230376218838219,6⟩
      (xS l6 58 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c02 :
    (eM l6 9 25 9 r02.1 r02.2).all l02.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r02.1 = [⟨27,18158438057583321088,201344203,5⟩,⟨24,18158438057583321088,83903691,5⟩,⟨18,18158438057583321088,67388619,5⟩,⟨58,18158438057583321088,288230376218838219,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f02_0
  · exact f02_1
  · exact f02_2
  · exact f02_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r03 : State × Nat := (⟨31,13834986811089494016,3221242059,5⟩,4611614773563629568)
def l03 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f03_0 :
    (eM l6 9 25 8 ⟨29,4611614773563629568,3758112971,5⟩
      (xS l6 29 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f03_1 :
    (eM l6 9 25 8 ⟨27,4611614773563629568,3355459787,5⟩
      (xS l6 27 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f03_2 :
    (eM l6 9 25 8 ⟨63,4611614773563629568,9223372040076017867,6⟩
      (xS l6 63 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c03 :
    (eM l6 9 25 9 r03.1 r03.2).all l03.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r03.1 = [⟨29,4611614773563629568,3758112971,5⟩,⟨27,4611614773563629568,3355459787,5⟩,⟨63,4611614773563629568,9223372040076017867,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f03_0
  · exact f03_1
  · exact f03_2
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r04 : State × Nat := (⟨28,13834986811089494016,1342193867,5⟩,12682065305927950336)
def l04 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f04_0 :
    (eM l6 9 25 8 ⟨29,12682065305927950336,1879064779,5⟩
      (xS l6 29 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_1 :
    (eM l6 9 25 8 ⟨24,12682065305927950336,1358971083,5⟩
      (xS l6 24 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_2 :
    (eM l6 9 25 8 ⟨20,12682065305927950336,1343242443,5⟩
      (xS l6 20 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_3 :
    (eM l6 9 25 8 ⟨60,12682065305927950336,1152921505949040843,6⟩
      (xS l6 60 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c04 :
    (eM l6 9 25 9 r04.1 r04.2).all l04.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r04.1 = [⟨29,12682065305927950336,1879064779,5⟩,⟨24,12682065305927950336,1358971083,5⟩,⟨20,12682065305927950336,1343242443,5⟩,⟨60,12682065305927950336,1152921505949040843,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f04_0
  · exact f04_1
  · exact f04_2
  · exact f04_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r05 : State × Nat := (⟨26,13834986811089494016,1140867275,5⟩,13546756434786525184)
def l05 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f05_0 :
    (eM l6 9 25 8 ⟨27,13546756434786525184,1275085003,5⟩
      (xS l6 27 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_1 :
    (eM l6 9 25 8 ⟨24,13546756434786525184,1157644491,5⟩
      (xS l6 24 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_2 :
    (eM l6 9 25 8 ⟨18,13546756434786525184,1141129419,5⟩
      (xS l6 18 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_3 :
    (eM l6 9 25 8 ⟨58,13546756434786525184,288230377292579019,6⟩
      (xS l6 58 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c05 :
    (eM l6 9 25 9 r05.1 r05.2).all l05.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r05.1 = [⟨27,13546756434786525184,1275085003,5⟩,⟨24,13546756434786525184,1157644491,5⟩,⟨18,13546756434786525184,1141129419,5⟩,⟨58,13546756434786525184,288230377292579019,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f05_0
  · exact f05_1
  · exact f05_2
  · exact f05_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r06 : State × Nat := (⟨62,13834986811089494016,4611686019501146315,6⟩,3152448494966677504)
def l06 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f06_0 :
    (eM l6 9 25 8 ⟨63,3152448494966677504,13835058056355922123,6⟩
      (xS l6 63 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_1 :
    (eM l6 9 25 8 ⟨60,3152448494966677504,5764607524107993291,6⟩
      (xS l6 60 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_2 :
    (eM l6 9 25 8 ⟨58,3152448494966677504,4899916395652858059,6⟩
      (xS l6 58 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_3 :
    (eM l6 9 25 8 ⟨54,3152448494966677504,4629700418010628299,6⟩
      (xS l6 54 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c06 :
    (eM l6 9 25 9 r06.1 r06.2).all l06.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r06.1 = [⟨63,3152448494966677504,13835058056355922123,6⟩,⟨60,3152448494966677504,5764607524107993291,6⟩,⟨58,3152448494966677504,4899916395652858059,6⟩,⟨54,3152448494966677504,4629700418010628299,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f06_0
  · exact f06_1
  · exact f06_2
  · exact f06_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r07 : State × Nat := (⟨28,18446514774791684096,268488843,5⟩,17293593269630140416)
def l07 : List Nat := [13935032405212844171,14096562001510977675]
open SFS
set_option maxHeartbeats 600000000 in
theorem f07_0 :
    (eM l6 9 25 8 ⟨29,17293593269630140416,805359755,5⟩
      (xS l6 29 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_1 :
    (eM l6 9 25 8 ⟨24,17293593269630140416,285266059,5⟩
      (xS l6 24 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_2 :
    (eM l6 9 25 8 ⟨20,17293593269630140416,269537419,5⟩
      (xS l6 20 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_3 :
    (eM l6 9 25 8 ⟨60,17293593269630140416,1152921504875335819,6⟩
      (xS l6 60 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c07 :
    (eM l6 9 25 9 r07.1 r07.2).all l07.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r07.1 = [⟨29,17293593269630140416,805359755,5⟩,⟨24,17293593269630140416,285266059,5⟩,⟨20,17293593269630140416,269537419,5⟩,⟨60,17293593269630140416,1152921504875335819,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f07_0
  · exact f07_1
  · exact f07_2
  · exact f07_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r08 : State × Nat := (⟨26,18446527969132544000,67159179,5⟩,18158297592829575168)
def l08 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f08_0 :
    (eM l6 9 25 8 ⟨27,18158297592829575168,201376907,5⟩
      (xS l6 27 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_1 :
    (eM l6 9 25 8 ⟨24,18158297592829575168,83936395,5⟩
      (xS l6 24 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_2 :
    (eM l6 9 25 8 ⟨18,18158297592829575168,67421323,5⟩
      (xS l6 18 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_3 :
    (eM l6 9 25 8 ⟨58,18158297592829575168,288230376218870923,6⟩
      (xS l6 58 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c08 :
    (eM l6 9 25 9 r08.1 r08.2).all l08.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r08.1 = [⟨27,18158297592829575168,201376907,5⟩,⟨24,18158297592829575168,83936395,5⟩,⟨18,18158297592829575168,67421323,5⟩,⟨58,18158297592829575168,288230376218870923,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f08_0
  · exact f08_1
  · exact f08_2
  · exact f08_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r09 : State × Nat := (⟨28,13834846348479037440,1342226571,5⟩,12681924843317493760)
def l09 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f09_0 :
    (eM l6 9 25 8 ⟨29,12681924843317493760,1879097483,5⟩
      (xS l6 29 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_1 :
    (eM l6 9 25 8 ⟨24,12681924843317493760,1359003787,5⟩
      (xS l6 24 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_2 :
    (eM l6 9 25 8 ⟨20,12681924843317493760,1343275147,5⟩
      (xS l6 20 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_3 :
    (eM l6 9 25 8 ⟨60,12681924843317493760,1152921505949073547,6⟩
      (xS l6 60 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c09 :
    (eM l6 9 25 9 r09.1 r09.2).all l09.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r09.1 = [⟨29,12681924843317493760,1879097483,5⟩,⟨24,12681924843317493760,1359003787,5⟩,⟨20,12681924843317493760,1343275147,5⟩,⟨60,12681924843317493760,1152921505949073547,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f09_0
  · exact f09_1
  · exact f09_2
  · exact f09_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r10 : State × Nat := (⟨26,13834846348479037440,1140899979,5⟩,13546615972176068608)
def l10 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f10_0 :
    (eM l6 9 25 8 ⟨27,13546615972176068608,1275117707,5⟩
      (xS l6 27 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_1 :
    (eM l6 9 25 8 ⟨24,13546615972176068608,1157677195,5⟩
      (xS l6 24 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_2 :
    (eM l6 9 25 8 ⟨18,13546615972176068608,1141162123,5⟩
      (xS l6 18 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_3 :
    (eM l6 9 25 8 ⟨58,13546615972176068608,288230377292611723,6⟩
      (xS l6 58 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c10 :
    (eM l6 9 25 9 r10.1 r10.2).all l10.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r10.1 = [⟨27,13546615972176068608,1275117707,5⟩,⟨24,13546615972176068608,1157677195,5⟩,⟨18,13546615972176068608,1141162123,5⟩,⟨58,13546615972176068608,288230377292611723,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f10_0
  · exact f10_1
  · exact f10_2
  · exact f10_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r11 : State × Nat := (⟨22,13834846348479037440,1077985419,5⟩,13816831949968244736)
def l11 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f11_0 :
    (eM l6 9 25 8 ⟨20,13816831949968244736,1079033995,5⟩
      (xS l6 20 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f11_1 :
    (eM l6 9 25 8 ⟨18,13816831949968244736,1078247563,5⟩
      (xS l6 18 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f11_2 :
    (eM l6 9 25 8 ⟨54,13816831949968244736,18014399587467403,6⟩
      (xS l6 54 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c11 :
    (eM l6 9 25 9 r11.1 r11.2).all l11.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r11.1 = [⟨20,13816831949968244736,1079033995,5⟩,⟨18,13816831949968244736,1078247563,5⟩,⟨54,13816831949968244736,18014399587467403,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f11_0
  · exact f11_1
  · exact f11_2
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r12 : State × Nat := (⟨62,13834846348479037440,4611686019501179019,6⟩,3152308032356220928)
def l12 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f12_0 :
    (eM l6 9 25 8 ⟨63,3152308032356220928,13835058056355954827,6⟩
      (xS l6 63 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_1 :
    (eM l6 9 25 8 ⟨60,3152308032356220928,5764607524108025995,6⟩
      (xS l6 60 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_2 :
    (eM l6 9 25 8 ⟨58,3152308032356220928,4899916395652890763,6⟩
      (xS l6 58 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_3 :
    (eM l6 9 25 8 ⟨54,3152308032356220928,4629700418010661003,6⟩
      (xS l6 54 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c12 :
    (eM l6 9 25 9 r12.1 r12.2).all l12.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r12.1 = [⟨63,3152308032356220928,13835058056355954827,6⟩,⟨60,3152308032356220928,5764607524108025995,6⟩,⟨58,3152308032356220928,4899916395652890763,6⟩,⟨54,3152308032356220928,4629700418010661003,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f12_0
  · exact f12_1
  · exact f12_2
  · exact f12_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r13 : State × Nat := (⟨28,18446549959700644864,268480651,5⟩,17293628454002230272)
def l13 : List Nat := [13953641827953586315,16223456040148316299,13917613168373575819,14096562001510969483]
open SFS
set_option maxHeartbeats 600000000 in
theorem f13_0 :
    (eM l6 9 25 8 ⟨30,17293628454002230272,1342222475,5⟩
      (xS l6 30 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_1 :
    (eM l6 9 25 8 ⟨24,17293628454002230272,285257867,5⟩
      (xS l6 24 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_2 :
    (eM l6 9 25 8 ⟨20,17293628454002230272,269529227,5⟩
      (xS l6 20 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_3 :
    (eM l6 9 25 8 ⟨60,17293628454002230272,1152921504875327627,6⟩
      (xS l6 60 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c13 :
    (eM l6 9 25 9 r13.1 r13.2).all l13.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r13.1 = [⟨30,17293628454002230272,1342222475,5⟩,⟨24,17293628454002230272,285257867,5⟩,⟨20,17293628454002230272,269529227,5⟩,⟨60,17293628454002230272,1152921504875327627,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f13_0
  · exact f13_1
  · exact f13_2
  · exact f13_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r14 : State × Nat := (⟨28,16140724542637343744,805347467,5⟩,14987803036938929152)
def l14 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f14_0 :
    (eM l6 9 25 8 ⟨30,14987803036938929152,1879089291,5⟩
      (xS l6 30 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_1 :
    (eM l6 9 25 8 ⟨24,14987803036938929152,822124683,5⟩
      (xS l6 24 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_2 :
    (eM l6 9 25 8 ⟨20,14987803036938929152,806396043,5⟩
      (xS l6 20 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_3 :
    (eM l6 9 25 8 ⟨60,14987803036938929152,1152921505412194443,6⟩
      (xS l6 60 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c14 :
    (eM l6 9 25 9 r14.1 r14.2).all l14.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r14.1 = [⟨30,14987803036938929152,1879089291,5⟩,⟨24,14987803036938929152,822124683,5⟩,⟨20,14987803036938929152,806396043,5⟩,⟨60,14987803036938929152,1152921505412194443,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f14_0
  · exact f14_1
  · exact f14_2
  · exact f14_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r15 : State × Nat := (⟨25,16140724542637343744,570466443,5⟩,15996609354410492928)
def l15 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f15_0 :
    (eM l6 9 25 8 ⟨24,15996609354410492928,587243659,5⟩
      (xS l6 24 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f15_1 :
    (eM l6 9 25 8 ⟨27,15996609354410492928,704684171,5⟩
      (xS l6 27 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f15_2 :
    (eM l6 9 25 8 ⟨57,15996609354410492928,144115188646322315,6⟩
      (xS l6 57 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c15 :
    (eM l6 9 25 9 r15.1 r15.2).all l15.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r15.1 = [⟨24,15996609354410492928,587243659,5⟩,⟨27,15996609354410492928,704684171,5⟩,⟨57,15996609354410492928,144115188646322315,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f15_0
  · exact f15_1
  · exact f15_2
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r16 : State × Nat := (⟨21,16140724542637343744,539009163,5⟩,16131717343381554176)
def l16 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f16_0 :
    (eM l6 9 25 8 ⟨20,16131717343381554176,540057739,5⟩
      (xS l6 20 r16.2)).all l16.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f16_1 :
    (eM l6 9 25 8 ⟨53,16131717343381554176,9007199793750155,6⟩
      (xS l6 53 r16.2)).all l16.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c16 :
    (eM l6 9 25 9 r16.1 r16.2).all l16.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r16.1 = [⟨20,16131717343381554176,540057739,5⟩,⟨53,16131717343381554176,9007199793750155,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f16_0
  · exact f16_1
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r17 : State × Nat := (⟨61,16140724542637343744,2305843009750605963,6⟩,5611308613845124096)
def l17 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f17_0 :
    (eM l6 9 25 8 ⟨60,5611308613845124096,3458764514357452939,6⟩
      (xS l6 60 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_1 :
    (eM l6 9 25 8 ⟨63,5611308613845124096,11529215046605381771,6⟩
      (xS l6 63 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_2 :
    (eM l6 9 25 8 ⟨57,5611308613845124096,2449958197826461835,6⟩
      (xS l6 57 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_3 :
    (eM l6 9 25 8 ⟨53,5611308613845124096,2314850209005346955,6⟩
      (xS l6 53 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c17 :
    (eM l6 9 25 9 r17.1 r17.2).all l17.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r17.1 = [⟨60,5611308613845124096,3458764514357452939,6⟩,⟨63,5611308613845124096,11529215046605381771,6⟩,⟨57,5611308613845124096,2449958197826461835,6⟩,⟨53,5611308613845124096,2314850209005346955,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f17_0
  · exact f17_1
  · exact f17_2
  · exact f17_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r18 : State × Nat := (⟨28,4611544679697355776,3489693835,5⟩,3458623175072678912)
def l18 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f18_0 :
    (eM l6 9 25 8 ⟨24,3458623175072678912,3506471051,5⟩
      (xS l6 24 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_1 :
    (eM l6 9 25 8 ⟨20,3458623175072678912,3490742411,5⟩
      (xS l6 20 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_2 :
    (eM l6 9 25 8 ⟨12,3458623175072678912,3489697931,5⟩
      (xS l6 12 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_3 :
    (eM l6 9 25 8 ⟨60,3458623175072678912,1152921508096540811,6⟩
      (xS l6 60 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c18 :
    (eM l6 9 25 9 r18.1 r18.2).all l18.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r18.1 = [⟨24,3458623175072678912,3506471051,5⟩,⟨20,3458623175072678912,3490742411,5⟩,⟨12,3458623175072678912,3489697931,5⟩,⟨60,3458623175072678912,1152921508096540811,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f18_0
  · exact f18_1
  · exact f18_2
  · exact f18_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r19 : State × Nat := (⟨26,4611544679697355776,3288367243,5⟩,4323314303528603648)
def l19 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f19_0 :
    (eM l6 9 25 8 ⟨24,4323314303528603648,3305144459,5⟩
      (xS l6 24 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_1 :
    (eM l6 9 25 8 ⟨18,4323314303528603648,3288629387,5⟩
      (xS l6 18 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_2 :
    (eM l6 9 25 8 ⟨10,4323314303528603648,3288368267,5⟩
      (xS l6 10 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_3 :
    (eM l6 9 25 8 ⟨58,4323314303528603648,288230379440078987,6⟩
      (xS l6 58 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c19 :
    (eM l6 9 25 9 r19.1 r19.2).all l19.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r19.1 = [⟨24,4323314303528603648,3305144459,5⟩,⟨18,4323314303528603648,3288629387,5⟩,⟨10,4323314303528603648,3288368267,5⟩,⟨58,4323314303528603648,288230379440078987,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f19_0
  · exact f19_1
  · exact f19_2
  · exact f19_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r20 : State × Nat := (⟨22,4611544679697355776,3225452683,5⟩,4593530281186563072)
def l20 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f20_0 :
    (eM l6 9 25 8 ⟨20,4593530281186563072,3226501259,5⟩
      (xS l6 20 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f20_1 :
    (eM l6 9 25 8 ⟨18,4593530281186563072,3225714827,5⟩
      (xS l6 18 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f20_2 :
    (eM l6 9 25 8 ⟨54,4593530281186563072,18014401734934667,6⟩
      (xS l6 54 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c20 :
    (eM l6 9 25 9 r20.1 r20.2).all l20.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r20.1 = [⟨20,4593530281186563072,3226501259,5⟩,⟨18,4593530281186563072,3225714827,5⟩,⟨54,4593530281186563072,18014401734934667,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f20_0
  · exact f20_1
  · exact f20_2
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r21 : State × Nat := (⟨62,4611544679697355776,4611686021648646283,6⟩,3152308031685137408)
def l21 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f21_0 :
    (eM l6 9 25 8 ⟨60,3152308031685137408,5764607526255493259,6⟩
      (xS l6 60 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_1 :
    (eM l6 9 25 8 ⟨58,3152308031685137408,4899916397800358027,6⟩
      (xS l6 58 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_2 :
    (eM l6 9 25 8 ⟨54,3152308031685137408,4629700420158128267,6⟩
      (xS l6 54 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_3 :
    (eM l6 9 25 8 ⟨46,3152308031685137408,4611756390392823947,6⟩
      (xS l6 46 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c21 :
    (eM l6 9 25 9 r21.1 r21.2).all l21.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r21.1 = [⟨60,3152308031685137408,5764607526255493259,6⟩,⟨58,3152308031685137408,4899916397800358027,6⟩,⟨54,3152308031685137408,4629700420158128267,6⟩,⟨46,3152308031685137408,4611756390392823947,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f21_0
  · exact f21_1
  · exact f21_2
  · exact f21_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r22 : State × Nat := (⟨28,6917387688946701312,2952822923,5⟩,5764466184322024448)
def l22 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f22_0 :
    (eM l6 9 25 8 ⟨24,5764466184322024448,2969600139,5⟩
      (xS l6 24 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_1 :
    (eM l6 9 25 8 ⟨20,5764466184322024448,2953871499,5⟩
      (xS l6 20 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_2 :
    (eM l6 9 25 8 ⟨12,5764466184322024448,2952827019,5⟩
      (xS l6 12 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_3 :
    (eM l6 9 25 8 ⟨60,5764466184322024448,1152921507559669899,6⟩
      (xS l6 60 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c22 :
    (eM l6 9 25 9 r22.1 r22.2).all l22.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r22.1 = [⟨24,5764466184322024448,2969600139,5⟩,⟨20,5764466184322024448,2953871499,5⟩,⟨12,5764466184322024448,2952827019,5⟩,⟨60,5764466184322024448,1152921507559669899,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f22_0
  · exact f22_1
  · exact f22_2
  · exact f22_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r23 : State × Nat := (⟨25,6917387688946701312,2717941899,5⟩,6773272500854068224)
def l23 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f23_0 :
    (eM l6 9 25 8 ⟨24,6773272500854068224,2734719115,5⟩
      (xS l6 24 r23.2)).all l23.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f23_1 :
    (eM l6 9 25 8 ⟨57,6773272500854068224,144115190793797771,6⟩
      (xS l6 57 r23.2)).all l23.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c23 :
    (eM l6 9 25 9 r23.1 r23.2).all l23.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r23.1 = [⟨24,6773272500854068224,2734719115,5⟩,⟨57,6773272500854068224,144115190793797771,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f23_0
  · exact f23_1
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r24 : State × Nat := (⟨21,6917387688946701312,2686484619,5⟩,6908380489690911744)
def l24 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f24_0 :
    (eM l6 9 25 8 ⟨20,6908380489690911744,2687533195,5⟩
      (xS l6 20 r24.2)).all l24.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f24_1 :
    (eM l6 9 25 8 ⟨53,6908380489690911744,9007201941225611,6⟩
      (xS l6 53 r24.2)).all l24.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c24 :
    (eM l6 9 25 9 r24.1 r24.2).all l24.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r24.1 = [⟨20,6908380489690911744,2687533195,5⟩,⟨53,6908380489690911744,9007201941225611,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f24_0
  · exact f24_1
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r25 : State × Nat := (⟨61,6917387688946701312,2305843011898081419,6⟩,5611308612637168640)
def l25 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f25_0 :
    (eM l6 9 25 8 ⟨60,5611308612637168640,3458764516504928395,6⟩
      (xS l6 60 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_1 :
    (eM l6 9 25 8 ⟨57,5611308612637168640,2449958199973937291,6⟩
      (xS l6 57 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_2 :
    (eM l6 9 25 8 ⟨53,5611308612637168640,2314850211152822411,6⟩
      (xS l6 53 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_3 :
    (eM l6 9 25 8 ⟨45,5611308612637168640,2305878196270170251,6⟩
      (xS l6 45 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c25 :
    (eM l6 9 25 9 r25.1 r25.2).all l25.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r25.1 = [⟨60,5611308612637168640,3458764516504928395,6⟩,⟨57,5611308612637168640,2449958199973937291,6⟩,⟨53,5611308612637168640,2314850211152822411,6⟩,⟨45,5611308612637168640,2305878196270170251,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f25_0
  · exact f25_1
  · exact f25_2
  · exact f25_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r26 : State × Nat := (⟨26,8646769946060395520,2348843147,5⟩,8358539569891643392)
def l26 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f26_0 :
    (eM l6 9 25 8 ⟨24,8358539569891643392,2365620363,5⟩
      (xS l6 24 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_1 :
    (eM l6 9 25 8 ⟨18,8358539569891643392,2349105291,5⟩
      (xS l6 18 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_2 :
    (eM l6 9 25 8 ⟨10,8358539569891643392,2348844171,5⟩
      (xS l6 10 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_3 :
    (eM l6 9 25 8 ⟨58,8358539569891643392,288230378500554891,6⟩
      (xS l6 58 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c26 :
    (eM l6 9 25 9 r26.1 r26.2).all l26.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r26.1 = [⟨24,8358539569891643392,2365620363,5⟩,⟨18,8358539569891643392,2349105291,5⟩,⟨10,8358539569891643392,2348844171,5⟩,⟨58,8358539569891643392,288230378500554891,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f26_0
  · exact f26_1
  · exact f26_2
  · exact f26_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r27 : State × Nat := (⟨25,8646769946060395520,2315288715,5⟩,8502654757967762432)
def l27 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f27_0 :
    (eM l6 9 25 8 ⟨24,8502654757967762432,2332065931,5⟩
      (xS l6 24 r27.2)).all l27.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f27_1 :
    (eM l6 9 25 8 ⟨57,8502654757967762432,144115190391144587,6⟩
      (xS l6 57 r27.2)).all l27.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c27 :
    (eM l6 9 25 9 r27.1 r27.2).all l27.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r27.1 = [⟨24,8502654757967762432,2332065931,5⟩,⟨57,8502654757967762432,144115190391144587,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f27_0
  · exact f27_1
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r28 : State × Nat := (⟨59,8646769946060395520,576460754585157771,6⟩,8212163785926120448)
def l28 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f28_0 :
    (eM l6 9 25 8 ⟨58,8212163785926120448,864691130736869515,6⟩
      (xS l6 58 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_1 :
    (eM l6 9 25 8 ⟨57,8212163785926120448,720575942661013643,6⟩
      (xS l6 57 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_2 :
    (eM l6 9 25 8 ⟨51,8212163785926120448,578712554398843019,6⟩
      (xS l6 51 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_3 :
    (eM l6 9 25 8 ⟨43,8212163785926120448,576469550678179979,6⟩
      (xS l6 43 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c28 :
    (eM l6 9 25 9 r28.1 r28.2).all l28.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r28.1 = [⟨58,8212163785926120448,864691130736869515,6⟩,⟨57,8212163785926120448,720575942661013643,6⟩,⟨51,8212163785926120448,578712554398843019,6⟩,⟨43,8212163785926120448,576469550678179979,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f28_0
  · exact f28_1
  · exact f28_2
  · exact f28_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r29 : State × Nat := (⟨62,1693212121501012992,13835058057429680267,6⟩,233975473488794624)
def l29 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f29_0 :
    (eM l6 9 25 8 ⟨60,233975473488794624,14987979562036527243,6⟩
      (xS l6 60 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_1 :
    (eM l6 9 25 8 ⟨58,233975473488794624,14123288433581392011,6⟩
      (xS l6 58 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_2 :
    (eM l6 9 25 8 ⟨54,233975473488794624,13853072455939162251,6⟩
      (xS l6 54 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_3 :
    (eM l6 9 25 8 ⟨46,233975473488794624,13835128426173857931,6⟩
      (xS l6 46 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c29 :
    (eM l6 9 25 9 r29.1 r29.2).all l29.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r29.1 = [⟨60,233975473488794624,14987979562036527243,6⟩,⟨58,233975473488794624,14123288433581392011,6⟩,⟨54,233975473488794624,13853072455939162251,6⟩,⟨46,233975473488794624,13835128426173857931,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f29_0
  · exact f29_1
  · exact f29_2
  · exact f29_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r30 : State × Nat := (⟨61,1693212121501012992,11529215048215986315,6⟩,387133045191480320)
def l30 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f30_0 :
    (eM l6 9 25 8 ⟨60,387133045191480320,12682136552822833291,6⟩
      (xS l6 60 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_1 :
    (eM l6 9 25 8 ⟨57,387133045191480320,11673330236291842187,6⟩
      (xS l6 57 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_2 :
    (eM l6 9 25 8 ⟨53,387133045191480320,11538222247470727307,6⟩
      (xS l6 53 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_3 :
    (eM l6 9 25 8 ⟨45,387133045191480320,11529250232588075147,6⟩
      (xS l6 45 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c30 :
    (eM l6 9 25 9 r30.1 r30.2).all l30.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r30.1 = [⟨60,387133045191480320,12682136552822833291,6⟩,⟨57,387133045191480320,11673330236291842187,6⟩,⟨53,387133045191480320,11538222247470727307,6⟩,⟨45,387133045191480320,11529250232588075147,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f30_0
  · exact f30_1
  · exact f30_2
  · exact f30_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r31 : State × Nat := (⟨59,1693212121501012992,9799832791305715851,6⟩,1258605961366737920)
def l31 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f31_0 :
    (eM l6 9 25 8 ⟨58,1258605961366737920,10088063167457427595,6⟩
      (xS l6 58 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_1 :
    (eM l6 9 25 8 ⟨57,1258605961366737920,9943947979381571723,6⟩
      (xS l6 57 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_2 :
    (eM l6 9 25 8 ⟨51,1258605961366737920,9802084591119401099,6⟩
      (xS l6 51 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_3 :
    (eM l6 9 25 8 ⟨43,1258605961366737920,9799841587398738059,6⟩
      (xS l6 43 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c31 :
    (eM l6 9 25 9 r31.1 r31.2).all l31.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r31.1 = [⟨58,1258605961366737920,10088063167457427595,6⟩,⟨57,1258605961366737920,9943947979381571723,6⟩,⟨51,1258605961366737920,9802084591119401099,6⟩,⟨43,1258605961366737920,9799841587398738059,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f31_0
  · exact f31_1
  · exact f31_2
  · exact f31_3
end C3Rank09
end
section
namespace C3Rank09
open SFE SPL SPP
def r32 : State × Nat := (⟨55,1693212121501012992,9259400836021256331,6⟩,1663938723923104768)
def l32 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f32_0 :
    (eM l6 9 25 8 ⟨54,1663938723923104768,9277415234530738315,6⟩
      (xS l6 54 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f32_1 :
    (eM l6 9 25 8 ⟨53,1663938723923104768,9268408035275997323,6⟩
      (xS l6 53 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f32_2 :
    (eM l6 9 25 8 ⟨51,1663938723923104768,9261652635834941579,6⟩
      (xS l6 51 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c32 :
    (eM l6 9 25 9 r32.1 r32.2).all l32.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r32.1 = [⟨54,1663938723923104768,9277415234530738315,6⟩,⟨53,1663938723923104768,9268408035275997323,6⟩,⟨51,1663938723923104768,9261652635834941579,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f32_0
  · exact f32_1
  · exact f32_2
end C3Rank09
end
section
namespace C3Rank09
open C3Rows C3Stem SnakeCross3PortColor
def table : List (Node × List Nat) := [
  (r00,l00),
  (r01,l01),
  (r02,l02),
  (r03,l03),
  (r04,l04),
  (r05,l05),
  (r06,l06),
  (r07,l07),
  (r08,l08),
  (r09,l09),
  (r10,l10),
  (r11,l11),
  (r12,l12),
  (r13,l13),
  (r14,l14),
  (r15,l15),
  (r16,l16),
  (r17,l17),
  (r18,l18),
  (r19,l19),
  (r20,l20),
  (r21,l21),
  (r22,l22),
  (r23,l23),
  (r24,l24),
  (r25,l25),
  (r26,l26),
  (r27,l27),
  (r28,l28),
  (r29,l29),
  (r30,l30),
  (r31,l31),
  (r32,l32)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem root_list : stems.length = 33 ∧
    stems.all (fun v => (table.map Prod.fst).contains v) = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked : table.all (fun p => (below p.1).all p.2.contains) = true := by
  simp only [table,List.all_cons,List.all_nil,below,Bool.and_self,
    c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem routed : table.all (fun p => p.2.all bank.contains) = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank09_outside : Outside25 9 := by
  intro m hm absent x y z mark _
  exfalso
  obtain ⟨v,hv,mem⟩ := from_root hm
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp root_list.2 v hv)
  obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp hit
  have localMem : m ∈ l := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked (t,l) ht) m mem)
  exact (show m ∉ bank from absent) (List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp routed (t,l) ht) m localMem))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank09_remaining : Remaining 25 9 :=
  remaining25_of_outside rank09_outside
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank09_closed : C3Banks.Ranked 25 9 :=
  ranked_of_rows (rows_of_remaining rank09_remaining)
end C3Rank09
end
section
namespace C3Rank10
open SFE SPL SPP SFS
  SnakeForestCert C3Rows C3Stem
abbrev Node := State × Nat
def front : Nat → Node → List Node
| 0,v => [v]
| k+1,v => (next l6 v.1).flatMap fun t => front k (t,xS l6 t.x v.2)
def below (v : Node) := eM l6 10 25 8 v.1 v.2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_front (k : Nat) (v : Node) {m : Nat}
    (mem : m ∈ eM l6 10 25 (8+k) v.1 v.2) :
    ∃ w ∈ front k v, m ∈ below w := by
  induction k generalizing v with
  | zero => exact ⟨v,List.mem_cons_self,mem⟩
  | succ k ih =>
    rw [Nat.add_succ,eM] at mem
    split at mem
    · obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp mem
      obtain ⟨w,hw,hit⟩ := ih (t,xS l6 t.x v.2) child
      exact ⟨w,List.mem_flatMap.mpr ⟨t,ht,hw⟩,hit⟩
    · simp at mem
def stems := front 7 (starting l6,startAvailable l6)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem from_root {m : Nat} (h : m ∈ masks 25 10) : ∃ w ∈ stems, m ∈ below w :=
  split_front 7 (starting l6,startAvailable l6) h
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP SFS
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem byChildren {s : State} {a : Nat} {l : List Nat}
    (kids : ∀ t ∈ next l6 s,
      (eM l6 10 25 7 t (xS l6 t.x a)).all l.contains = true) :
    (eM l6 10 25 8 s a).all l.contains = true := by
  apply List.all_eq_true.mpr
  intro m mem
  rw [eM] at mem
  split at mem
  · obtain ⟨t,h,u⟩ := List.mem_flatMap.mp mem
    exact List.all_eq_true.mp (kids t h) m u
  · simp at mem
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r00 : State × Nat := (⟨13,18446655239545421824,28875,4⟩,18446620054636462080)
def l00 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f00_0 :
    (eM l6 10 25 7 ⟨29,18446620054636462080,536899787,5⟩
      (xS l6 29 r00.2)).all l00.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c00 :
    (eM l6 10 25 8 r00.1 r00.2).all l00.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r00.1 = [⟨29,18446620054636462080,536899787,5⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact f00_0
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r01 : State × Nat := (⟨28,18446655239545421824,268456139,5⟩,17293733734383878144)
def l01 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f01_0 :
    (eM l6 10 25 7 ⟨29,17293733734383878144,805327051,5⟩
      (xS l6 29 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_1 :
    (eM l6 10 25 7 ⟨24,17293733734383878144,285233355,5⟩
      (xS l6 24 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_2 :
    (eM l6 10 25 7 ⟨20,17293733734383878144,269504715,5⟩
      (xS l6 20 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_3 :
    (eM l6 10 25 7 ⟨60,17293733734383878144,1152921504875303115,6⟩
      (xS l6 60 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c01 :
    (eM l6 10 25 8 r01.1 r01.2).all l01.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r01.1 = [⟨29,17293733734383878144,805327051,5⟩,⟨24,17293733734383878144,285233355,5⟩,⟨20,17293733734383878144,269504715,5⟩,⟨60,17293733734383878144,1152921504875303115,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f01_0
  · exact f01_1
  · exact f01_2
  · exact f01_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r02 : State × Nat := (⟨26,18446668433886289920,67126475,5⟩,18158438057583321088)
def l02 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f02_0 :
    (eM l6 10 25 7 ⟨27,18158438057583321088,201344203,5⟩
      (xS l6 27 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_1 :
    (eM l6 10 25 7 ⟨24,18158438057583321088,83903691,5⟩
      (xS l6 24 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_2 :
    (eM l6 10 25 7 ⟨18,18158438057583321088,67388619,5⟩
      (xS l6 18 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_3 :
    (eM l6 10 25 7 ⟨58,18158438057583321088,288230376218838219,6⟩
      (xS l6 58 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c02 :
    (eM l6 10 25 8 r02.1 r02.2).all l02.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r02.1 = [⟨27,18158438057583321088,201344203,5⟩,⟨24,18158438057583321088,83903691,5⟩,⟨18,18158438057583321088,67388619,5⟩,⟨58,18158438057583321088,288230376218838219,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f02_0
  · exact f02_1
  · exact f02_2
  · exact f02_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r03 : State × Nat := (⟨31,13834986811089494016,3221242059,5⟩,4611614773563629568)
def l03 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f03_0 :
    (eM l6 10 25 7 ⟨29,4611614773563629568,3758112971,5⟩
      (xS l6 29 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f03_1 :
    (eM l6 10 25 7 ⟨27,4611614773563629568,3355459787,5⟩
      (xS l6 27 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f03_2 :
    (eM l6 10 25 7 ⟨63,4611614773563629568,9223372040076017867,6⟩
      (xS l6 63 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c03 :
    (eM l6 10 25 8 r03.1 r03.2).all l03.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r03.1 = [⟨29,4611614773563629568,3758112971,5⟩,⟨27,4611614773563629568,3355459787,5⟩,⟨63,4611614773563629568,9223372040076017867,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f03_0
  · exact f03_1
  · exact f03_2
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r04 : State × Nat := (⟨28,13834986811089494016,1342193867,5⟩,12682065305927950336)
def l04 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f04_0 :
    (eM l6 10 25 7 ⟨29,12682065305927950336,1879064779,5⟩
      (xS l6 29 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_1 :
    (eM l6 10 25 7 ⟨24,12682065305927950336,1358971083,5⟩
      (xS l6 24 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_2 :
    (eM l6 10 25 7 ⟨20,12682065305927950336,1343242443,5⟩
      (xS l6 20 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_3 :
    (eM l6 10 25 7 ⟨60,12682065305927950336,1152921505949040843,6⟩
      (xS l6 60 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c04 :
    (eM l6 10 25 8 r04.1 r04.2).all l04.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r04.1 = [⟨29,12682065305927950336,1879064779,5⟩,⟨24,12682065305927950336,1358971083,5⟩,⟨20,12682065305927950336,1343242443,5⟩,⟨60,12682065305927950336,1152921505949040843,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f04_0
  · exact f04_1
  · exact f04_2
  · exact f04_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r05 : State × Nat := (⟨26,13834986811089494016,1140867275,5⟩,13546756434786525184)
def l05 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f05_0 :
    (eM l6 10 25 7 ⟨27,13546756434786525184,1275085003,5⟩
      (xS l6 27 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_1 :
    (eM l6 10 25 7 ⟨24,13546756434786525184,1157644491,5⟩
      (xS l6 24 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_2 :
    (eM l6 10 25 7 ⟨18,13546756434786525184,1141129419,5⟩
      (xS l6 18 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_3 :
    (eM l6 10 25 7 ⟨58,13546756434786525184,288230377292579019,6⟩
      (xS l6 58 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c05 :
    (eM l6 10 25 8 r05.1 r05.2).all l05.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r05.1 = [⟨27,13546756434786525184,1275085003,5⟩,⟨24,13546756434786525184,1157644491,5⟩,⟨18,13546756434786525184,1141129419,5⟩,⟨58,13546756434786525184,288230377292579019,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f05_0
  · exact f05_1
  · exact f05_2
  · exact f05_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r06 : State × Nat := (⟨62,13834986811089494016,4611686019501146315,6⟩,3152448494966677504)
def l06 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f06_0 :
    (eM l6 10 25 7 ⟨63,3152448494966677504,13835058056355922123,6⟩
      (xS l6 63 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_1 :
    (eM l6 10 25 7 ⟨60,3152448494966677504,5764607524107993291,6⟩
      (xS l6 60 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_2 :
    (eM l6 10 25 7 ⟨58,3152448494966677504,4899916395652858059,6⟩
      (xS l6 58 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_3 :
    (eM l6 10 25 7 ⟨54,3152448494966677504,4629700418010628299,6⟩
      (xS l6 54 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c06 :
    (eM l6 10 25 8 r06.1 r06.2).all l06.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r06.1 = [⟨63,3152448494966677504,13835058056355922123,6⟩,⟨60,3152448494966677504,5764607524107993291,6⟩,⟨58,3152448494966677504,4899916395652858059,6⟩,⟨54,3152448494966677504,4629700418010628299,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f06_0
  · exact f06_1
  · exact f06_2
  · exact f06_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r07 : State × Nat := (⟨28,18446514774791684096,268488843,5⟩,17293593269630140416)
def l07 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f07_0 :
    (eM l6 10 25 7 ⟨29,17293593269630140416,805359755,5⟩
      (xS l6 29 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_1 :
    (eM l6 10 25 7 ⟨24,17293593269630140416,285266059,5⟩
      (xS l6 24 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_2 :
    (eM l6 10 25 7 ⟨20,17293593269630140416,269537419,5⟩
      (xS l6 20 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_3 :
    (eM l6 10 25 7 ⟨60,17293593269630140416,1152921504875335819,6⟩
      (xS l6 60 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c07 :
    (eM l6 10 25 8 r07.1 r07.2).all l07.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r07.1 = [⟨29,17293593269630140416,805359755,5⟩,⟨24,17293593269630140416,285266059,5⟩,⟨20,17293593269630140416,269537419,5⟩,⟨60,17293593269630140416,1152921504875335819,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f07_0
  · exact f07_1
  · exact f07_2
  · exact f07_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r08 : State × Nat := (⟨26,18446527969132544000,67159179,5⟩,18158297592829575168)
def l08 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f08_0 :
    (eM l6 10 25 7 ⟨27,18158297592829575168,201376907,5⟩
      (xS l6 27 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_1 :
    (eM l6 10 25 7 ⟨24,18158297592829575168,83936395,5⟩
      (xS l6 24 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_2 :
    (eM l6 10 25 7 ⟨18,18158297592829575168,67421323,5⟩
      (xS l6 18 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_3 :
    (eM l6 10 25 7 ⟨58,18158297592829575168,288230376218870923,6⟩
      (xS l6 58 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c08 :
    (eM l6 10 25 8 r08.1 r08.2).all l08.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r08.1 = [⟨27,18158297592829575168,201376907,5⟩,⟨24,18158297592829575168,83936395,5⟩,⟨18,18158297592829575168,67421323,5⟩,⟨58,18158297592829575168,288230376218870923,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f08_0
  · exact f08_1
  · exact f08_2
  · exact f08_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r09 : State × Nat := (⟨28,13834846348479037440,1342226571,5⟩,12681924843317493760)
def l09 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f09_0 :
    (eM l6 10 25 7 ⟨29,12681924843317493760,1879097483,5⟩
      (xS l6 29 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_1 :
    (eM l6 10 25 7 ⟨24,12681924843317493760,1359003787,5⟩
      (xS l6 24 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_2 :
    (eM l6 10 25 7 ⟨20,12681924843317493760,1343275147,5⟩
      (xS l6 20 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_3 :
    (eM l6 10 25 7 ⟨60,12681924843317493760,1152921505949073547,6⟩
      (xS l6 60 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c09 :
    (eM l6 10 25 8 r09.1 r09.2).all l09.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r09.1 = [⟨29,12681924843317493760,1879097483,5⟩,⟨24,12681924843317493760,1359003787,5⟩,⟨20,12681924843317493760,1343275147,5⟩,⟨60,12681924843317493760,1152921505949073547,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f09_0
  · exact f09_1
  · exact f09_2
  · exact f09_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r10 : State × Nat := (⟨26,13834846348479037440,1140899979,5⟩,13546615972176068608)
def l10 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f10_0 :
    (eM l6 10 25 7 ⟨27,13546615972176068608,1275117707,5⟩
      (xS l6 27 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_1 :
    (eM l6 10 25 7 ⟨24,13546615972176068608,1157677195,5⟩
      (xS l6 24 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_2 :
    (eM l6 10 25 7 ⟨18,13546615972176068608,1141162123,5⟩
      (xS l6 18 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_3 :
    (eM l6 10 25 7 ⟨58,13546615972176068608,288230377292611723,6⟩
      (xS l6 58 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c10 :
    (eM l6 10 25 8 r10.1 r10.2).all l10.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r10.1 = [⟨27,13546615972176068608,1275117707,5⟩,⟨24,13546615972176068608,1157677195,5⟩,⟨18,13546615972176068608,1141162123,5⟩,⟨58,13546615972176068608,288230377292611723,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f10_0
  · exact f10_1
  · exact f10_2
  · exact f10_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r11 : State × Nat := (⟨22,13834846348479037440,1077985419,5⟩,13816831949968244736)
def l11 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f11_0 :
    (eM l6 10 25 7 ⟨20,13816831949968244736,1079033995,5⟩
      (xS l6 20 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f11_1 :
    (eM l6 10 25 7 ⟨18,13816831949968244736,1078247563,5⟩
      (xS l6 18 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f11_2 :
    (eM l6 10 25 7 ⟨54,13816831949968244736,18014399587467403,6⟩
      (xS l6 54 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c11 :
    (eM l6 10 25 8 r11.1 r11.2).all l11.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r11.1 = [⟨20,13816831949968244736,1079033995,5⟩,⟨18,13816831949968244736,1078247563,5⟩,⟨54,13816831949968244736,18014399587467403,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f11_0
  · exact f11_1
  · exact f11_2
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r12 : State × Nat := (⟨62,13834846348479037440,4611686019501179019,6⟩,3152308032356220928)
def l12 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f12_0 :
    (eM l6 10 25 7 ⟨63,3152308032356220928,13835058056355954827,6⟩
      (xS l6 63 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_1 :
    (eM l6 10 25 7 ⟨60,3152308032356220928,5764607524108025995,6⟩
      (xS l6 60 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_2 :
    (eM l6 10 25 7 ⟨58,3152308032356220928,4899916395652890763,6⟩
      (xS l6 58 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_3 :
    (eM l6 10 25 7 ⟨54,3152308032356220928,4629700418010661003,6⟩
      (xS l6 54 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c12 :
    (eM l6 10 25 8 r12.1 r12.2).all l12.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r12.1 = [⟨63,3152308032356220928,13835058056355954827,6⟩,⟨60,3152308032356220928,5764607524108025995,6⟩,⟨58,3152308032356220928,4899916395652890763,6⟩,⟨54,3152308032356220928,4629700418010661003,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f12_0
  · exact f12_1
  · exact f12_2
  · exact f12_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r13 : State × Nat := (⟨28,18446549959700644864,268480651,5⟩,17293628454002230272)
def l13 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f13_0 :
    (eM l6 10 25 7 ⟨30,17293628454002230272,1342222475,5⟩
      (xS l6 30 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_1 :
    (eM l6 10 25 7 ⟨24,17293628454002230272,285257867,5⟩
      (xS l6 24 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_2 :
    (eM l6 10 25 7 ⟨20,17293628454002230272,269529227,5⟩
      (xS l6 20 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_3 :
    (eM l6 10 25 7 ⟨60,17293628454002230272,1152921504875327627,6⟩
      (xS l6 60 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c13 :
    (eM l6 10 25 8 r13.1 r13.2).all l13.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r13.1 = [⟨30,17293628454002230272,1342222475,5⟩,⟨24,17293628454002230272,285257867,5⟩,⟨20,17293628454002230272,269529227,5⟩,⟨60,17293628454002230272,1152921504875327627,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f13_0
  · exact f13_1
  · exact f13_2
  · exact f13_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r14 : State × Nat := (⟨28,16140724542637343744,805347467,5⟩,14987803036938929152)
def l14 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f14_0 :
    (eM l6 10 25 7 ⟨30,14987803036938929152,1879089291,5⟩
      (xS l6 30 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_1 :
    (eM l6 10 25 7 ⟨24,14987803036938929152,822124683,5⟩
      (xS l6 24 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_2 :
    (eM l6 10 25 7 ⟨20,14987803036938929152,806396043,5⟩
      (xS l6 20 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_3 :
    (eM l6 10 25 7 ⟨60,14987803036938929152,1152921505412194443,6⟩
      (xS l6 60 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c14 :
    (eM l6 10 25 8 r14.1 r14.2).all l14.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r14.1 = [⟨30,14987803036938929152,1879089291,5⟩,⟨24,14987803036938929152,822124683,5⟩,⟨20,14987803036938929152,806396043,5⟩,⟨60,14987803036938929152,1152921505412194443,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f14_0
  · exact f14_1
  · exact f14_2
  · exact f14_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r15 : State × Nat := (⟨25,16140724542637343744,570466443,5⟩,15996609354410492928)
def l15 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f15_0 :
    (eM l6 10 25 7 ⟨24,15996609354410492928,587243659,5⟩
      (xS l6 24 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f15_1 :
    (eM l6 10 25 7 ⟨27,15996609354410492928,704684171,5⟩
      (xS l6 27 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f15_2 :
    (eM l6 10 25 7 ⟨57,15996609354410492928,144115188646322315,6⟩
      (xS l6 57 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c15 :
    (eM l6 10 25 8 r15.1 r15.2).all l15.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r15.1 = [⟨24,15996609354410492928,587243659,5⟩,⟨27,15996609354410492928,704684171,5⟩,⟨57,15996609354410492928,144115188646322315,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f15_0
  · exact f15_1
  · exact f15_2
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r16 : State × Nat := (⟨21,16140724542637343744,539009163,5⟩,16131717343381554176)
def l16 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f16_0 :
    (eM l6 10 25 7 ⟨20,16131717343381554176,540057739,5⟩
      (xS l6 20 r16.2)).all l16.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f16_1 :
    (eM l6 10 25 7 ⟨53,16131717343381554176,9007199793750155,6⟩
      (xS l6 53 r16.2)).all l16.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c16 :
    (eM l6 10 25 8 r16.1 r16.2).all l16.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r16.1 = [⟨20,16131717343381554176,540057739,5⟩,⟨53,16131717343381554176,9007199793750155,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f16_0
  · exact f16_1
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r17 : State × Nat := (⟨61,16140724542637343744,2305843009750605963,6⟩,5611308613845124096)
def l17 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f17_0 :
    (eM l6 10 25 7 ⟨60,5611308613845124096,3458764514357452939,6⟩
      (xS l6 60 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_1 :
    (eM l6 10 25 7 ⟨63,5611308613845124096,11529215046605381771,6⟩
      (xS l6 63 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_2 :
    (eM l6 10 25 7 ⟨57,5611308613845124096,2449958197826461835,6⟩
      (xS l6 57 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_3 :
    (eM l6 10 25 7 ⟨53,5611308613845124096,2314850209005346955,6⟩
      (xS l6 53 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c17 :
    (eM l6 10 25 8 r17.1 r17.2).all l17.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r17.1 = [⟨60,5611308613845124096,3458764514357452939,6⟩,⟨63,5611308613845124096,11529215046605381771,6⟩,⟨57,5611308613845124096,2449958197826461835,6⟩,⟨53,5611308613845124096,2314850209005346955,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f17_0
  · exact f17_1
  · exact f17_2
  · exact f17_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r18 : State × Nat := (⟨28,4611544679697355776,3489693835,5⟩,3458623175072678912)
def l18 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f18_0 :
    (eM l6 10 25 7 ⟨24,3458623175072678912,3506471051,5⟩
      (xS l6 24 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_1 :
    (eM l6 10 25 7 ⟨20,3458623175072678912,3490742411,5⟩
      (xS l6 20 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_2 :
    (eM l6 10 25 7 ⟨12,3458623175072678912,3489697931,5⟩
      (xS l6 12 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_3 :
    (eM l6 10 25 7 ⟨60,3458623175072678912,1152921508096540811,6⟩
      (xS l6 60 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c18 :
    (eM l6 10 25 8 r18.1 r18.2).all l18.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r18.1 = [⟨24,3458623175072678912,3506471051,5⟩,⟨20,3458623175072678912,3490742411,5⟩,⟨12,3458623175072678912,3489697931,5⟩,⟨60,3458623175072678912,1152921508096540811,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f18_0
  · exact f18_1
  · exact f18_2
  · exact f18_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r19 : State × Nat := (⟨26,4611544679697355776,3288367243,5⟩,4323314303528603648)
def l19 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f19_0 :
    (eM l6 10 25 7 ⟨24,4323314303528603648,3305144459,5⟩
      (xS l6 24 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_1 :
    (eM l6 10 25 7 ⟨18,4323314303528603648,3288629387,5⟩
      (xS l6 18 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_2 :
    (eM l6 10 25 7 ⟨10,4323314303528603648,3288368267,5⟩
      (xS l6 10 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_3 :
    (eM l6 10 25 7 ⟨58,4323314303528603648,288230379440078987,6⟩
      (xS l6 58 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c19 :
    (eM l6 10 25 8 r19.1 r19.2).all l19.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r19.1 = [⟨24,4323314303528603648,3305144459,5⟩,⟨18,4323314303528603648,3288629387,5⟩,⟨10,4323314303528603648,3288368267,5⟩,⟨58,4323314303528603648,288230379440078987,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f19_0
  · exact f19_1
  · exact f19_2
  · exact f19_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r20 : State × Nat := (⟨22,4611544679697355776,3225452683,5⟩,4593530281186563072)
def l20 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f20_0 :
    (eM l6 10 25 7 ⟨20,4593530281186563072,3226501259,5⟩
      (xS l6 20 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f20_1 :
    (eM l6 10 25 7 ⟨18,4593530281186563072,3225714827,5⟩
      (xS l6 18 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f20_2 :
    (eM l6 10 25 7 ⟨54,4593530281186563072,18014401734934667,6⟩
      (xS l6 54 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c20 :
    (eM l6 10 25 8 r20.1 r20.2).all l20.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r20.1 = [⟨20,4593530281186563072,3226501259,5⟩,⟨18,4593530281186563072,3225714827,5⟩,⟨54,4593530281186563072,18014401734934667,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f20_0
  · exact f20_1
  · exact f20_2
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r21 : State × Nat := (⟨62,4611544679697355776,4611686021648646283,6⟩,3152308031685137408)
def l21 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f21_0 :
    (eM l6 10 25 7 ⟨60,3152308031685137408,5764607526255493259,6⟩
      (xS l6 60 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_1 :
    (eM l6 10 25 7 ⟨58,3152308031685137408,4899916397800358027,6⟩
      (xS l6 58 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_2 :
    (eM l6 10 25 7 ⟨54,3152308031685137408,4629700420158128267,6⟩
      (xS l6 54 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_3 :
    (eM l6 10 25 7 ⟨46,3152308031685137408,4611756390392823947,6⟩
      (xS l6 46 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c21 :
    (eM l6 10 25 8 r21.1 r21.2).all l21.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r21.1 = [⟨60,3152308031685137408,5764607526255493259,6⟩,⟨58,3152308031685137408,4899916397800358027,6⟩,⟨54,3152308031685137408,4629700420158128267,6⟩,⟨46,3152308031685137408,4611756390392823947,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f21_0
  · exact f21_1
  · exact f21_2
  · exact f21_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r22 : State × Nat := (⟨28,6917387688946701312,2952822923,5⟩,5764466184322024448)
def l22 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f22_0 :
    (eM l6 10 25 7 ⟨24,5764466184322024448,2969600139,5⟩
      (xS l6 24 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_1 :
    (eM l6 10 25 7 ⟨20,5764466184322024448,2953871499,5⟩
      (xS l6 20 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_2 :
    (eM l6 10 25 7 ⟨12,5764466184322024448,2952827019,5⟩
      (xS l6 12 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_3 :
    (eM l6 10 25 7 ⟨60,5764466184322024448,1152921507559669899,6⟩
      (xS l6 60 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c22 :
    (eM l6 10 25 8 r22.1 r22.2).all l22.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r22.1 = [⟨24,5764466184322024448,2969600139,5⟩,⟨20,5764466184322024448,2953871499,5⟩,⟨12,5764466184322024448,2952827019,5⟩,⟨60,5764466184322024448,1152921507559669899,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f22_0
  · exact f22_1
  · exact f22_2
  · exact f22_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r23 : State × Nat := (⟨25,6917387688946701312,2717941899,5⟩,6773272500854068224)
def l23 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f23_0 :
    (eM l6 10 25 7 ⟨24,6773272500854068224,2734719115,5⟩
      (xS l6 24 r23.2)).all l23.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f23_1 :
    (eM l6 10 25 7 ⟨57,6773272500854068224,144115190793797771,6⟩
      (xS l6 57 r23.2)).all l23.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c23 :
    (eM l6 10 25 8 r23.1 r23.2).all l23.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r23.1 = [⟨24,6773272500854068224,2734719115,5⟩,⟨57,6773272500854068224,144115190793797771,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f23_0
  · exact f23_1
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r24 : State × Nat := (⟨21,6917387688946701312,2686484619,5⟩,6908380489690911744)
def l24 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f24_0 :
    (eM l6 10 25 7 ⟨20,6908380489690911744,2687533195,5⟩
      (xS l6 20 r24.2)).all l24.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f24_1 :
    (eM l6 10 25 7 ⟨53,6908380489690911744,9007201941225611,6⟩
      (xS l6 53 r24.2)).all l24.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c24 :
    (eM l6 10 25 8 r24.1 r24.2).all l24.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r24.1 = [⟨20,6908380489690911744,2687533195,5⟩,⟨53,6908380489690911744,9007201941225611,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f24_0
  · exact f24_1
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r25 : State × Nat := (⟨61,6917387688946701312,2305843011898081419,6⟩,5611308612637168640)
def l25 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f25_0 :
    (eM l6 10 25 7 ⟨60,5611308612637168640,3458764516504928395,6⟩
      (xS l6 60 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_1 :
    (eM l6 10 25 7 ⟨57,5611308612637168640,2449958199973937291,6⟩
      (xS l6 57 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_2 :
    (eM l6 10 25 7 ⟨53,5611308612637168640,2314850211152822411,6⟩
      (xS l6 53 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_3 :
    (eM l6 10 25 7 ⟨45,5611308612637168640,2305878196270170251,6⟩
      (xS l6 45 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c25 :
    (eM l6 10 25 8 r25.1 r25.2).all l25.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r25.1 = [⟨60,5611308612637168640,3458764516504928395,6⟩,⟨57,5611308612637168640,2449958199973937291,6⟩,⟨53,5611308612637168640,2314850211152822411,6⟩,⟨45,5611308612637168640,2305878196270170251,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f25_0
  · exact f25_1
  · exact f25_2
  · exact f25_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r26 : State × Nat := (⟨26,8646769946060395520,2348843147,5⟩,8358539569891643392)
def l26 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f26_0 :
    (eM l6 10 25 7 ⟨24,8358539569891643392,2365620363,5⟩
      (xS l6 24 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_1 :
    (eM l6 10 25 7 ⟨18,8358539569891643392,2349105291,5⟩
      (xS l6 18 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_2 :
    (eM l6 10 25 7 ⟨10,8358539569891643392,2348844171,5⟩
      (xS l6 10 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_3 :
    (eM l6 10 25 7 ⟨58,8358539569891643392,288230378500554891,6⟩
      (xS l6 58 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c26 :
    (eM l6 10 25 8 r26.1 r26.2).all l26.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r26.1 = [⟨24,8358539569891643392,2365620363,5⟩,⟨18,8358539569891643392,2349105291,5⟩,⟨10,8358539569891643392,2348844171,5⟩,⟨58,8358539569891643392,288230378500554891,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f26_0
  · exact f26_1
  · exact f26_2
  · exact f26_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r27 : State × Nat := (⟨25,8646769946060395520,2315288715,5⟩,8502654757967762432)
def l27 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f27_0 :
    (eM l6 10 25 7 ⟨24,8502654757967762432,2332065931,5⟩
      (xS l6 24 r27.2)).all l27.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f27_1 :
    (eM l6 10 25 7 ⟨57,8502654757967762432,144115190391144587,6⟩
      (xS l6 57 r27.2)).all l27.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c27 :
    (eM l6 10 25 8 r27.1 r27.2).all l27.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r27.1 = [⟨24,8502654757967762432,2332065931,5⟩,⟨57,8502654757967762432,144115190391144587,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f27_0
  · exact f27_1
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r28 : State × Nat := (⟨59,8646769946060395520,576460754585157771,6⟩,8212163785926120448)
def l28 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f28_0 :
    (eM l6 10 25 7 ⟨58,8212163785926120448,864691130736869515,6⟩
      (xS l6 58 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_1 :
    (eM l6 10 25 7 ⟨57,8212163785926120448,720575942661013643,6⟩
      (xS l6 57 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_2 :
    (eM l6 10 25 7 ⟨51,8212163785926120448,578712554398843019,6⟩
      (xS l6 51 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_3 :
    (eM l6 10 25 7 ⟨43,8212163785926120448,576469550678179979,6⟩
      (xS l6 43 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c28 :
    (eM l6 10 25 8 r28.1 r28.2).all l28.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r28.1 = [⟨58,8212163785926120448,864691130736869515,6⟩,⟨57,8212163785926120448,720575942661013643,6⟩,⟨51,8212163785926120448,578712554398843019,6⟩,⟨43,8212163785926120448,576469550678179979,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f28_0
  · exact f28_1
  · exact f28_2
  · exact f28_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r29 : State × Nat := (⟨62,1693212121501012992,13835058057429680267,6⟩,233975473488794624)
def l29 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f29_0 :
    (eM l6 10 25 7 ⟨60,233975473488794624,14987979562036527243,6⟩
      (xS l6 60 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_1 :
    (eM l6 10 25 7 ⟨58,233975473488794624,14123288433581392011,6⟩
      (xS l6 58 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_2 :
    (eM l6 10 25 7 ⟨54,233975473488794624,13853072455939162251,6⟩
      (xS l6 54 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_3 :
    (eM l6 10 25 7 ⟨46,233975473488794624,13835128426173857931,6⟩
      (xS l6 46 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c29 :
    (eM l6 10 25 8 r29.1 r29.2).all l29.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r29.1 = [⟨60,233975473488794624,14987979562036527243,6⟩,⟨58,233975473488794624,14123288433581392011,6⟩,⟨54,233975473488794624,13853072455939162251,6⟩,⟨46,233975473488794624,13835128426173857931,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f29_0
  · exact f29_1
  · exact f29_2
  · exact f29_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r30 : State × Nat := (⟨61,1693212121501012992,11529215048215986315,6⟩,387133045191480320)
def l30 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f30_0 :
    (eM l6 10 25 7 ⟨60,387133045191480320,12682136552822833291,6⟩
      (xS l6 60 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_1 :
    (eM l6 10 25 7 ⟨57,387133045191480320,11673330236291842187,6⟩
      (xS l6 57 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_2 :
    (eM l6 10 25 7 ⟨53,387133045191480320,11538222247470727307,6⟩
      (xS l6 53 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_3 :
    (eM l6 10 25 7 ⟨45,387133045191480320,11529250232588075147,6⟩
      (xS l6 45 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c30 :
    (eM l6 10 25 8 r30.1 r30.2).all l30.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r30.1 = [⟨60,387133045191480320,12682136552822833291,6⟩,⟨57,387133045191480320,11673330236291842187,6⟩,⟨53,387133045191480320,11538222247470727307,6⟩,⟨45,387133045191480320,11529250232588075147,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f30_0
  · exact f30_1
  · exact f30_2
  · exact f30_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r31 : State × Nat := (⟨59,1693212121501012992,9799832791305715851,6⟩,1258605961366737920)
def l31 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f31_0 :
    (eM l6 10 25 7 ⟨58,1258605961366737920,10088063167457427595,6⟩
      (xS l6 58 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_1 :
    (eM l6 10 25 7 ⟨57,1258605961366737920,9943947979381571723,6⟩
      (xS l6 57 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_2 :
    (eM l6 10 25 7 ⟨51,1258605961366737920,9802084591119401099,6⟩
      (xS l6 51 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_3 :
    (eM l6 10 25 7 ⟨43,1258605961366737920,9799841587398738059,6⟩
      (xS l6 43 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c31 :
    (eM l6 10 25 8 r31.1 r31.2).all l31.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r31.1 = [⟨58,1258605961366737920,10088063167457427595,6⟩,⟨57,1258605961366737920,9943947979381571723,6⟩,⟨51,1258605961366737920,9802084591119401099,6⟩,⟨43,1258605961366737920,9799841587398738059,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f31_0
  · exact f31_1
  · exact f31_2
  · exact f31_3
end C3Rank10
end
section
namespace C3Rank10
open SFE SPL SPP
def r32 : State × Nat := (⟨55,1693212121501012992,9259400836021256331,6⟩,1663938723923104768)
def l32 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f32_0 :
    (eM l6 10 25 7 ⟨54,1663938723923104768,9277415234530738315,6⟩
      (xS l6 54 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f32_1 :
    (eM l6 10 25 7 ⟨53,1663938723923104768,9268408035275997323,6⟩
      (xS l6 53 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f32_2 :
    (eM l6 10 25 7 ⟨51,1663938723923104768,9261652635834941579,6⟩
      (xS l6 51 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c32 :
    (eM l6 10 25 8 r32.1 r32.2).all l32.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r32.1 = [⟨54,1663938723923104768,9277415234530738315,6⟩,⟨53,1663938723923104768,9268408035275997323,6⟩,⟨51,1663938723923104768,9261652635834941579,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f32_0
  · exact f32_1
  · exact f32_2
end C3Rank10
end
section
namespace C3Rank10
open C3Rows C3Stem SnakeCross3PortColor
def table : List (Node × List Nat) := [
  (r00,l00),
  (r01,l01),
  (r02,l02),
  (r03,l03),
  (r04,l04),
  (r05,l05),
  (r06,l06),
  (r07,l07),
  (r08,l08),
  (r09,l09),
  (r10,l10),
  (r11,l11),
  (r12,l12),
  (r13,l13),
  (r14,l14),
  (r15,l15),
  (r16,l16),
  (r17,l17),
  (r18,l18),
  (r19,l19),
  (r20,l20),
  (r21,l21),
  (r22,l22),
  (r23,l23),
  (r24,l24),
  (r25,l25),
  (r26,l26),
  (r27,l27),
  (r28,l28),
  (r29,l29),
  (r30,l30),
  (r31,l31),
  (r32,l32)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem root_list : stems.length = 33 ∧
    stems.all (fun v => (table.map Prod.fst).contains v) = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked : table.all (fun p => (below p.1).all p.2.contains) = true := by
  simp only [table,List.all_cons,List.all_nil,below,Bool.and_self,
    c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem routed : table.all (fun p => p.2.all bank.contains) = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank10_outside : Outside25 10 := by
  intro m hm absent x y z mark _
  exfalso
  obtain ⟨v,hv,mem⟩ := from_root hm
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp root_list.2 v hv)
  obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp hit
  have localMem : m ∈ l := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked (t,l) ht) m mem)
  exact (show m ∉ bank from absent) (List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp routed (t,l) ht) m localMem))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank10_remaining : Remaining 25 10 :=
  remaining25_of_outside rank10_outside
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank10_closed : C3Banks.Ranked 25 10 :=
  ranked_of_rows (rows_of_remaining rank10_remaining)
end C3Rank10
end
section
namespace C3Rank11
open SFE SPL SPP SFS
  SnakeForestCert C3Rows C3Stem
abbrev Node := State × Nat
def front : Nat → Node → List Node
| 0,v => [v]
| k+1,v => (next l6 v.1).flatMap fun t => front k (t,xS l6 t.x v.2)
def below (v : Node) := eM l6 11 25 7 v.1 v.2
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem split_front (k : Nat) (v : Node) {m : Nat}
    (mem : m ∈ eM l6 11 25 (7+k) v.1 v.2) :
    ∃ w ∈ front k v, m ∈ below w := by
  induction k generalizing v with
  | zero => exact ⟨v,List.mem_cons_self,mem⟩
  | succ k ih =>
    rw [Nat.add_succ,eM] at mem
    split at mem
    · obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp mem
      obtain ⟨w,hw,hit⟩ := ih (t,xS l6 t.x v.2) child
      exact ⟨w,List.mem_flatMap.mpr ⟨t,ht,hw⟩,hit⟩
    · simp at mem
def stems := front 7 (starting l6,startAvailable l6)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem from_root {m : Nat} (h : m ∈ masks 25 11) : ∃ w ∈ stems, m ∈ below w :=
  split_front 7 (starting l6,startAvailable l6) h
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP SFS
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem byChildren {s : State} {a : Nat} {l : List Nat}
    (kids : ∀ t ∈ next l6 s,
      (eM l6 11 25 6 t (xS l6 t.x a)).all l.contains = true) :
    (eM l6 11 25 7 s a).all l.contains = true := by
  apply List.all_eq_true.mpr
  intro m mem
  rw [eM] at mem
  split at mem
  · obtain ⟨t,h,u⟩ := List.mem_flatMap.mp mem
    exact List.all_eq_true.mp (kids t h) m u
  · simp at mem
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r00 : State × Nat := (⟨13,18446655239545421824,28875,4⟩,18446620054636462080)
def l00 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f00_0 :
    (eM l6 11 25 6 ⟨29,18446620054636462080,536899787,5⟩
      (xS l6 29 r00.2)).all l00.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c00 :
    (eM l6 11 25 7 r00.1 r00.2).all l00.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r00.1 = [⟨29,18446620054636462080,536899787,5⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact f00_0
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r01 : State × Nat := (⟨28,18446655239545421824,268456139,5⟩,17293733734383878144)
def l01 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f01_0 :
    (eM l6 11 25 6 ⟨29,17293733734383878144,805327051,5⟩
      (xS l6 29 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_1 :
    (eM l6 11 25 6 ⟨24,17293733734383878144,285233355,5⟩
      (xS l6 24 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_2 :
    (eM l6 11 25 6 ⟨20,17293733734383878144,269504715,5⟩
      (xS l6 20 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_3 :
    (eM l6 11 25 6 ⟨60,17293733734383878144,1152921504875303115,6⟩
      (xS l6 60 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c01 :
    (eM l6 11 25 7 r01.1 r01.2).all l01.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r01.1 = [⟨29,17293733734383878144,805327051,5⟩,⟨24,17293733734383878144,285233355,5⟩,⟨20,17293733734383878144,269504715,5⟩,⟨60,17293733734383878144,1152921504875303115,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f01_0
  · exact f01_1
  · exact f01_2
  · exact f01_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r02 : State × Nat := (⟨26,18446668433886289920,67126475,5⟩,18158438057583321088)
def l02 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f02_0 :
    (eM l6 11 25 6 ⟨27,18158438057583321088,201344203,5⟩
      (xS l6 27 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_1 :
    (eM l6 11 25 6 ⟨24,18158438057583321088,83903691,5⟩
      (xS l6 24 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_2 :
    (eM l6 11 25 6 ⟨18,18158438057583321088,67388619,5⟩
      (xS l6 18 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_3 :
    (eM l6 11 25 6 ⟨58,18158438057583321088,288230376218838219,6⟩
      (xS l6 58 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c02 :
    (eM l6 11 25 7 r02.1 r02.2).all l02.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r02.1 = [⟨27,18158438057583321088,201344203,5⟩,⟨24,18158438057583321088,83903691,5⟩,⟨18,18158438057583321088,67388619,5⟩,⟨58,18158438057583321088,288230376218838219,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f02_0
  · exact f02_1
  · exact f02_2
  · exact f02_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r03 : State × Nat := (⟨31,13834986811089494016,3221242059,5⟩,4611614773563629568)
def l03 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f03_0 :
    (eM l6 11 25 6 ⟨29,4611614773563629568,3758112971,5⟩
      (xS l6 29 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f03_1 :
    (eM l6 11 25 6 ⟨27,4611614773563629568,3355459787,5⟩
      (xS l6 27 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f03_2 :
    (eM l6 11 25 6 ⟨63,4611614773563629568,9223372040076017867,6⟩
      (xS l6 63 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c03 :
    (eM l6 11 25 7 r03.1 r03.2).all l03.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r03.1 = [⟨29,4611614773563629568,3758112971,5⟩,⟨27,4611614773563629568,3355459787,5⟩,⟨63,4611614773563629568,9223372040076017867,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f03_0
  · exact f03_1
  · exact f03_2
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r04 : State × Nat := (⟨28,13834986811089494016,1342193867,5⟩,12682065305927950336)
def l04 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f04_0 :
    (eM l6 11 25 6 ⟨29,12682065305927950336,1879064779,5⟩
      (xS l6 29 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_1 :
    (eM l6 11 25 6 ⟨24,12682065305927950336,1358971083,5⟩
      (xS l6 24 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_2 :
    (eM l6 11 25 6 ⟨20,12682065305927950336,1343242443,5⟩
      (xS l6 20 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_3 :
    (eM l6 11 25 6 ⟨60,12682065305927950336,1152921505949040843,6⟩
      (xS l6 60 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c04 :
    (eM l6 11 25 7 r04.1 r04.2).all l04.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r04.1 = [⟨29,12682065305927950336,1879064779,5⟩,⟨24,12682065305927950336,1358971083,5⟩,⟨20,12682065305927950336,1343242443,5⟩,⟨60,12682065305927950336,1152921505949040843,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f04_0
  · exact f04_1
  · exact f04_2
  · exact f04_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r05 : State × Nat := (⟨26,13834986811089494016,1140867275,5⟩,13546756434786525184)
def l05 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f05_0 :
    (eM l6 11 25 6 ⟨27,13546756434786525184,1275085003,5⟩
      (xS l6 27 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_1 :
    (eM l6 11 25 6 ⟨24,13546756434786525184,1157644491,5⟩
      (xS l6 24 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_2 :
    (eM l6 11 25 6 ⟨18,13546756434786525184,1141129419,5⟩
      (xS l6 18 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_3 :
    (eM l6 11 25 6 ⟨58,13546756434786525184,288230377292579019,6⟩
      (xS l6 58 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c05 :
    (eM l6 11 25 7 r05.1 r05.2).all l05.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r05.1 = [⟨27,13546756434786525184,1275085003,5⟩,⟨24,13546756434786525184,1157644491,5⟩,⟨18,13546756434786525184,1141129419,5⟩,⟨58,13546756434786525184,288230377292579019,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f05_0
  · exact f05_1
  · exact f05_2
  · exact f05_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r06 : State × Nat := (⟨62,13834986811089494016,4611686019501146315,6⟩,3152448494966677504)
def l06 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f06_0 :
    (eM l6 11 25 6 ⟨63,3152448494966677504,13835058056355922123,6⟩
      (xS l6 63 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_1 :
    (eM l6 11 25 6 ⟨60,3152448494966677504,5764607524107993291,6⟩
      (xS l6 60 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_2 :
    (eM l6 11 25 6 ⟨58,3152448494966677504,4899916395652858059,6⟩
      (xS l6 58 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_3 :
    (eM l6 11 25 6 ⟨54,3152448494966677504,4629700418010628299,6⟩
      (xS l6 54 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c06 :
    (eM l6 11 25 7 r06.1 r06.2).all l06.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r06.1 = [⟨63,3152448494966677504,13835058056355922123,6⟩,⟨60,3152448494966677504,5764607524107993291,6⟩,⟨58,3152448494966677504,4899916395652858059,6⟩,⟨54,3152448494966677504,4629700418010628299,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f06_0
  · exact f06_1
  · exact f06_2
  · exact f06_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r07 : State × Nat := (⟨28,18446514774791684096,268488843,5⟩,17293593269630140416)
def l07 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f07_0 :
    (eM l6 11 25 6 ⟨29,17293593269630140416,805359755,5⟩
      (xS l6 29 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_1 :
    (eM l6 11 25 6 ⟨24,17293593269630140416,285266059,5⟩
      (xS l6 24 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_2 :
    (eM l6 11 25 6 ⟨20,17293593269630140416,269537419,5⟩
      (xS l6 20 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_3 :
    (eM l6 11 25 6 ⟨60,17293593269630140416,1152921504875335819,6⟩
      (xS l6 60 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c07 :
    (eM l6 11 25 7 r07.1 r07.2).all l07.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r07.1 = [⟨29,17293593269630140416,805359755,5⟩,⟨24,17293593269630140416,285266059,5⟩,⟨20,17293593269630140416,269537419,5⟩,⟨60,17293593269630140416,1152921504875335819,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f07_0
  · exact f07_1
  · exact f07_2
  · exact f07_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r08 : State × Nat := (⟨26,18446527969132544000,67159179,5⟩,18158297592829575168)
def l08 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f08_0 :
    (eM l6 11 25 6 ⟨27,18158297592829575168,201376907,5⟩
      (xS l6 27 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_1 :
    (eM l6 11 25 6 ⟨24,18158297592829575168,83936395,5⟩
      (xS l6 24 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_2 :
    (eM l6 11 25 6 ⟨18,18158297592829575168,67421323,5⟩
      (xS l6 18 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_3 :
    (eM l6 11 25 6 ⟨58,18158297592829575168,288230376218870923,6⟩
      (xS l6 58 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c08 :
    (eM l6 11 25 7 r08.1 r08.2).all l08.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r08.1 = [⟨27,18158297592829575168,201376907,5⟩,⟨24,18158297592829575168,83936395,5⟩,⟨18,18158297592829575168,67421323,5⟩,⟨58,18158297592829575168,288230376218870923,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f08_0
  · exact f08_1
  · exact f08_2
  · exact f08_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r09 : State × Nat := (⟨28,13834846348479037440,1342226571,5⟩,12681924843317493760)
def l09 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f09_0 :
    (eM l6 11 25 6 ⟨29,12681924843317493760,1879097483,5⟩
      (xS l6 29 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_1 :
    (eM l6 11 25 6 ⟨24,12681924843317493760,1359003787,5⟩
      (xS l6 24 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_2 :
    (eM l6 11 25 6 ⟨20,12681924843317493760,1343275147,5⟩
      (xS l6 20 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_3 :
    (eM l6 11 25 6 ⟨60,12681924843317493760,1152921505949073547,6⟩
      (xS l6 60 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c09 :
    (eM l6 11 25 7 r09.1 r09.2).all l09.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r09.1 = [⟨29,12681924843317493760,1879097483,5⟩,⟨24,12681924843317493760,1359003787,5⟩,⟨20,12681924843317493760,1343275147,5⟩,⟨60,12681924843317493760,1152921505949073547,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f09_0
  · exact f09_1
  · exact f09_2
  · exact f09_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r10 : State × Nat := (⟨26,13834846348479037440,1140899979,5⟩,13546615972176068608)
def l10 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f10_0 :
    (eM l6 11 25 6 ⟨27,13546615972176068608,1275117707,5⟩
      (xS l6 27 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_1 :
    (eM l6 11 25 6 ⟨24,13546615972176068608,1157677195,5⟩
      (xS l6 24 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_2 :
    (eM l6 11 25 6 ⟨18,13546615972176068608,1141162123,5⟩
      (xS l6 18 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_3 :
    (eM l6 11 25 6 ⟨58,13546615972176068608,288230377292611723,6⟩
      (xS l6 58 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c10 :
    (eM l6 11 25 7 r10.1 r10.2).all l10.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r10.1 = [⟨27,13546615972176068608,1275117707,5⟩,⟨24,13546615972176068608,1157677195,5⟩,⟨18,13546615972176068608,1141162123,5⟩,⟨58,13546615972176068608,288230377292611723,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f10_0
  · exact f10_1
  · exact f10_2
  · exact f10_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r11 : State × Nat := (⟨22,13834846348479037440,1077985419,5⟩,13816831949968244736)
def l11 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f11_0 :
    (eM l6 11 25 6 ⟨20,13816831949968244736,1079033995,5⟩
      (xS l6 20 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f11_1 :
    (eM l6 11 25 6 ⟨18,13816831949968244736,1078247563,5⟩
      (xS l6 18 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f11_2 :
    (eM l6 11 25 6 ⟨54,13816831949968244736,18014399587467403,6⟩
      (xS l6 54 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c11 :
    (eM l6 11 25 7 r11.1 r11.2).all l11.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r11.1 = [⟨20,13816831949968244736,1079033995,5⟩,⟨18,13816831949968244736,1078247563,5⟩,⟨54,13816831949968244736,18014399587467403,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f11_0
  · exact f11_1
  · exact f11_2
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r12 : State × Nat := (⟨62,13834846348479037440,4611686019501179019,6⟩,3152308032356220928)
def l12 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f12_0 :
    (eM l6 11 25 6 ⟨63,3152308032356220928,13835058056355954827,6⟩
      (xS l6 63 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_1 :
    (eM l6 11 25 6 ⟨60,3152308032356220928,5764607524108025995,6⟩
      (xS l6 60 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_2 :
    (eM l6 11 25 6 ⟨58,3152308032356220928,4899916395652890763,6⟩
      (xS l6 58 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_3 :
    (eM l6 11 25 6 ⟨54,3152308032356220928,4629700418010661003,6⟩
      (xS l6 54 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c12 :
    (eM l6 11 25 7 r12.1 r12.2).all l12.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r12.1 = [⟨63,3152308032356220928,13835058056355954827,6⟩,⟨60,3152308032356220928,5764607524108025995,6⟩,⟨58,3152308032356220928,4899916395652890763,6⟩,⟨54,3152308032356220928,4629700418010661003,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f12_0
  · exact f12_1
  · exact f12_2
  · exact f12_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r13 : State × Nat := (⟨28,18446549959700644864,268480651,5⟩,17293628454002230272)
def l13 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f13_0 :
    (eM l6 11 25 6 ⟨30,17293628454002230272,1342222475,5⟩
      (xS l6 30 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_1 :
    (eM l6 11 25 6 ⟨24,17293628454002230272,285257867,5⟩
      (xS l6 24 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_2 :
    (eM l6 11 25 6 ⟨20,17293628454002230272,269529227,5⟩
      (xS l6 20 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_3 :
    (eM l6 11 25 6 ⟨60,17293628454002230272,1152921504875327627,6⟩
      (xS l6 60 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c13 :
    (eM l6 11 25 7 r13.1 r13.2).all l13.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r13.1 = [⟨30,17293628454002230272,1342222475,5⟩,⟨24,17293628454002230272,285257867,5⟩,⟨20,17293628454002230272,269529227,5⟩,⟨60,17293628454002230272,1152921504875327627,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f13_0
  · exact f13_1
  · exact f13_2
  · exact f13_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r14 : State × Nat := (⟨28,16140724542637343744,805347467,5⟩,14987803036938929152)
def l14 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f14_0 :
    (eM l6 11 25 6 ⟨30,14987803036938929152,1879089291,5⟩
      (xS l6 30 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_1 :
    (eM l6 11 25 6 ⟨24,14987803036938929152,822124683,5⟩
      (xS l6 24 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_2 :
    (eM l6 11 25 6 ⟨20,14987803036938929152,806396043,5⟩
      (xS l6 20 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_3 :
    (eM l6 11 25 6 ⟨60,14987803036938929152,1152921505412194443,6⟩
      (xS l6 60 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c14 :
    (eM l6 11 25 7 r14.1 r14.2).all l14.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r14.1 = [⟨30,14987803036938929152,1879089291,5⟩,⟨24,14987803036938929152,822124683,5⟩,⟨20,14987803036938929152,806396043,5⟩,⟨60,14987803036938929152,1152921505412194443,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f14_0
  · exact f14_1
  · exact f14_2
  · exact f14_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r15 : State × Nat := (⟨25,16140724542637343744,570466443,5⟩,15996609354410492928)
def l15 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f15_0 :
    (eM l6 11 25 6 ⟨24,15996609354410492928,587243659,5⟩
      (xS l6 24 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f15_1 :
    (eM l6 11 25 6 ⟨27,15996609354410492928,704684171,5⟩
      (xS l6 27 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f15_2 :
    (eM l6 11 25 6 ⟨57,15996609354410492928,144115188646322315,6⟩
      (xS l6 57 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c15 :
    (eM l6 11 25 7 r15.1 r15.2).all l15.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r15.1 = [⟨24,15996609354410492928,587243659,5⟩,⟨27,15996609354410492928,704684171,5⟩,⟨57,15996609354410492928,144115188646322315,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f15_0
  · exact f15_1
  · exact f15_2
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r16 : State × Nat := (⟨21,16140724542637343744,539009163,5⟩,16131717343381554176)
def l16 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f16_0 :
    (eM l6 11 25 6 ⟨20,16131717343381554176,540057739,5⟩
      (xS l6 20 r16.2)).all l16.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f16_1 :
    (eM l6 11 25 6 ⟨53,16131717343381554176,9007199793750155,6⟩
      (xS l6 53 r16.2)).all l16.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c16 :
    (eM l6 11 25 7 r16.1 r16.2).all l16.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r16.1 = [⟨20,16131717343381554176,540057739,5⟩,⟨53,16131717343381554176,9007199793750155,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f16_0
  · exact f16_1
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r17 : State × Nat := (⟨61,16140724542637343744,2305843009750605963,6⟩,5611308613845124096)
def l17 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f17_0 :
    (eM l6 11 25 6 ⟨60,5611308613845124096,3458764514357452939,6⟩
      (xS l6 60 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_1 :
    (eM l6 11 25 6 ⟨63,5611308613845124096,11529215046605381771,6⟩
      (xS l6 63 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_2 :
    (eM l6 11 25 6 ⟨57,5611308613845124096,2449958197826461835,6⟩
      (xS l6 57 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_3 :
    (eM l6 11 25 6 ⟨53,5611308613845124096,2314850209005346955,6⟩
      (xS l6 53 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c17 :
    (eM l6 11 25 7 r17.1 r17.2).all l17.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r17.1 = [⟨60,5611308613845124096,3458764514357452939,6⟩,⟨63,5611308613845124096,11529215046605381771,6⟩,⟨57,5611308613845124096,2449958197826461835,6⟩,⟨53,5611308613845124096,2314850209005346955,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f17_0
  · exact f17_1
  · exact f17_2
  · exact f17_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r18 : State × Nat := (⟨28,4611544679697355776,3489693835,5⟩,3458623175072678912)
def l18 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f18_0 :
    (eM l6 11 25 6 ⟨24,3458623175072678912,3506471051,5⟩
      (xS l6 24 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_1 :
    (eM l6 11 25 6 ⟨20,3458623175072678912,3490742411,5⟩
      (xS l6 20 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_2 :
    (eM l6 11 25 6 ⟨12,3458623175072678912,3489697931,5⟩
      (xS l6 12 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_3 :
    (eM l6 11 25 6 ⟨60,3458623175072678912,1152921508096540811,6⟩
      (xS l6 60 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c18 :
    (eM l6 11 25 7 r18.1 r18.2).all l18.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r18.1 = [⟨24,3458623175072678912,3506471051,5⟩,⟨20,3458623175072678912,3490742411,5⟩,⟨12,3458623175072678912,3489697931,5⟩,⟨60,3458623175072678912,1152921508096540811,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f18_0
  · exact f18_1
  · exact f18_2
  · exact f18_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r19 : State × Nat := (⟨26,4611544679697355776,3288367243,5⟩,4323314303528603648)
def l19 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f19_0 :
    (eM l6 11 25 6 ⟨24,4323314303528603648,3305144459,5⟩
      (xS l6 24 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_1 :
    (eM l6 11 25 6 ⟨18,4323314303528603648,3288629387,5⟩
      (xS l6 18 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_2 :
    (eM l6 11 25 6 ⟨10,4323314303528603648,3288368267,5⟩
      (xS l6 10 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_3 :
    (eM l6 11 25 6 ⟨58,4323314303528603648,288230379440078987,6⟩
      (xS l6 58 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c19 :
    (eM l6 11 25 7 r19.1 r19.2).all l19.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r19.1 = [⟨24,4323314303528603648,3305144459,5⟩,⟨18,4323314303528603648,3288629387,5⟩,⟨10,4323314303528603648,3288368267,5⟩,⟨58,4323314303528603648,288230379440078987,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f19_0
  · exact f19_1
  · exact f19_2
  · exact f19_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r20 : State × Nat := (⟨22,4611544679697355776,3225452683,5⟩,4593530281186563072)
def l20 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f20_0 :
    (eM l6 11 25 6 ⟨20,4593530281186563072,3226501259,5⟩
      (xS l6 20 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f20_1 :
    (eM l6 11 25 6 ⟨18,4593530281186563072,3225714827,5⟩
      (xS l6 18 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f20_2 :
    (eM l6 11 25 6 ⟨54,4593530281186563072,18014401734934667,6⟩
      (xS l6 54 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c20 :
    (eM l6 11 25 7 r20.1 r20.2).all l20.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r20.1 = [⟨20,4593530281186563072,3226501259,5⟩,⟨18,4593530281186563072,3225714827,5⟩,⟨54,4593530281186563072,18014401734934667,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f20_0
  · exact f20_1
  · exact f20_2
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r21 : State × Nat := (⟨62,4611544679697355776,4611686021648646283,6⟩,3152308031685137408)
def l21 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f21_0 :
    (eM l6 11 25 6 ⟨60,3152308031685137408,5764607526255493259,6⟩
      (xS l6 60 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_1 :
    (eM l6 11 25 6 ⟨58,3152308031685137408,4899916397800358027,6⟩
      (xS l6 58 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_2 :
    (eM l6 11 25 6 ⟨54,3152308031685137408,4629700420158128267,6⟩
      (xS l6 54 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_3 :
    (eM l6 11 25 6 ⟨46,3152308031685137408,4611756390392823947,6⟩
      (xS l6 46 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c21 :
    (eM l6 11 25 7 r21.1 r21.2).all l21.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r21.1 = [⟨60,3152308031685137408,5764607526255493259,6⟩,⟨58,3152308031685137408,4899916397800358027,6⟩,⟨54,3152308031685137408,4629700420158128267,6⟩,⟨46,3152308031685137408,4611756390392823947,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f21_0
  · exact f21_1
  · exact f21_2
  · exact f21_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r22 : State × Nat := (⟨28,6917387688946701312,2952822923,5⟩,5764466184322024448)
def l22 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f22_0 :
    (eM l6 11 25 6 ⟨24,5764466184322024448,2969600139,5⟩
      (xS l6 24 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_1 :
    (eM l6 11 25 6 ⟨20,5764466184322024448,2953871499,5⟩
      (xS l6 20 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_2 :
    (eM l6 11 25 6 ⟨12,5764466184322024448,2952827019,5⟩
      (xS l6 12 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_3 :
    (eM l6 11 25 6 ⟨60,5764466184322024448,1152921507559669899,6⟩
      (xS l6 60 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c22 :
    (eM l6 11 25 7 r22.1 r22.2).all l22.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r22.1 = [⟨24,5764466184322024448,2969600139,5⟩,⟨20,5764466184322024448,2953871499,5⟩,⟨12,5764466184322024448,2952827019,5⟩,⟨60,5764466184322024448,1152921507559669899,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f22_0
  · exact f22_1
  · exact f22_2
  · exact f22_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r23 : State × Nat := (⟨25,6917387688946701312,2717941899,5⟩,6773272500854068224)
def l23 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f23_0 :
    (eM l6 11 25 6 ⟨24,6773272500854068224,2734719115,5⟩
      (xS l6 24 r23.2)).all l23.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f23_1 :
    (eM l6 11 25 6 ⟨57,6773272500854068224,144115190793797771,6⟩
      (xS l6 57 r23.2)).all l23.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c23 :
    (eM l6 11 25 7 r23.1 r23.2).all l23.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r23.1 = [⟨24,6773272500854068224,2734719115,5⟩,⟨57,6773272500854068224,144115190793797771,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f23_0
  · exact f23_1
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r24 : State × Nat := (⟨21,6917387688946701312,2686484619,5⟩,6908380489690911744)
def l24 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f24_0 :
    (eM l6 11 25 6 ⟨20,6908380489690911744,2687533195,5⟩
      (xS l6 20 r24.2)).all l24.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f24_1 :
    (eM l6 11 25 6 ⟨53,6908380489690911744,9007201941225611,6⟩
      (xS l6 53 r24.2)).all l24.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c24 :
    (eM l6 11 25 7 r24.1 r24.2).all l24.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r24.1 = [⟨20,6908380489690911744,2687533195,5⟩,⟨53,6908380489690911744,9007201941225611,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f24_0
  · exact f24_1
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r25 : State × Nat := (⟨61,6917387688946701312,2305843011898081419,6⟩,5611308612637168640)
def l25 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f25_0 :
    (eM l6 11 25 6 ⟨60,5611308612637168640,3458764516504928395,6⟩
      (xS l6 60 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_1 :
    (eM l6 11 25 6 ⟨57,5611308612637168640,2449958199973937291,6⟩
      (xS l6 57 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_2 :
    (eM l6 11 25 6 ⟨53,5611308612637168640,2314850211152822411,6⟩
      (xS l6 53 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_3 :
    (eM l6 11 25 6 ⟨45,5611308612637168640,2305878196270170251,6⟩
      (xS l6 45 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c25 :
    (eM l6 11 25 7 r25.1 r25.2).all l25.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r25.1 = [⟨60,5611308612637168640,3458764516504928395,6⟩,⟨57,5611308612637168640,2449958199973937291,6⟩,⟨53,5611308612637168640,2314850211152822411,6⟩,⟨45,5611308612637168640,2305878196270170251,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f25_0
  · exact f25_1
  · exact f25_2
  · exact f25_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r26 : State × Nat := (⟨26,8646769946060395520,2348843147,5⟩,8358539569891643392)
def l26 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f26_0 :
    (eM l6 11 25 6 ⟨24,8358539569891643392,2365620363,5⟩
      (xS l6 24 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_1 :
    (eM l6 11 25 6 ⟨18,8358539569891643392,2349105291,5⟩
      (xS l6 18 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_2 :
    (eM l6 11 25 6 ⟨10,8358539569891643392,2348844171,5⟩
      (xS l6 10 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_3 :
    (eM l6 11 25 6 ⟨58,8358539569891643392,288230378500554891,6⟩
      (xS l6 58 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c26 :
    (eM l6 11 25 7 r26.1 r26.2).all l26.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r26.1 = [⟨24,8358539569891643392,2365620363,5⟩,⟨18,8358539569891643392,2349105291,5⟩,⟨10,8358539569891643392,2348844171,5⟩,⟨58,8358539569891643392,288230378500554891,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f26_0
  · exact f26_1
  · exact f26_2
  · exact f26_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r27 : State × Nat := (⟨25,8646769946060395520,2315288715,5⟩,8502654757967762432)
def l27 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f27_0 :
    (eM l6 11 25 6 ⟨24,8502654757967762432,2332065931,5⟩
      (xS l6 24 r27.2)).all l27.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f27_1 :
    (eM l6 11 25 6 ⟨57,8502654757967762432,144115190391144587,6⟩
      (xS l6 57 r27.2)).all l27.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c27 :
    (eM l6 11 25 7 r27.1 r27.2).all l27.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r27.1 = [⟨24,8502654757967762432,2332065931,5⟩,⟨57,8502654757967762432,144115190391144587,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact f27_0
  · exact f27_1
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r28 : State × Nat := (⟨59,8646769946060395520,576460754585157771,6⟩,8212163785926120448)
def l28 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f28_0 :
    (eM l6 11 25 6 ⟨58,8212163785926120448,864691130736869515,6⟩
      (xS l6 58 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_1 :
    (eM l6 11 25 6 ⟨57,8212163785926120448,720575942661013643,6⟩
      (xS l6 57 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_2 :
    (eM l6 11 25 6 ⟨51,8212163785926120448,578712554398843019,6⟩
      (xS l6 51 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_3 :
    (eM l6 11 25 6 ⟨43,8212163785926120448,576469550678179979,6⟩
      (xS l6 43 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c28 :
    (eM l6 11 25 7 r28.1 r28.2).all l28.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r28.1 = [⟨58,8212163785926120448,864691130736869515,6⟩,⟨57,8212163785926120448,720575942661013643,6⟩,⟨51,8212163785926120448,578712554398843019,6⟩,⟨43,8212163785926120448,576469550678179979,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f28_0
  · exact f28_1
  · exact f28_2
  · exact f28_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r29 : State × Nat := (⟨62,1693212121501012992,13835058057429680267,6⟩,233975473488794624)
def l29 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f29_0 :
    (eM l6 11 25 6 ⟨60,233975473488794624,14987979562036527243,6⟩
      (xS l6 60 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_1 :
    (eM l6 11 25 6 ⟨58,233975473488794624,14123288433581392011,6⟩
      (xS l6 58 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_2 :
    (eM l6 11 25 6 ⟨54,233975473488794624,13853072455939162251,6⟩
      (xS l6 54 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_3 :
    (eM l6 11 25 6 ⟨46,233975473488794624,13835128426173857931,6⟩
      (xS l6 46 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c29 :
    (eM l6 11 25 7 r29.1 r29.2).all l29.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r29.1 = [⟨60,233975473488794624,14987979562036527243,6⟩,⟨58,233975473488794624,14123288433581392011,6⟩,⟨54,233975473488794624,13853072455939162251,6⟩,⟨46,233975473488794624,13835128426173857931,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f29_0
  · exact f29_1
  · exact f29_2
  · exact f29_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r30 : State × Nat := (⟨61,1693212121501012992,11529215048215986315,6⟩,387133045191480320)
def l30 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f30_0 :
    (eM l6 11 25 6 ⟨60,387133045191480320,12682136552822833291,6⟩
      (xS l6 60 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_1 :
    (eM l6 11 25 6 ⟨57,387133045191480320,11673330236291842187,6⟩
      (xS l6 57 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_2 :
    (eM l6 11 25 6 ⟨53,387133045191480320,11538222247470727307,6⟩
      (xS l6 53 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_3 :
    (eM l6 11 25 6 ⟨45,387133045191480320,11529250232588075147,6⟩
      (xS l6 45 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c30 :
    (eM l6 11 25 7 r30.1 r30.2).all l30.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r30.1 = [⟨60,387133045191480320,12682136552822833291,6⟩,⟨57,387133045191480320,11673330236291842187,6⟩,⟨53,387133045191480320,11538222247470727307,6⟩,⟨45,387133045191480320,11529250232588075147,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f30_0
  · exact f30_1
  · exact f30_2
  · exact f30_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r31 : State × Nat := (⟨59,1693212121501012992,9799832791305715851,6⟩,1258605961366737920)
def l31 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f31_0 :
    (eM l6 11 25 6 ⟨58,1258605961366737920,10088063167457427595,6⟩
      (xS l6 58 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_1 :
    (eM l6 11 25 6 ⟨57,1258605961366737920,9943947979381571723,6⟩
      (xS l6 57 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_2 :
    (eM l6 11 25 6 ⟨51,1258605961366737920,9802084591119401099,6⟩
      (xS l6 51 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_3 :
    (eM l6 11 25 6 ⟨43,1258605961366737920,9799841587398738059,6⟩
      (xS l6 43 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c31 :
    (eM l6 11 25 7 r31.1 r31.2).all l31.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r31.1 = [⟨58,1258605961366737920,10088063167457427595,6⟩,⟨57,1258605961366737920,9943947979381571723,6⟩,⟨51,1258605961366737920,9802084591119401099,6⟩,⟨43,1258605961366737920,9799841587398738059,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact f31_0
  · exact f31_1
  · exact f31_2
  · exact f31_3
end C3Rank11
end
section
namespace C3Rank11
open SFE SPL SPP
def r32 : State × Nat := (⟨55,1693212121501012992,9259400836021256331,6⟩,1663938723923104768)
def l32 : List Nat := []
open SFS
set_option maxHeartbeats 600000000 in
theorem f32_0 :
    (eM l6 11 25 6 ⟨54,1663938723923104768,9277415234530738315,6⟩
      (xS l6 54 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f32_1 :
    (eM l6 11 25 6 ⟨53,1663938723923104768,9268408035275997323,6⟩
      (xS l6 53 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f32_2 :
    (eM l6 11 25 6 ⟨51,1663938723923104768,9261652635834941579,6⟩
      (xS l6 51 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c32 :
    (eM l6 11 25 7 r32.1 r32.2).all l32.contains = true := by
  apply byChildren
  intro t ht
  rw [show next l6 r32.1 = [⟨54,1663938723923104768,9277415234530738315,6⟩,⟨53,1663938723923104768,9268408035275997323,6⟩,⟨51,1663938723923104768,9261652635834941579,6⟩] from by decide +kernel] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact f32_0
  · exact f32_1
  · exact f32_2
end C3Rank11
end
section
namespace C3Rank11
open C3Rows C3Stem SnakeCross3PortColor
def table : List (Node × List Nat) := [
  (r00,l00),
  (r01,l01),
  (r02,l02),
  (r03,l03),
  (r04,l04),
  (r05,l05),
  (r06,l06),
  (r07,l07),
  (r08,l08),
  (r09,l09),
  (r10,l10),
  (r11,l11),
  (r12,l12),
  (r13,l13),
  (r14,l14),
  (r15,l15),
  (r16,l16),
  (r17,l17),
  (r18,l18),
  (r19,l19),
  (r20,l20),
  (r21,l21),
  (r22,l22),
  (r23,l23),
  (r24,l24),
  (r25,l25),
  (r26,l26),
  (r27,l27),
  (r28,l28),
  (r29,l29),
  (r30,l30),
  (r31,l31),
  (r32,l32)]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem root_list : stems.length = 33 ∧
    stems.all (fun v => (table.map Prod.fst).contains v) = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem checked : table.all (fun p => (below p.1).all p.2.contains) = true := by
  simp only [table,List.all_cons,List.all_nil,below,Bool.and_self,
    c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32]
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem routed : table.all (fun p => p.2.all bank.contains) = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank11_outside : Outside25 11 := by
  intro m hm absent x y z mark _
  exfalso
  obtain ⟨v,hv,mem⟩ := from_root hm
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp root_list.2 v hv)
  obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp hit
  have localMem : m ∈ l := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked (t,l) ht) m mem)
  exact (show m ∉ bank from absent) (List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp routed (t,l) ht) m localMem))
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank11_remaining : Remaining 25 11 :=
  remaining25_of_outside rank11_outside
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem rank11_closed : C3Banks.Ranked 25 11 :=
  ranked_of_rows (rows_of_remaining rank11_remaining)
end C3Rank11
end

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H3 := by
  intro s q inj rel _ a b c d total hb hc seq ac _ _ rank _ _
  let p : Fin 52 → Bool × SnakeCut.Word 6 := fun i => (s i, q i)
  have good : C3Banks.Good p := by
    refine ⟨?_,rel⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  have side : s 0 = false ∧ SnakeOneCrossing.sideSequence p =
      List.replicate a false ++ List.replicate (b+1) true ++
      List.replicate (c+1) false ++ List.replicate (d+1) true := by
    rw [List.ofFn_succ, List.replicate_succ, List.cons_append,
      List.cons_append, List.cons_append, List.cons.injEq] at seq
    exact seq
  have win := SnakeCross3Completion.windows p a b c d (by
    change SnakeOneCrossing.sideSequence p = List.replicate a (s 0) ++
      List.replicate (b+1) (!(s 0)) ++ List.replicate (c+1) (s 0) ++
      List.replicate (d+1) (!(s 0))
    rw [side.1]
    exact side.2)
  have cover : C3Stem.Outside25 (min a c) := by
    by_cases low : min a c ≤ 8
    · exact C3Low.low_outside low
    have cases : min a c = 9 ∨ min a c = 10 ∨ min a c = 11 := by omega
    rcases cases with h | h | h
    · rw [h]; exact C3Rank09.rank09_outside
    · rw [h]; exact C3Rank10.rank10_outside
    · rw [h]; exact C3Rank11.rank11_outside
  exact C3Rows.ranked_of_rows (C3Rows.rows_of_remaining
    (C3Stem.remaining25_of_outside cover)) p good win ac rfl (by omega)
