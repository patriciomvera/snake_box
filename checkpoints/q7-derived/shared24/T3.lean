import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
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
    if jointBudget c edges (s.selected ||| s.free) && extraBudget c r av && enoughFast c r av then (companions c r av).map (fun m => s.selected ||| m) else []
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
    have ob := fit o.root (by simp)
    have oalt := induced_alternates o.induced ob.1 (fun v h => (fit v (by simp [h])).1)
    have oalt' : Alternates (!color o.root) ((o.root::o.suffix).map color) := by
      change (color o.root = !(!color o.root)) ∧ _
      exact ⟨by simp,oalt⟩
    have joint := prefix_pool_sound trace prefixBits fit sub len nd alt oalt'
    simp only [List.length_nil,eM,joint,budget,goodInterior,Bool.and_self,if_true,drawn,Nat.or_zero]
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
namespace C3Sat
open C3Rows SnakeCross3PortColor
abbrev Key := Nat × Nat × Nat × Nat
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
end C3Sat
end
section
namespace C3Joint
open SnakeCut SnakeOneCrossing SPP SnakePairSecond SnakePairCounts
  SnakePairPacking SnakePairRoute SnakePairTail SPL SnakeCross3PortColor
  LeftToSolvePilot
def clip (c : Config) (x f : Nat) := f &&& (c.all ^^^ c.adj[x]!)
def Fits (f : Nat) (xs : List Nat) := ∀ v ∈ xs, v<64 ∧ f.testBit v = true
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem enough {xs : List Nat} {f : Nat} (nd : xs.Nodup) (fit : Fits f xs) :
    xs.length ≤ popBytes 8 f := by
  rw [popBytes_exact,countBits,List.countP_eq_length_filter]
  exact nd.length_le_of_subset (fun v hv =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (fit v hv).1,(fit v hv).2⟩)
end C3Joint
end
section
namespace C3Extra
open C3Sat C3Rows C3Joint SnakeCross3PortColor SnakePairParity LeftToSolvePilot
def live (m d : Nat) : List Key :=
  (candidates m).filter fun (_,_,y,z) => d.testBit y == d.testBit z
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem live_mem {n s m x y z d : Nat} (mark : Marked n s m x y z) (ok : cutOK m d = true) :
    (m,x,y,z) ∈ live m d :=
  List.mem_filter.mpr ⟨ports_covered mark,beq_iff_eq.mpr (connected mark ok)⟩
end C3Extra
end
namespace C24Far
open SnakeCut SnakeOneCrossing SPP SnakePairSecond SnakePairCounts
  SnakePairPacking SnakePairRoute SnakePairTail SPL SnakeCross3PortColor
  LeftToSolvePilot C3Joint C3Sat C3Extra C3Rows

private theorem rev {x y : Nat} (h : singleFlip 6 x y = false) :
    singleFlip 6 y x = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨i,hi,mv⟩ := List.any_eq_true.mp e
  have q := beq_iff_eq.mp mv
  change y ^^^ (1 <<< i) = x at q
  have r : x ^^^ (1 <<< i) = y := by rw [←q,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  have t : singleFlip 6 x y = true := List.any_eq_true.mpr ⟨i,hi,beq_iff_eq.mpr r⟩
  exact Bool.false_ne_true (h.symm.trans t)

private theorem head {x : Nat} {xs : List Nat} (p : InducedSuffix x xs) :
    ∃ a, ∀ u ∈ xs, u ≠ a → singleFlip 6 x u = false := by
  cases xs with
  | nil => exact ⟨x,by simp⟩
  | cons y ys =>
    refine ⟨y,fun u hu ne => p.2.1 u ?_⟩
    exact (List.mem_cons.mp hu).resolve_left ne

private theorem last {x : Nat} {xs : List Nat} (p : InducedSuffix x xs) :
    ∃ a, ∀ u ∈ x::xs, u ≠ a → singleFlip 6 (xs.getLastD x) u = false := by
  induction xs generalizing x with
  | nil => exact ⟨x,by simp⟩
  | cons y ys ih =>
    cases ys with
    | nil =>
      refine ⟨x,fun u hu ne => ?_⟩
      have e : u=y := List.mem_singleton.mp ((List.mem_cons.mp hu).resolve_left ne)
      subst u
      rw [List.getLastD_cons,List.getLastD_nil]
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨i,hi,mv⟩ := List.any_eq_true.mp h
      have q := beq_iff_eq.mp mv
      change y ^^^ (1 <<< i) = y at q
      have r := congrArg (fun z => y ^^^ z) q
      simp [←Nat.xor_assoc,Nat.shiftLeft_eq] at r
    | cons z zs =>
      obtain ⟨a,ha⟩ := ih p.2.2
      refine ⟨a,fun u hu ne => ?_⟩
      rw [List.getLastD_cons]
      rcases List.mem_cons.mp hu with rfl | h
      · apply rev
        apply p.2.1
        rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast (by simp),Option.getD_some]
        exact List.getLast_mem _
      · exact ha u h ne

theorem far_bound {x f z : Nat} {xs ys : List Nat}
    (hx : x<64) (hz : z<64) (pa : InducedSuffix x xs) (pb : InducedSuffix z ys)
    (nd : (x::(xs ++ ys)).Nodup) (fit : Fits f (xs ++ ys))
    (sep : ∀ u ∈ x::xs, ∀ v ∈ ys, singleFlip 6 u v=false)
    (away : ∀ u ∈ xs, singleFlip 6 z u=false) :
    xs.length+ys.length ≤ 3 + popBytes 8 (trim z (trim (xs.getLastD x) (trim x f))) := by
  obtain ⟨a,ha⟩ := head pa
  obtain ⟨b,hb⟩ := last pa
  obtain ⟨c,hc⟩ := head pb
  let y := xs.getLastD x
  have hy : y ∈ x::xs := by
    rw [show y=(x::xs).getLastD x from List.getLastD_cons.symm,
      List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast (by simp),Option.getD_some]
    exact List.getLast_mem _
  have bound : y<64 := by
    rcases List.mem_cons.mp hy with e|h
    · exact e.symm ▸ hx
    exact (fit _ (List.mem_append_left _ h)).1
  let far := trim z (trim y (trim x f))
  rw [popBytes_exact,countBits,List.countP_eq_length_filter,←List.length_append]
  change _ ≤ [a,b,c].length + ((List.range 64).filter far.testBit).length
  rw [←List.length_append]
  apply (List.nodup_cons.mp nd).2.length_le_of_subset
  intro u hu
  by_cases h : u ∈ [a,b,c]
  · exact List.mem_append_left _ h
  simp at h
  obtain ⟨lt,bit⟩ := fit u hu
  apply List.mem_append_right
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr lt,?_⟩
  rcases List.mem_append.mp hu with l|r
  · exact remains_free hz lt (remains_free bound lt (remains_free hx lt bit (ha u l h.1))
      (hb u (List.mem_cons_of_mem _ l) h.2.1)) (away u l)
  · exact remains_free hz lt (remains_free bound lt (remains_free hx lt bit (sep x (by simp) u r))
      (sep y hy u r)) (hc u r h.2.2)


open SnakeCut SnakeOneCrossing SPP SnakePairSecond SnakePairCounts
  SnakePairPacking SnakePairRoute SnakePairTail SPL SnakeCross3PortColor
  LeftToSolvePilot
open C3Joint C3Sat C3Extra C3Rows
def finish (c : Config) : Nat → Nat → Nat → Bool
| 0,_,_ => true
| n+1,x,f => decide (n+1 ≤ 1 + popBytes 8 (clip c x f)) && (List.range 6).any fun i =>
  let v := x ^^^ 2^i
  f.testBit v && finish c n v (clip c x f)

def joint (lo : Nat) (c : Config) (y z : Nat) : Nat → Nat → Nat → Bool
| 0,x,_ => x == y
| n+1,x,f =>
  if x == y then finish c (n+1) z (clip c x f)
  else decide (lo ≤ n) && f.testBit y && decide (n+1 ≤ 3 + popBytes 8 (clip c z (clip c y (clip c x f)))) && (List.range 6).any fun i =>
    let v := x ^^^ 2^i
    f.testBit v && !c.adj[z]!.testBit v && joint lo c y z n v (clip c x f)

theorem tail_sound {x f : Nat} {xs : List Nat} (path : Tail x f xs) :
    finish cfg xs.length x f = true := by
  induction path with
  | nil => rfl
  | @cons x f v xs i hi hx step good rest ih =>
    have size : xs.length + 1 ≤ 1 + popBytes 8 (clip cfg x f) := by
      have a := enough (List.nodup_cons.mp good.1).2 (SnakeForestJointBudget.tail_fits rest)
      rw [Nat.add_comm]
      exact Nat.add_le_add_left a 1
    rw [List.length_cons,finish,decide_eq_true size,Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    simp only [←step,(good.2.1 v (by simp)).2,Bool.true_and]
    exact ih

theorem joint_sound {lo x f z : Nat} {xs ys : List Nat}
    (hx : x<64) (hz : z<64) (pa : InducedSuffix x xs) (pb : InducedSuffix z ys)
    (nd : (x::(xs ++ ys)).Nodup) (fit : Fits f (xs ++ ys))
    (sep : ∀ u ∈ x::xs, ∀ v ∈ ys, singleFlip 6 u v=false)
    (away : ∀ u ∈ xs, singleFlip 6 z u=false) (lower : lo ≤ ys.length) :
    joint lo cfg (xs.getLastD x) z (xs.length+ys.length) x f = true := by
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
    have size := far_bound hx hz pa pb nd fit sep away
    rw [List.length_cons,Nat.succ_add] at size
    rw [List.length_cons,Nat.succ_add,joint,if_neg (by simpa using ne),
      decide_eq_true (show lo ≤ vs.length + ys.length by omega),Bool.true_and,(fit _ (List.mem_append_left ys last)).2,decide_eq_true (show vs.length + ys.length + 1 ≤ 3 + popBytes 8 (clip cfg z (clip cfg ((v::vs).getLastD x) (clip cfg x f))) from size),Bool.true_and,Bool.true_and]
    obtain ⟨i,hi,move⟩ := List.any_eq_true.mp pa.1
    have step : x ^^^ 2^i = v := by simpa [Nat.shiftLeft_eq] using (beq_iff_eq.mp move)
    apply List.any_eq_true.mpr
    refine ⟨i,hi,?_⟩
    simp only [step,head.2,neighbors_exact hz,away v (by simp),Bool.not_false,Bool.true_and,
      List.getLastD_cons]
    exact recOK

def possible (lo m x y z : Nat) :=
  joint lo l6 y z 24 x ((l6.all ^^^ m) ||| oneBit y)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
private theorem path {k : Nat} {a : Fin (k+1) → Word 6} (oa : Ordered (@wordAdj 6) a) :
    InducedSuffix (pack (a 0)) ((q7Segment a 0 k).map pack) := by
  apply packed_suffix
  simpa [getW] using ordered_segment oa k 0 (by omega)
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 25000 in
theorem exclude {lo m x y z : Nat} (cert : possible lo m x y z = false) :
    LightExcluded lo 24 m x y z := by
  intro k hk mk small a b oa ob hx hy hz ha hb apart
  subst x y z
  let f := (cfg.all ^^^ m) ||| oneBit (pack (a (Fin.last k)))
  let xs := (q7Segment a 0 k).map pack
  let ys := (q7Segment b 0 (24-k)).map pack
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
  have ok := joint_sound (pack_lt _) (pack_lt _) (path oa) (path ob) nd fit sep away (show lo ≤ ys.length by simp [ys,q7Segment]; omega)
  rw [List.getLastD_map,last,show (q7Segment a 0 k |>.map pack).length +
      (q7Segment b 0 (24-k) |>.map pack).length = 24 by simp [q7Segment]; omega] at ok
  unfold f cfg at ok
  rw [configure6_exact] at ok
  exact Bool.false_ne_true (cert.symm.trans ok)
open SnakePairParity
def parityRoom (lo m x y z : Nat) : Bool :=
  (if lo = 12 then [12] else if lo = 0 then [2,3,24] else [2,3]).any fun k =>
    (color y == (if k%2=0 then color x else !color x)) && splitFits m x y z k (24-k)

theorem sameRoom {k j m x y z : Nat} (hk : k ≤ 24) (hj : j ≤ 24)
    (p : k%2 = j%2) (e : k = 24 ↔ j = 24) (f : splitFits m x y z k (24-k) = true) :
    splitFits m x y z j (24-j) = true := by
  apply List.all_eq_true.mpr
  intro u hu
  have g := of_decide_eq_true (List.all_eq_true.mp f u hu)
  apply decide_eq_true
  simp only [colorCapacity, colorNeed] at g ⊢
  split_ifs at * <;> omega

theorem roomSound {lo m x y z : Nat} (fit : FitsRoot lo 24 m x y z) :
    parityRoom lo m x y z = true := by
  obtain ⟨k,h,mk,loK,c,f⟩ := fit
  let j := if lo = 12 then 12 else if k=24 then 24 else if k%2=0 then 2 else 3
  have p : k%2 = j%2 := by unfold j; split_ifs <;> omega
  have e : k=24 ↔ j=24 := by unfold j; split_ifs <;> omega
  have hj : j ≤ 24 := by unfold j; split_ifs <;> omega
  refine List.any_eq_true.mpr ⟨j,?_,Bool.and_eq_true_iff.mpr ⟨?_,sameRoom h hj p e f⟩⟩
  · unfold j; split_ifs <;> simp <;> omega
  · rw [← p]; exact beq_iff_eq.mpr c
def accepted (lo m d : Nat) := cutOK m d && (live m d).all
  (fun (_,x,y,z) => !parityRoom lo m x y z || !possible lo m x y z)

theorem applyCheck {lo m d x y z s : Nat} (cert : accepted lo m d = true)
    (bound : lo ≤ s) (mark : Marked 24 s m x y z) : LightExcluded s 24 m x y z := by
  obtain ⟨ok,checks⟩ := Bool.and_eq_true_iff.mp cert
  have h : (!parityRoom lo m x y z || !possible lo m x y z) = true :=
    List.all_eq_true.mp checks (m,x,y,z) (live_mem (d:=d) mark ok)
  have small : LightExcluded lo 24 m x y z := by
    by_cases fit : FitsRoot lo 24 m x y z
    · rw [roomSound fit,Bool.not_true,Bool.false_or] at h
      exact exclude (by simpa using h : possible lo m x y z = false)
    · exact light_of_impossible fit
  intro k hk mk hr
  exact small k hk mk (Nat.le_trans bound hr)
end C24Far
section
namespace C3Affine
open C3Rows SnakeCut SnakeOneCrossing SnakePairPacking SnakePairSymmetry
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
namespace C3Rank12
open SFE SPL SPP SFS
  SnakeForestCert C3Rows
abbrev Node := State × Nat
def front : Nat → Node → List Node
| 0,v => [v]
| k+1,v => (next l6 v.1).flatMap fun t => front k (t,xS l6 t.x v.2)
def stems := front 7 (starting l6,startAvailable l6)
end C3Rank12
end
section
namespace C3Low
open C3Affine C3Rows SnakeCross3PortColor C24Far
def bank240 : List (Nat × Nat) := [(43671726726631563,1044697227),(43671864165585035,1044697227),(43679423308025995,1044697227),(43679560746979467,1044697227),(43697085976187019,43628624197484683),(47036369747362955,1045480587),(47070454607824011,1045480587),(47074837034992779,47006323716685963)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank240 : bank240.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank248 : List (Nat × Nat) := [(57182525608743051,57139421316960395),(57190222190137483,57139421316960395),(80692268418482379,76751618744271051),(93218177395511435,18050064962605195),(93219225367531659,18065406585786507),(93219276907139211,18065458125394059),(111215964702675083,111182618576584843),(111221597432762507,508874891)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank248 : bank248.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2416 : List (Nat × Nat) := [(111221597569074315,645186699),(111221597703029899,779142283),(111221597835412619,911525003),(111221597968584843,1044697227),(111221597969368203,1045480587),(111223796456018059,508874891),(111223796991840395,1044697227),(111251080355287179,111182618576584843)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2416 : bank2416.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2424 : List (Nat × Nat) := [(116158115484025035,76751618744271051),(118513559084778635,1045480587),(118569480853161099,118500967534854283),(120765341718594699,1045480587),(120821279592857739,120752766274551947),(120821280666584203,120752767348277387),(120821281606108299,120752768287801483),(129230208593073291,129212410248594571)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2424 : bank2424.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2432 : List (Nat × Nat) := [(129237920623415435,129202530092896395),(129246699536568459,129211309006049419),(129247747508588683,129197015354888331),(129247799048196235,129197015354888331),(129248075501835403,129248075230250123),(129300575323988107,129197015072546955),(224771187139440843,4503806325846219),(224771189284827339,220267383497978059)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2432 : bank2432.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2440 : List (Nat × Nat) := [(224772269454684363,4503806325846219),(224772271600070859,220268465813221579),(224803075107341515,4688526628111563),(224803075373679819,4688526894449867),(255973387672786059,255973387401200779),(255973387674883211,255973387401200779),(259710352815837387,259710350466765003),(260098495739883723,4503806325846219)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2440 : bank2440.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2448 : List (Nat × Nat) := [(260098497885270219,255594692098420939),(260273302735704267,220866805995950283),(260273302769258699,220866803680694475),(260273303305081035,39406499893891275),(260273303543103691,220866806803349707),(263755746042491019,216454257599361163),(263755746042499211,216454257599369355),(263775264487805067,47305597054652555)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2448 : bank2448.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2456 : List (Nat × Nat) := [(263775401660420235,47287798443835531),(263775401926758539,216487605839368331),(263801790608475275,216513994521085067),(263826097606799499,216454257599361163),(264883829906379915,264883829632697483),(264901284387132555,264883348603700363),(264901284653470859,264883348596360331),(264945402557535371,264945402283852939)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2456 : bank2456.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2464 : List (Nat × Nat) := [(268305321515324555,268300631339470987),(269280365120868555,52917367495479499),(269293507721577675,52917315956655307),(272095252326928587,55169098589688011),(277688484905382091,277534536097624267),(277724682605842635,277724680256770251),(584126979676344459,584074065679253643),(623497122017232011,623497121206682763)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2464 : bank2464.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2472 : List (Nat × Nat) := [(623531206877693067,623531206067143819),(651653552853533835,645186699),(651653553119872139,911525003),(651661249434928267,645186699),(651661249701266571,911525003),(651678704182019211,645186699),(651678704448357515,911525003),(651680974055444619,651628060058353803)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2472 : bank2472.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2480 : List (Nat × Nat) := [(658382564281861259,911525003),(659015866404614283,649937817367261323),(660352889118835851,911525003),(669686576471643275,669633662474552459),(669688638055945355,669633662474552459),(669695372564664459,669642458567573643),(678112132312912011,81384889422762123),(694974311354647691,694974310544098443)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2480 : bank2480.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2488 : List (Nat × Nat) := [(695044662348787851,649937816294568075),(695044663421481099,649937817367261323),(695818736184378507,911525003),(696100193981219979,911525003),(696147353076285579,696087618671132811),(772708479780820107,772703789604966539),(808735215215481995,808730525039628427),(840260343888643211,57538407335051)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2488 : bank2488.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank2496 : List (Nat × Nat) := [(840260412607075467,840255722431221899),(840260412608119947,4693129725067),(856978261418468555,856978260612105419),(856978263565944011,856978260612105419),(1228958730221044875,779142283),(1246136383201920139,18061059813328011),(1246153786409403531,18014691346400395),(1252895991441707147,1234830723100233867)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank2496 : bank2496.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24104 : List (Nat × Nat) := [(1255974538367247499,15393934582923),(1264146402824717451,42282417161355),(1264155181737870475,51061330314379),(1264216754389025931,112633981469835),(1264424577286587531,779142283),(1282147313156932747,1282136318040654987),(1282151711169881227,1282136317805764747),(1282151711201338507,15393934582923)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24104 : bank24104.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24112 : List (Nat × Nat) := [(1282151728380420235,1282136318037762187),(1282151729453899915,1282136319111241867),(1282164905342977163,1282118519696180363),(1282169303118172299,1282118519424864395),(1282169320264487051,1282118519391309963),(1282169322411954315,1282118521538777227),(1282169526452277387,1282169526217134219),(1282239673976262795,1282118521538777227)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24112 : bank24112.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24120 : List (Nat × Nat) := [(1345765056877470859,144130582955205771),(1750522859696997515,18014691228959883),(1750556944557458571,18014691228959883),(1804565024416777355,645186699),(1804578357135851659,1804536077477789835),(1804578358109176971,42282417161355),(1804582736861906059,645186699),(1804648709673485451,112633981469835)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24120 : bank24120.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24128 : List (Nat × Nat) := [(1822597135370339467,1822597134797816971),(2349514873345724555,2349514873139941515),(2349522569927118987,2349522569721335947),(2381038008650748043,508874891),(2387803166257500299,508874891),(2399061186575650955,2323893074142744715),(2417066806171979915,2417066805966196875),(2435081189110879371,2435081188839294091)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24128 : bank24128.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24136 : List (Nat × Nat) := [(2498686699829236875,2498668763772126347),(2561814197863224459,2561814197591639179),(2561814197865321611,2561814197591639179),(2565975574494597323,2526569075406033099),(2569616212117196939,31149725618315),(2889946828076535947,2889946828072079499),(2893311333859640459,2893311333854397579),(2925412675695726731,2310671326353870987)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24136 : bank24136.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24144 : List (Nat × Nat) := [(2928777181277504651,577898174979556491),(2957503159103440011,2305878692413621387),(2957503159369778315,2305878692679959691),(2964858874543517835,649937816294568075),(2964858875616211083,649937817367261323),(2965914423322264715,2314850707562611851),(2967094047081006219,2314903331852550283),(2979735009738674315,2907671900962738315)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24144 : bank24144.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24152 : List (Nat × Nat) := [(2992964607986159755,614741349611393163),(2992964608521982091,2378223259180126347),(2997465871687143563,2382724522345287819),(2997467933271445643,2382726583929589899),(3000817183129388171,649938176831440011),(3001943082902275211,3001942722125022347),(3001958476065064075,2929600354575500427),(3001961776495759499,2929622707391729803)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24152 : bank24152.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24160 : List (Nat × Nat) := [(3001969470778691723,3001969110001438859),(3001971669801947275,2929626742451916939),(3001988164573496459,2929649095268140171),(3009298936888344715,649377066197762187),(3198443385371545739,3180428643260223627),(3534873192071201931,3530932542389650571),(3534881988164223115,3530941338482671755),(3534884049748525195,3530943400066973835)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24160 : bank24160.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24168 : List (Nat × Nat) := [(3570339039136744587,3530932542389650571),(3570347835229765771,3530941338482671755),(3570349896814067851,3530943400066973835),(4056365868908594315,4038351178336093323),(4110110203384743051,4110109705168536715),(4110390578849825931,4110390080633619595),(4693678181567475851,508866699),(4694241131518800011,4620764067734270091)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24168 : bank24168.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24176 : List (Nat × Nat) := [(4711660368358068363,4629700417981567115),(4740933835274862795,4740883034401685707),(4740933835274895499,4740883034401718411),(4740951290021953739,4740883034401685707),(4740951290021986443,4740883034401718411),(4741072373739962571,4740883034401685707),(4741073456189161675,4741073455481372875),(4741089828487053515,4740883034401685707)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24176 : bank24176.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24184 : List (Nat × Nat) := [(4847752473735352523,4630826319998111947),(4856196653783470283,225370334590685387),(4856723406034333899,225743140382863563),(4856724488349577419,4630826319729684683),(4856724488618004683,4630826319998111947),(4856759466297938123,225933147105153227),(4858448451482964171,225370334825566411),(5195863575638605963,584106896409264267)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24184 : bank24184.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24192 : List (Nat × Nat) := [(5199207239672705163,4622734392573603979),(5199207239688433803,576472847384359051),(5209287287618192523,4629700417598571659),(5217168587312096459,5217168586505733323),(5263417570017706123,651660890788364427),(5270138882297737355,658382203068395659),(5270138882834604171,658382203605262475),(5270701883654452363,4620764067734270091)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24192 : bank24192.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24200 : List (Nat × Nat) := [(5270701883755114635,4620764067734270091),(5270701883757211787,649937816294568075),(5270701883788407947,4620764067734270091),(5272672208491426955,4620764067734270091),(5272944887509070987,4620764067734270091),(5281381389880574091,5281328475883487371),(5281414150855107723,4629788584569774219),(5281414153002583179,4629788586717249675)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24200 : bank24200.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24208 : List (Nat × Nat) := [(5288169550679942283,4711697803058913419),(5298883468622856331,72339071790514315),(5305604780902887563,648811916421279883),(5305604781439754379,648811916958146699),(5306730630578479243,5261694496865820811),(5306730680742621323,649937816261013643),(5306730681044607115,649937816562999435),(5306730681279488139,649937816797880459)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24208 : bank24208.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24216 : List (Nat × Nat) := [(5306730682118086795,649937816557494411),(5307847784623550603,5235505417074028683),(5307847785160417419,5235505417610895499),(5838119170439431307,779142283),(5839803624233141387,42282417161355),(5840081798695011467,779142283),(5840722798354661515,5836782148673110155),(5840726921523265675,5836786271841714315)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24216 : bank24216.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24224 : List (Nat × Nat) := [(5849628585404428491,5836665119974650059),(5849628841865421963,5849613448702632075),(5849766005047587019,12948055859163339),(5849766007161516235,12948057973092555),(5849767123869528267,5836665119974650059),(5849768204070842571,12948055859163339),(5849768206184771787,12948057973092555),(5857822126751401099,5857775741104604299)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24224 : bank24224.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24232 : List (Nat × Nat) := [(5867642966734041291,5867627573571252427),(5867779306175885515,5867627573571252427),(5867781505199141067,5867627573571252427),(5875625695902990475,5836782149116919947),(5875629819071594635,5836786272285524107),(5875830222228849803,40083393905803),(5875840925287351435,50786452407435),(5876188645420204171,5836782148673110155)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24232 : bank24232.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24240 : List (Nat × Nat) := [(5876192768588808331,5836786271841714315),(5885094432469971147,5836665119974650059),(5885094688930964619,5885079295768174731),(5885231852113129675,48413902924705995),(5885231854227058891,48413905038635211),(5885232970935070923,5836665119974650059),(5885234051136385227,48413902924705995),(5885234053250314443,48413905038635211)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24240 : bank24240.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24248 : List (Nat × Nat) := [(5957492030899795083,5813373544054173835),(5957499727481189515,5813373544054173835),(5965769996247519435,5965580656909242571),(5965771078579278027,5965580656909242571),(6009644893444796619,6009490961816907979),(6019103184397829259,5980822587565180043),(6019663935327995019,40083393905803),(6026957820715626699,5981921618283491531)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24248 : bank24248.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24256 : List (Nat × Nat) := [(6029209603349442763,48413905038635211),(6029345942791286987,48413905038635211),(6348503605268742283,5769181786270892171),(6352075917523722379,6341097963935277195),(6352128744278503563,5775655897179402379),(6362207692713411723,5782639720549893259),(6362222003357012107,6362178899065229451),(6362225284899456139,5782621922205418635)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24256 : bank24256.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24264 : List (Nat × Nat) := [(6383969452334284939,5769181786270892171),(6388104577103732875,6341097963935277195),(6414579922709300363,6414579922165089419),(6415987299623141515,5836665119848038539),(6415989498646397067,5836665119848038539),(6416057599647842443,5836735780649992331),(6416262177513309323,40083393905803),(6416270956426462347,6416235291018036363)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24264 : bank24264.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24272 : List (Nat × Nat) := [(6416542550964880523,6416542550420669579),(6423834512044892299,6413137964708176011),(6423834513118371979,6413137965787160715),(6423904812069593227,6414334525422477451),(6423938898960089227,5837861680521183371),(6451453146688684171,5836665119848038539),(6451455345711939723,5836665119848038539),(6451523446713385099,5836735780649992331)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24272 : bank24272.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24280 : List (Nat × Nat) := [(6459300359110434955,6413137964708176011),(6459300360183914635,6413137965787160715),(6459370659135135883,6414334525422477451),(6459404746025631883,5837861680521183371),(6459863172697596043,6414264226470469771),(6459933471649603723,6414334525422477451),(6460700038485288075,623753445358216331),(6460700038486074507,623753445358216331)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24280 : bank24280.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24288 : List (Nat × Nat) := [(6532528866392835211,6532524176215933067),(6595561737677997195,40083393905803),(7575418993097617547,648811916421279883),(7576544892937351307,649937816261013643),(7584956157488582795,6935579092364349579),(7587199161209245835,6935579092364349579),(9267008716648272011,1044697227),(9267016413229666443,1044697227)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24288 : bank24288.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24296 : List (Nat × Nat) := [(9267043746401538187,1044697227),(9267043970426388619,9267000659976175755),(9267043970543829131,9267000660093616267),(9267051442982932619,1044697227),(9267051667007783051,9267000659976175755),(9267051667125223563,9267000660093616267),(9267059363589177483,9267000659976175755),(9267059363706617995,9267000660093616267)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24296 : bank24296.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24304 : List (Nat × Nat) := [(9267069121754873995,9267000659976175755),(9267069121872314507,9267000660093616267),(9267069122294091915,9267000660515389579),(9267101006520688779,9267000658904785035),(9267101006638129291,9267000659022225547),(9267101007594168459,9267000659978264715),(9270399610509116555,1045480587),(9270433695369577611,1045480587)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24304 : bank24304.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24312 : List (Nat × Nat) := [(9270446873755550859,9270378360437244043),(9304026919092908235,4503806325846219),(9304026921238294731,9299523115451445451),(9304026938419987659,9300086271566169291),(9304029118116163787,4503806325846219),(9304029120261550283,9299525314474701003),(9304055524799561931,9228051766349676747),(9334560648938696843,508866699)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24312 : bank24312.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24320 : List (Nat × Nat) := [(9334560648938705035,508874891),(9334570545702813835,9334554654323818635),(9334588000449904779,9334554654323818635),(9334588001020579979,9334554654894489739),(9334593617107669131,508874891),(9334593617377936523,779142283),(9334593617643491467,1044697227),(9334593617644274827,1045480587)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24320 : bank24320.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24328 : List (Nat × Nat) := [(9334596933981880459,9334554654323818635),(9334601332028391563,9334554654323818635),(9334603531051647115,9334554654323818635),(9334605592635949195,9334554654323818635),(9334614388728971403,9334554654323818635),(9334618786775482507,9334554654323818635),(9334620985798738059,9334554654323818635),(9334623116673192075,9334554654894489739)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24328 : bank24328.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24336 : List (Nat × Nat) := [(9334631000503005323,508866699),(9334875109534516363,779142283),(9334875109800854667,1045480587),(9335156567331357835,779142283),(9335156567597696139,1045480587),(9335168662848454795,9335117604277239947),(9335186117595545739,9335117604277239947),(9335203847254089867,9335117604310786187)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24336 : bank24336.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24344 : List (Nat × Nat) := [(9335221164562227339,9335117604310786187),(9337240983524634827,4503806325846219),(9338929816338985163,4503806325846219),(9338932015228285131,4503806325846219),(9338932015362240715,4503806325846219),(9338958421911683275,9266895313135747275),(9339486186402509003,4503806325846219),(9339492766275891403,4503806325846219)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24344 : bank24344.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24352 : List (Nat × Nat) := [(9339492766292406475,4503806325846219),(9339492766307348683,9334988960520499403),(9339492783338054859,9334988977012229323),(9339492783489041611,4503806560715979),(9339492783755379915,4503806827054283),(9339492784411795659,9334988978085970123),(9339492784562782411,4503807634456779),(9339494965299146955,4503806325846219)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24352 : bank24352.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24360 : List (Nat × Nat) := [(9339494965315662027,4503806325846219),(9339494965330604235,9334991159543754955),(9341876799846532235,1045480587),(9341911915499144331,1045480587),(9341941517573719179,9341873004255412363),(9405659177985261771,146085514627530955),(9406371952372011147,9406330772225577099),(9406379648953405579,9406330772225577099)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24360 : bank24360.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24368 : List (Nat × Nat) := [(9407006355412522123,9407006355140936843),(9411016014605603019,9411010499867594955),(9413963927554135179,9268425971331010699),(9423392101518033099,9278713962915184843),(9423673575974387915,9423673575971242187),(9423673576091828427,9423673576088682699),(9445891424046575819,4503806325846219),(9445891426191962315,9441387620405113035)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24368 : bank24368.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24376 : List (Nat × Nat) := [(9447044813738496203,9228051767119597771),(9448143223859998923,4503806325846219),(9448143224933736651,9443639418607911115),(9448143226005385419,9443639420218536139),(9448144306175242443,4503806325846219),(9448144307248980171,9443640500923154635),(9448144308320628939,9443640502533779659),(9448160679680827595,9443639418607911115)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24376 : bank24376.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24384 : List (Nat × Nat) := [(9477866596456517771,216213962769092747),(9478984526097064075,9478966727752589451),(9479037560353235083,216259026758967435),(9479046098748219531,216174982838919307),(9479054877661372555,216276344067104907),(9479063949416895627,9479063949145310347),(9479248666568991883,9479248185532654731),(9479265983877129355,9479248185532654731)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24384 : bank24384.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24392 : List (Nat × Nat) := [(9479266121316082827,9479248185532654731),(9479345424393344139,9479345424121758859),(9481357271112118475,4503806325846219),(9481947572474241227,217867147853185227),(9481947709913186507,217867147853185227),(9482510658690109643,9266332361603174603),(9483046103926468811,4503806325846219),(9483046122045857995,9478542315720032459)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24392 : bank24392.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24400 : List (Nat × Nat) := [(9483063576792948939,9478542315720032459),(9483470515280834763,4503806325846219),(9483470533534179531,9478966727208353995),(9483470534605828299,9478966728818979019),(9483487988281270475,9478966727208353995),(9483495821915742411,9478956831754698955),(9483606854840119499,4503806325846219),(9483606854856634571,4503806325846219)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24400 : bank24400.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24408 : List (Nat × Nat) := [(9483606871902282955,9479103065576457419),(9483606872976023755,9479103066650198219),(9483609053745934539,4503806325846219),(9483610153272242379,9479106347485393099),(9483610154314522827,9479106347988697291),(9483610154345980107,9479106348559130827),(9483624326649373899,9479103065576457419),(9483624327723114699,9479103066650198219)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24408 : bank24408.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24416 : List (Nat × Nat) := [(9483636421965144267,9479132753615151307),(9484875983083581579,216454257599361163),(9484875983083589771,216454257599369355),(9484919896842474635,9268465639718425739),(9484946334647890059,216454257599361163),(9486019322568807563,9268425971331010699),(9486063438394602635,217580157439094923),(9486063439467295883,217580158511788171)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24416 : bank24416.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24424 : List (Nat × Nat) := [(9486072234487623819,217580157439094923),(9486072235560317067,217580158511788171),(9622545835156881547,360330251516035211),(9622554614070034571,360339030429188235),(9622563289903972491,360347706263126155),(9622572068817125515,360356485176279179),(9622831706852872331,9622785029148299403),(9622831707552010379,9622785029847437451)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24424 : bank24424.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24432 : List (Nat × Nat) := [(9622831709000339595,9622785031295766667),(9622902060564648075,9622785031295766667),(9627160192339964107,4503806325846219),(9627160192473919691,4503806325846219),(9627160192505376971,9622656386718527691),(9699213388331380939,4503806325846219),(9699213388347896011,4503806325846219),(9699213388465336523,4503806325846219)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24432 : bank24432.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24440 : List (Nat × Nat) := [(9801833162248078475,661701771),(9801849792361448587,661701771),(9801867247108539531,661701771),(9810840363113415819,9810840362995974283),(9810874447973876875,9810874447856435339),(9810888860053581963,11056070727610507),(9810888861126275211,11056071800303755),(9810910663138116747,9810910663020675211)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24440 : bank24440.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24448 : List (Nat × Nat) := [(9810910800809854091,9810910800452288651),(9810944747998577803,9810944747881136267),(9819847406138737803,19984724008158347),(9825208849243619467,22561310318313611),(9825224242406408331,22576703481102475),(9829728804647507083,9829673829066114187),(9837299009313621131,661701771),(9837315639426991243,661701771)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24448 : bank24448.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24456 : List (Nat × Nat) := [(9837333094174082187,661701771),(9845461783888053387,911525003),(9845495868748514443,911525003),(9845756452568092811,9845713210837356683),(9846587683790701707,9846587682950792331),(9846621768651162763,9846621767811253387),(9846917519633592459,9846839110710636683),(9846917519649321099,9846839110726365323)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24456 : bank24456.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24464 : List (Nat × Nat) := [(9846917520706285707,9846839111783329931),(9881801743051833483,9881742008646680715),(9882387904229315723,9873309854922474635),(9893060674373850251,9893005698792457355),(9899232369354002571,81384889422762123),(9899795181868470411,81947701937229963),(9899795233408077963,81947701937229963),(9908810284518129803,72902020636393611)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24464 : bank24464.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24472 : List (Nat × Nat) := [(9908812483541385355,72902020636393611),(9908827739265220747,72902020636393611),(9908829938288476299,72902020636393611),(9916938973225469067,911525003),(9917267590117376139,9917207855712223371),(9917789857786414219,911525003),(9917809648559509643,9917809287782256779),(9918337552116401291,9918337551305852043)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24472 : bank24472.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24480 : List (Nat × Nat) := [(9918339733389620363,73470466753606795),(9918339734462313611,73470467826300043),(9918346330924958859,9918346330085049483),(9918407903110541451,73468267730350219),(9918407904183234699,73468268803043467),(9918409002622170251,73464969195466891),(9918409003694863499,73464970268160139),(9918409965769633931,73541180167860363)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24480 : bank24480.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24488 : List (Nat × Nat) := [(9918416561661850763,9918345849320289419),(9922594723665858699,9850498646720958603),(10419709151385010315,1157493567744163979),(10419709151502450827,1157493567861604491),(10456948423847604427,3940650445992139),(10456950622870859979,3940650445992139),(10460889092549788875,10457511375649391819),(10461452023474974923,12948055859163339)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24488 : bank24488.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24496 : List (Nat × Nat) := [(10461452042501113035,10448503970234123467),(10461454222498230475,12948055859163339),(10461468535325484235,1237944763181712587),(10476651691245585611,10457511375649391819),(10478903473879401675,10457511375649391819),(10479466423830725835,10448503970234123467),(10487228029040107659,1225012445399261323),(10487228030080041099,1225012446439194763)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24496 : bank24496.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24504 : List (Nat × Nat) := [(10487228030113587339,1225012446472741003),(10487263145732653195,1225047562091806859),(10487509349381219467,15393774412939),(10487509350454699147,15394847892619),(10487509486820172939,15393774412939),(10487509487893652619,15394847892619),(10487518439406863499,10487476159681429643),(10487518439407916171,10487476159678288011)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24504 : bank24504.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24512 : List (Nat × Nat) := [(10487526960753037515,10487476159879860427),(10487527218320016523,10487476159681429643),(10487527218321069195,10487476159678288011),(10487588790972224651,10487476159678288011),(10487804311611949195,1224979100313108619),(10487808434780553355,1224979100313108619),(10488072300408120459,15394847892619),(10488072437847073931,15394847892619)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24512 : bank24512.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24520 : List (Nat × Nat) := [(10490060234593452171,1230659400719712395),(10490162488279331019,1125917858754763),(10491879857799053515,1229488214858809547),(10492300146118803595,1229521320466759819),(10492311965868769483,1229482700120801483),(10492311965868802187,1229482700120834187),(10492343989147050123,1229494794750828683),(10494666087906701515,1125917858754763)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24520 : bank24520.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24528 : List (Nat × Nat) := [(10494880750103736459,1226386474031952011),(10503289817015813259,9277466293169325195),(10549288590472398027,10530148274876204235),(10549288727909254347,10530148412313060555),(10563822278415777931,10563808792218468491),(10563937519211401419,10563932004473393355),(10567021511891240139,10565614119827817675),(10576451045984060619,9423511742761157835)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24528 : bank24528.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24536 : List (Nat × Nat) := [(10576589582335231179,9423650279112328395),(10605003181114016971,10601625464213619915),(10605020773031625931,10601643056131228875),(10605022971014693067,1378119285631631563),(10620765779809813707,10601625464213619915),(10620783371727422667,10601643056131228875),(10620785569710489803,1378119285631631563),(10623017562443629771,10601625464213619915)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24536 : bank24536.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24544 : List (Nat × Nat) := [(10631983255034037387,9262888968008270987),(10632042351871419595,10632042351331394763),(10632042352945160395,10632042352405135563),(10632044552001962187,9262932466363285707),(10634841519631397067,1374160836841468107),(10635967419538239691,10635967419336650955),(10647804950567216331,10647804950027191499),(10647804951640957131,10647804951100932299)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24544 : bank24544.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24552 : List (Nat × Nat) := [(10647807150697758923,9278695065059082443),(10981777209509848203,9799845983952086155),(11027950394691323019,11027908114965889163),(11034780492205687947,11034709831403734155),(11035520530668373131,10696547398632587),(11036743120461268107,11036672459659314315),(11045960376366974091,18052263012779147),(11045960376398431371,18052263012779147)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24552 : bank24552.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24560 : List (Nat × Nat) := [(11052409012095337611,27585028825597067),(11052720121910186123,1234868243932434571),(11053534911997985931,28710928728245387),(11054707903225169035,9829673828948673675),(11061731787797742731,1225823523916006539),(11062005567636947083,1226143980753043595),(11062013264101687435,1224979100313108619),(11066509029825364107,1230647442941460619)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24560 : bank24560.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24568 : List (Nat × Nat) := [(11070714660726809739,11070714660721304715),(11070714661800289419,11070714660721304715),(11070738849613530251,11070738488836277387),(11071073170119499915,1226193252132364427),(11071277474314757259,11071277473235772555),(11071565682609266827,1226122952107663499),(11071565683681968267,1226122953180364939),(11071635982633967755,1226193252132364427)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24568 : bank24568.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24576 : List (Nat × Nat) := [(11079721722577986699,9853880400658605195),(11080021890321899723,11079986499251355851),(11080030669101097163,11079995278030553291),(11568099773509849227,508874891),(11568101835094151307,508874891),(11568107470091243659,508874891),(11568109531675545739,508874891),(11568370116034086027,11568340068442883211)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24576 : bank24576.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24584 : List (Nat × Nat) := [(11568370116300424331,11568340068709221515),(11568380148974932107,508874891),(11572605434717327499,11572605434482184331),(11572613131298721931,11572613131063578763),(11602158245691838603,508874891),(11609766576207974603,11537694688518885579),(11609869928304505035,11605366122517655755),(11609869945486197963,11605929278632379595)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24584 : bank24584.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24592 : List (Nat × Nat) := [(11609872127327760587,11605368321540911307),(11627884326946894027,11601425472977662155),(11627886525970149579,11601427672000917707),(11637624092757381259,508874891),(11639594417594355851,508874891),(11640403520713437323,508866699),(11640403520713445515,508874891),(11640403658654666891,11640403658448883851)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24592 : bank24592.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24600 : List (Nat × Nat) := [(11640410117885969547,11640409757108716683),(11640410118152307851,11640409757375054987),(11640410238145053835,11640409757108716683),(11640410238411392139,11640409757375054987),(11640413553874477195,11640397662495481995),(11640413554945867915,11640397663566872715),(11640413554947956875,11640397663568961675),(11640431008621568139,11640397662495481995)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24600 : bank24600.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24608 : List (Nat × Nat) := [(11640431009692958859,11640397663566872715),(11640431009695047819,11640397663568961675),(11640433344966348939,508874891),(11640434427298107531,508874891),(11640473872277745803,508866699),(11640483905438785675,11640397662495481995),(11640483906512265355,11640397663568961675),(11640501222746923147,11640397662495481995)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24608 : bank24608.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24616 : List (Nat × Nat) := [(11640501223820402827,11640397663568961675),(11641046856465686667,11640960613522382987),(11641064173773824139,11640960613522382987),(11645195192655463563,11573125503989630091),(11928674578627612811,11928674217850359947),(11932892306154242187,364796329904357515),(12107676171459675275,12107676171454432395),(12111067065117626507,12111067065113170059)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24616 : bank24616.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24624 : List (Nat × Nat) := [(12116731731828322443,12116653322905366667),(12116731732901015691,12116653323978059915),(12178590410795697291,12178589912579490955),(12178590411062035595,12178589912845829259),(12188223214816900235,73464969195466891),(12188223215889593483,73464970268160139),(12188224177964363915,73541180167860363),(12188230773856580747,12188160061515019403)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24624 : bank24624.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24632 : List (Nat × Nat) := [(13279716104189817995,13261693527991038091),(13843672815442609355,13839732148588790987),(13843672815560049867,13839732148706231499),(13843672815826388171,13839732148972569803),(13846206210708366539,13846206209902003403),(13846206210741912779,13846206209902003403),(13848176535545341131,13848176534738977995),(13848176535578887371,13848176534738977995)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24632 : bank24632.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24640 : List (Nat × Nat) := [(13850441409406193867,13836367591851184331),(13862953971994379403,13853072454837126283),(13862967114593521803,13853072454836342923),(13862974811174916235,13853072454836342923),(13863939134241137867,13863939133434774731),(13863939134274684107,13863939133434774731),(13864924296831353995,13853072454837126283),(13864937439430496395,13853072454836342923)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24640 : bank24640.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24648 : List (Nat × Nat) := [(13864945136011890827,13853072454836342923),(13874494600274560139,661701771),(13874494600392000651,779142283),(13874494600658338955,1045480587),(13874511230387930251,661701771),(13874511230505370763,779142283),(13874511230771709067,1045480587),(13874528685135021195,661701771)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24648 : bank24648.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24656 : List (Nat × Nat) := [(13874528685252461707,779142283),(13874528685518800011,1045480587),(13878725366782414987,1044697227),(13878733063363809419,1044697227),(13878769432762032267,13878757338134126731),(13878769432879472779,13878757338251567243),(13884640893958672523,1044697227),(13884648590540066955,1044697227)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24656 : bank24656.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24664 : List (Nat × Nat) := [(13915598607638086859,13911657940784268491),(13917041422329229451,508866699),(13917050220401955979,13917050220060901515),(13917604372280553611,13844136104589045899),(13920216537295515851,12948055859163339),(13920216537563943115,12948056127590603),(13920218736318771403,12948055859163339),(13920218736587198667,12948056127590603)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24664 : bank24664.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24672 : List (Nat × Nat) := [(13928264962417935499,13853072454570787979),(13928264962683490443,13853072454836342923),(13928264962684273803,13853072454837126283),(13934987393955582091,13853072454836342923),(13934993973845479563,13853072454836342923),(13934993973846262923,13853072454837126283),(13934996172868735115,13853072454836342923),(13935015003447137419,13934999610216976523)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24672 : bank24672.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24680 : List (Nat × Nat) := [(13935022509608194187,13853072454836342923),(13935031288521347211,13853072454836342923),(13935050136279617675,13935050136212246667),(13946042141142982795,72069689294233739),(13946254364067012747,13946240671711273099),(13946256425651314827,13946240671711273099),(13946256564126007435,13946240672747012235),(13946256564128096395,13946240672749101195)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24680 : bank24680.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24688 : List (Nat × Nat) := [(13946271818814103691,13946240671711273099),(13946274018873098379,13946240672747012235),(13946274018875187339,13946240672749101195),(13946279361192972427,1044697227),(13946279653987631243,13946279653279842443),(13946289549474840715,13946240672747012235),(13946291473620156619,13946240672746979531),(13946291473620189323,13946240672747012235)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24688 : bank24688.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24696 : List (Nat × Nat) := [(13946291611059142795,13946240672747012235),(13946291679778619531,13946240672747012235),(13946307004221931659,13946240672747012235),(13946308928367247563,13946240672746979531),(13946308928367280267,13946240672747012235),(13946309134525710475,13946240672747012235),(13946312620883882123,508866699),(13946314682468184203,508866699)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24696 : bank24696.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24704 : List (Nat × Nat) := [(13946326639776669835,13946326433618239627),(13951031467341541579,4503806325846219),(13951076547821584587,13879018953599107275),(13951076547821617291,13879018953599139979),(13951094002568708235,13879036408346230923),(13951108553161093259,13879038864495259787),(13952439116853719179,508866699),(13952439116853727371,508874891)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24704 : bank24704.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24712 : List (Nat × Nat) := [(13953029418316243083,13952996072190156939),(13953070081909239947,508866699),(13953290139385254027,13881220450719420555),(13953592230830710923,73480379851382923),(13953623153020290187,73529101457081483),(13953623153702913163,13880094052329768075),(13953633031860564107,13880164764169056395),(13957793601573671051,13885723912907837579)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24712 : bank24712.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24720 : List (Nat × Nat) := [(13957819989852737675,13885723912907837579),(13985547336107184331,13839737783197913291),(13987799135920607435,13839737783197913291),(14017462035497136267,144123383382323339),(14017462035497144459,144123383382331531),(14017469732078530699,144131079963717771),(14017469732078538891,144131079963725963),(14018022786427302027,14018016790652956811)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24720 : bank24720.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24728 : List (Nat × Nat) := [(14018030483008696459,14018016790652956811),(14025690574358623371,13881572087513002123),(14025690625898492043,13880164764169056395),(14025698270940017803,13881572087513002123),(14025698322479886475,13880164764169056395),(14057604930111557835,13839737783197913291),(14059293762825507019,13839737783197913291),(14059293780005114059,13839737783197913291)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24728 : bank24728.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24736 : List (Nat × Nat) := [(14059856712745373899,13839737783197913291),(14063797293735497931,13844241314107904203),(14063797310915104971,13844241314107904203),(14068300893360771275,13848744913733177547),(14068300910540378315,13848744913733177547),(14076717534731858123,13857730002766819531),(14076717534865813707,13857730002766819531),(14076718617181057227,14076718616979468491)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24736 : bank24736.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24744 : List (Nat × Nat) := [(14078567104133764235,14069542106264011915),(14078567241569571979,13862097591248916619),(14078576123561940107,13853077146110821515),(14079547883818869963,14070522885680678091),(14087300815070220427,216213962769092747),(14089517430511808651,216178778396995723),(14089517430511816843,216178778397003915),(14096321140147668107,14096320848089891979)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24744 : bank24744.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24752 : List (Nat × Nat) := [(14096553205283730571,13880098948159681675),(14096553205417955467,216454257599369355),(14096555404273431691,13880098948159681675),(14096555404810298507,13880098948696548491),(14097707539116631179,14097689603333203083),(14162452434660937867,14162413453537759371),(14162452435360075915,14162413454236897419),(14162460131242332299,14162413453537759371)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24752 : bank24752.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24760 : List (Nat × Nat) := [(14162460131941470347,14162413454236897419),(14166929509269426315,14166917414641520779),(14166955897548492939,14166917414641520779),(14166963594129887371,14166917414641520779),(14412956230722045067,661701771),(14432650528379946123,14432629431500588171),(14432668120565990539,14432629431500588171),(14432672535487500427,14432629431195717771)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24760 : bank24760.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24768 : List (Nat × Nat) := [(14439414724162798731,14439414723323937931),(14439427866309742731,14429533206552563851),(14439427866829836427,14429533207072657547),(14440259149056206027,14440259148249842891),(14440259149089752267,14440259148249842891),(14440259149089784971,14440259148249875595),(14489246807687979211,14484707817526935755),(14493492158334813323,81909218297562251)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24768 : bank24768.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24776 : List (Nat × Nat) := [(14494065124550161547,14420596857093797003),(14494073920508966027,14494073920441856139),(14496035449253180555,14423974556680369291),(14498842108624134347,14412657919885852875),(14996576848119623883,3940650328551627),(14996576848237064395,3940650445992139),(14996579047142879435,3940650328551627),(14996579047260319947,3940650445992139)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24776 : bank24776.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24784 : List (Nat × Nat) := [(14997864532472529035,14988012908162613387),(14999834857309503627,14988012908162613387),(15027137773770679435,15393774412939),(15027137911209632907,15393774412939),(15027416036161930379,661701771),(15027416036279370891,779142283),(15034998337445086347,15034986242817180811),(15035024725724152971,15034986242817180811)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24784 : bank24784.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24792 : List (Nat × Nat) := [(15035032422305547403,15034986242817180811),(15070887358780174539,15061317003413582027),(15072997459034686603,12948210479842443),(15073023847313753227,12948210479842443),(15099456038131254411,779142283),(15106527066123715723,15106480886635349131),(15140692946832093387,15140692946613989579),(15142661278552573131,15141253886489150667)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24792 : bank24792.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24800 : List (Nat × Nat) := [(15144631603389547723,15141253886489150667),(15170946472980292747,15170945991943955595),(15170954169561687179,15170953688525350027),(15170973977984418955,15170938295396123787),(15574335247301791883,15564440312666706059)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank24800 : bank24800.all (fun (m,d) => C24Far.accepted 1 m d) = true := by decide +kernel
def bank24 := bank240 ++ bank248 ++ bank2416 ++ bank2424 ++ bank2432 ++ bank2440 ++ bank2448 ++ bank2456 ++ bank2464 ++ bank2472 ++ bank2480 ++ bank2488 ++ bank2496 ++ bank24104 ++ bank24112 ++ bank24120 ++ bank24128 ++ bank24136 ++ bank24144 ++ bank24152 ++ bank24160 ++ bank24168 ++ bank24176 ++ bank24184 ++ bank24192 ++ bank24200 ++ bank24208 ++ bank24216 ++ bank24224 ++ bank24232 ++ bank24240 ++ bank24248 ++ bank24256 ++ bank24264 ++ bank24272 ++ bank24280 ++ bank24288 ++ bank24296 ++ bank24304 ++ bank24312 ++ bank24320 ++ bank24328 ++ bank24336 ++ bank24344 ++ bank24352 ++ bank24360 ++ bank24368 ++ bank24376 ++ bank24384 ++ bank24392 ++ bank24400 ++ bank24408 ++ bank24416 ++ bank24424 ++ bank24432 ++ bank24440 ++ bank24448 ++ bank24456 ++ bank24464 ++ bank24472 ++ bank24480 ++ bank24488 ++ bank24496 ++ bank24504 ++ bank24512 ++ bank24520 ++ bank24528 ++ bank24536 ++ bank24544 ++ bank24552 ++ bank24560 ++ bank24568 ++ bank24576 ++ bank24584 ++ bank24592 ++ bank24600 ++ bank24608 ++ bank24616 ++ bank24624 ++ bank24632 ++ bank24640 ++ bank24648 ++ bank24656 ++ bank24664 ++ bank24672 ++ bank24680 ++ bank24688 ++ bank24696 ++ bank24704 ++ bank24712 ++ bank24720 ++ bank24728 ++ bank24736 ++ bank24744 ++ bank24752 ++ bank24760 ++ bank24768 ++ bank24776 ++ bank24784 ++ bank24792 ++ bank24800
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 50000 in
theorem bank24OK : bank24.all (fun (m,d) => C24Far.accepted 1 m d) = true := by
  simp only [bank24,List.all_append,Bool.and_self,okbank240,okbank248,okbank2416,okbank2424,okbank2432,okbank2440,okbank2448,okbank2456,okbank2464,okbank2472,okbank2480,okbank2488,okbank2496,okbank24104,okbank24112,okbank24120,okbank24128,okbank24136,okbank24144,okbank24152,okbank24160,okbank24168,okbank24176,okbank24184,okbank24192,okbank24200,okbank24208,okbank24216,okbank24224,okbank24232,okbank24240,okbank24248,okbank24256,okbank24264,okbank24272,okbank24280,okbank24288,okbank24296,okbank24304,okbank24312,okbank24320,okbank24328,okbank24336,okbank24344,okbank24352,okbank24360,okbank24368,okbank24376,okbank24384,okbank24392,okbank24400,okbank24408,okbank24416,okbank24424,okbank24432,okbank24440,okbank24448,okbank24456,okbank24464,okbank24472,okbank24480,okbank24488,okbank24496,okbank24504,okbank24512,okbank24520,okbank24528,okbank24536,okbank24544,okbank24552,okbank24560,okbank24568,okbank24576,okbank24584,okbank24592,okbank24600,okbank24608,okbank24616,okbank24624,okbank24632,okbank24640,okbank24648,okbank24656,okbank24664,okbank24672,okbank24680,okbank24688,okbank24696,okbank24704,okbank24712,okbank24720,okbank24728,okbank24736,okbank24744,okbank24752,okbank24760,okbank24768,okbank24776,okbank24784,okbank24792,okbank24800]
def donors := bank24.map Prod.fst
def imgs0 : List C3Affine.Entry := [(1282169251578564747,1264155181737870475,38,[(0,1),(2,3),(4,5)]),(1282169577991884939,93219276907139211,42,[]),(2435089983590420619,129246699536568459,43,[(2,4)]),(3009298936080158859,272095252326928587,55,[(1,4),(2,4),(4,5)]),(4145576050450285707,2435081189110879371,61,[(0,2),(1,3),(2,4)]),(4714858901080666315,43697085976187019,55,[(0,2),(3,4),(4,5)]),(4714861100103921867,47074837034992779,55,[(0,2),(1,2),(3,4),(4,5)]),(4722985666272854155,111215964702675083,55,[(0,2),(4,5)]),(4722989789441458315,111251080355287179,55,[(0,2),(4,5)]),(4856196653749915851,669688638055945355,59,[(0,2),(2,5),(3,5)]),(4858448453563338955,669686576471643275,59,[(0,2),(2,5),(3,5)]),(5235183141216362635,224772271600070859,47,[(0,1),(1,2),(3,4)]),(5270701884827807883,840260412608119947,38,[(0,5),(1,4),(2,5),(3,4)]),(5281427347142116491,260273302735704267,31,[(0,3),(2,3),(3,5)]),(5306167541877747851,2561814197865321611,55,[(0,1),(1,2)]),(5306167542414614667,255973387674883211,55,[(0,1),(1,2)]),(5306167593417355403,2561814197863224459,55,[(0,1),(1,2)]),(5306167593954222219,255973387672786059,55,[(0,1),(1,2)]),(5306660330553778315,224771189284827339,47,[(0,1),(1,4),(2,4),(3,4)]),(5306730681844674699,260273303305081035,55,[(0,1),(1,4),(2,4),(4,5)]),(5306730682890096779,3570339039136744587,10,[(0,4),(1,3),(2,3),(4,5)]),(5839812403146294411,1282169303118172299,25,[(0,1),(2,3),(4,5)]),(5865391184100225227,264883829906379915,38,[(0,1),(2,3),(3,4)]),(5865528603743383755,2349522569927118987,55,[(0,2),(3,4)]),(5865528605857312971,2349514873345724555,55,[(0,2),(3,4)]),(5865529722565325003,694974311354647691,55,[(0,2),(1,2),(2,3),(3,4)]),(5865530802766639307,623531206877693067,55,[(0,2),(1,2),(3,4)]),(5865530804880568523,623497122017232011,55,[(0,2),(1,2),(3,4)]),(5875902497938506891,2417066806171979915,55,[(0,2)]),(5947608540313322635,2893311333859640459,59,[(0,2),(2,3),(3,4)]),(5991630512115183819,118569480853161099,55,[(0,2),(1,2),(2,3),(3,4),(4,5)]),(6416264375559045259,5875840925287351435,36,[(1,3),(4,5)]),(6416268480411387019,111223796991840395,22,[(0,2),(1,3)]),(6416334453222966411,259710352815837387,55,[(0,3),(2,3)]),(6423904863609200779,651680974055444619,38,[(0,2),(1,4),(3,4)]),(6434282878919820427,5875629819071594635,36,[(1,3)]),(6459370710674743435,260098497885270219,55,[(0,1),(1,4),(2,4)]),(6523506342663324811,2889946828076535947,61,[(0,2),(1,3),(2,3),(3,4)]),(7575981754072477835,856978263565944011,47,[(0,3),(1,2),(2,3),(3,4)]),(7575981805612085387,856978261418468555,47,[(0,3),(1,2),(2,3),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs0 : imgs0.all (C3Affine.valid donors) = true := by decide +kernel
def imgs40 : List C3Affine.Entry := [(7576544894039404683,2992964607986159755,55,[(0,3),(1,4),(2,3),(3,4),(4,5)]),(7576544895084826763,3534873192071201931,10,[(0,4),(1,3),(2,3),(4,5)]),(9267101007711608971,9267101006520688779,63,[(0,3),(1,2),(4,5)]),(9334560649474527371,1804582736861906059,25,[(0,2),(1,3)]),(9334570544662880395,9267051667125223563,63,[(0,3),(1,2),(4,5)]),(9334570545736360075,9267051667007783051,63,[(0,3),(1,2),(4,5)]),(9334587999409971339,9267069121872314507,63,[(0,3),(1,2),(4,5)]),(9334588000483451019,9267069121754873995,63,[(0,3),(1,2),(4,5)]),(9334593617243980939,9267016413229666443,22,[(0,2),(1,3)]),(9334593617510319243,9270433695369577611,22,[(0,2),(1,2),(2,3)]),(9334593636267234443,2957503159103440011,34,[(0,2)]),(9334605455196995723,9334603531051647115,63,[(0,3),(1,2),(4,5)]),(9334605661355425931,9334570545702813835,63,[(0,3),(1,2),(4,5)]),(9334605712895033483,9334596933981880459,63,[(0,3),(1,2),(4,5)]),(9334622909944086667,9334620985798738059,63,[(0,3),(1,2),(4,5)]),(9334623116102516875,9334588000449904779,63,[(0,3),(1,2),(4,5)]),(9334623167642124427,9334614388728971403,63,[(0,3),(1,2),(4,5)]),(9334640896227188875,9267043970543829131,63,[(0,3),(1,2),(4,5)]),(9334640897300668555,9267043970426388619,63,[(0,3),(1,2),(4,5)]),(9334658213535326347,9267059363706617995,63,[(0,3),(1,2),(4,5)]),(9334658214608806027,9267059363589177483,63,[(0,3),(1,2),(4,5)]),(9334663987831542923,224803075107341515,43,[(0,3),(2,3)]),(9338929816205029579,9337240983524634827,37,[(1,4),(2,5)]),(9339492783338057931,9304026919092908235,37,[(1,4),(2,5)]),(9341927308661933195,696100193981219979,25,[(0,1),(1,3),(2,3)]),(9341941517035815051,9304055524799561931,63,[(0,3),(2,5),(3,5),(4,5)]),(9409890114698760395,4856724488618004683,62,[(0,3),(1,4),(2,4),(4,5)]),(9450128943856239819,2997467933271445643,34,[(0,4),(2,3),(3,4)]),(9452380726490055883,2565975574494597323,43,[(2,3),(3,4)]),(9468143325185852619,808735215215481995,51,[(0,2),(2,3)]),(9479310239220147339,9267069122294091915,25,[(2,3),(4,5)]),(9479327556528284811,9270446873755550859,25,[(1,3),(2,3),(4,5)]),(9479345424395441291,9407006355412522123,25,[(0,4),(1,5),(4,5)]),(9481355072088862923,9338932015228285131,37,[(1,4),(2,5)]),(9481947708703133899,4847752473735352523,62,[(0,3),(1,4),(2,4),(4,5)]),(9483046103792513227,9481357271112118475,37,[(1,4),(2,5)]),(9483046120972120267,9445891424046575819,37,[(1,4),(2,5)]),(9483073608609976523,129237920623415435,34,[(0,3),(2,4)]),(9483470517426221259,4858448451482964171,26,[(2,4),(3,5),(4,5)]),(9483470532460441803,9448144306175242443,37,[(1,4),(2,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs40 : imgs40.all (C3Affine.valid donors) = true := by decide +kernel
def imgs80 : List C3Affine.Entry := [(9483606871902286027,9304029118116163787,37,[(1,4),(2,5)]),(9483610153240785099,9483470515280834763,37,[(1,4),(2,5)]),(9486157721948677323,4110110203384743051,49,[(0,3),(1,3),(2,4)]),(9807475925710848139,9335168662848454795,63,[(0,2),(1,3),(2,3),(4,5)]),(9807491318873637003,9335186117595545739,63,[(0,2),(1,3),(2,3),(4,5)]),(9814569974735347851,9486019322568807563,38,[(0,4),(1,4),(2,5),(3,4)]),(9815132787249815691,2967094047081006219,38,[(0,2),(1,2),(2,5),(3,5),(4,5)]),(9816812978456010891,9413963927554135179,38,[(0,4),(1,4),(2,5),(3,4)]),(9820982377016509579,4741073456189161675,36,[(1,2),(2,3)]),(9837870893923090571,5270701883654452363,62,[(0,3),(1,2),(2,5),(3,5),(4,5)]),(9837875017091694731,5272672208491426955,62,[(0,3),(1,2),(2,5),(3,5),(4,5)]),(9841309959010427019,5281414150855107723,37,[(1,2),(2,5),(3,5),(4,5)]),(9841309960083906699,5281414153002583179,37,[(1,2),(2,5),(3,5),(4,5)]),(9845743241684894859,9335156567597696139,22,[(0,2),(1,2),(2,3)]),(9845777326545355915,9334593617644274827,22,[(0,2),(1,2),(2,3)]),(9846354707134853259,9810888861126275211,41,[]),(9846860362778985611,9479054877661372555,37,[(1,2),(2,3)]),(9846869141587543179,9825224242406408331,37,[(0,1),(1,3)]),(9846894447639446667,9622572068817125515,38,[(0,2),(1,2),(2,3)]),(9846903226448004235,9622563289903972491,41,[(0,1),(1,3),(2,3)]),(9854750303250859147,9423673575974387915,37,[(1,3)]),(9875025572528440459,9267008716648272011,22,[(0,2),(1,3)]),(9875025572794778763,9270399610509116555,22,[(0,2),(1,2),(2,3)]),(9875025591551693963,2957503159369778315,34,[(0,2)]),(9875028889266339979,9335203847254089867,63,[(0,2),(1,3),(2,3),(4,5)]),(9875046344013430923,9335221164562227339,63,[(0,2),(1,3),(2,3),(4,5)]),(9875095943116002443,224803075373679819,43,[(0,3),(2,3)]),(9881754583956767883,9341876799846532235,22,[(0,2),(1,2),(2,3)]),(9881754602713683083,2965914423322264715,34,[(0,2),(3,4)]),(9881824954277991563,263775264487805067,51,[(0,3),(2,3),(3,4)]),(9882381306189623435,9484919896842474635,38,[(0,5),(1,4),(2,5),(3,4)]),(9882387902081840267,263775401660420235,51,[(0,3),(2,3),(3,4),(4,5)]),(9882650566430343307,9483495821915742411,63,[(0,2),(1,4),(2,4),(3,4)]),(9893039971036873867,9479248666568991883,63,[(0,2),(1,3),(2,3)]),(9893039971271754891,9479266121316082827,63,[(0,2),(1,3),(2,3)]),(9893039971303212171,9479265983877129355,63,[(0,2),(1,3),(2,3)]),(9893058612789548171,9829728804647507083,25,[(2,5),(3,4),(4,5)]),(9899768982465201291,9478984526097064075,63,[(0,2),(1,4),(2,4),(3,4)]),(9899820521806414987,9483470533534179531,63,[(0,2),(1,4),(2,4),(3,4)]),(9899820522041296011,9483487988281270475,63,[(0,2),(1,4),(2,4),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs80 : imgs80.all (C3Affine.valid donors) = true := by decide +kernel
def imgs120 : List C3Affine.Entry := [(9901786398651880587,9483636421965144267,13,[(0,5),(2,4)]),(9908802586743722123,7587199161209245835,62,[(0,3),(1,2),(2,5),(4,5)]),(9908802588054175883,5270701883788407947,62,[(0,3),(1,2),(2,5),(3,5),(4,5)]),(9908804785766977675,7584956157488582795,62,[(0,3),(1,2),(2,5),(4,5)]),(9908804787077431435,5272944887509070987,62,[(0,3),(1,2),(2,5),(3,5),(4,5)]),(9909373233431364747,5307847784623550603,62,[(0,3),(1,2),(2,4),(3,4)]),(9909390688178455691,5307847785160417419,62,[(0,3),(1,2),(2,4),(3,4)]),(9913560998339702987,9627160192339964107,37,[(1,4),(2,5)]),(9917220431022310539,9341911915499144331,22,[(0,2),(1,2),(2,3)]),(9917798636699567243,9334875109800854667,22,[(0,2),(1,2),(2,3)]),(9917834645705376907,111221597969368203,22,[(0,2),(1,2),(2,3)]),(9918064873128117387,9338958421911683275,49,[(0,4),(1,4),(2,4),(3,4)]),(9918372667769013387,5270138882834604171,37,[(0,2),(1,4),(2,4)]),(9918388060931802251,5270138882297737355,37,[(0,2),(1,4),(2,4)]),(9918393215146311819,9483610154345980107,13,[(0,3),(1,4),(2,4),(3,5),(4,5)]),(9918400070315982987,9479063949416895627,56,[(1,4)]),(9918679363447210123,9339494965330604235,56,[(0,2),(2,3),(3,4)]),(9926870586732093579,6362207692713411723,37,[(1,3),(2,5),(4,5)]),(9949726134800511179,9699213388347896011,37,[(1,4),(2,5)]),(9985614194331119819,9699213388331380939,37,[(1,4),(2,5)]),(10456976960686932171,9918346330924958859,38,[(0,1),(2,4)]),(10461452040923006155,9406379648953405579,63,[(0,4),(1,2),(3,4),(4,5)]),(10479466422252618955,9406371952372011147,63,[(0,4),(1,2),(3,4),(4,5)]),(10479482916655097035,4856759466297938123,45,[(0,2),(1,2),(3,4)]),(10487522835308004491,9622831707552010379,63,[(0,3),(1,2),(4,5)]),(10487522836007142539,9622831706852872331,63,[(0,3),(1,2),(4,5)]),(10487522837455471755,6460700038485288075,10,[(0,4),(1,3),(4,5)]),(10487588790971171979,9918407903110541451,41,[(1,3),(2,5),(3,5),(4,5)]),(10487593189019780235,6460700038486074507,10,[(0,4),(1,3),(4,5)]),(10487790842594508939,120821281606108299,25,[(1,3),(2,4),(3,4),(4,5)]),(10487790842628055179,9341941517573719179,25,[(1,3),(2,4),(3,4),(4,5)]),(10492300145045062795,9846917519649321099,22,[(0,3),(1,2),(2,3),(3,4),(4,5)]),(10522548605123839179,2997465871687143563,34,[(0,4),(2,4)]),(10524518929960813771,3000817183129388171,36,[(0,4),(1,4),(2,4)]),(10540562986453451979,268305321515324555,51,[(0,2)]),(10542533311290426571,264901284653470859,53,[(0,2),(1,2)]),(10559927860019365003,9479345424393344139,26,[(0,5),(1,4),(4,5)]),(10559984774912427211,2928777181277504651,48,[(0,4),(1,4)]),(10560266232709268683,2498686699829236875,48,[(0,1)]),(10562811619304558795,4856724488349577419,62,[(0,3),(1,4),(2,4),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs120 : imgs120.all (C3Affine.valid donors) = true := by decide +kernel
def imgs160 : List C3Affine.Entry := [(10566885432160978059,9479046098748219531,41,[(0,1),(1,3),(2,4),(3,5),(4,5)]),(10567021649328096459,10549288590472398027,36,[(0,3),(1,5),(2,4),(4,5)]),(10575747373608223947,2925412675695726731,48,[(0,4),(1,2),(2,4)]),(10576028831405065419,772708479780820107,48,[(0,1),(1,2)]),(10623035154361238731,10605020773031625931,20,[(1,5),(2,4)]),(10629792769368146123,4711660368358068363,62,[(0,3),(1,4),(4,5)]),(10631897234594112651,9881801743051833483,63,[(0,3),(1,2),(2,3),(3,4),(4,5)]),(10631906013507265675,9918337552116401291,41,[(1,3),(2,4),(3,4)]),(10631906150946219147,264945402557535371,41,[(0,1),(1,3),(2,4),(3,4)]),(10982650309254349963,9893060674373850251,21,[(2,4),(3,5),(4,5)]),(10994455696394993803,10576589582335231179,43,[(0,3),(1,4),(2,3)]),(11027950394692375691,10487588790972224651,12,[(0,4),(1,5)]),(11028020746255631499,9918407904183234699,41,[(1,3),(2,5),(3,5),(4,5)]),(11028020746256684171,10487518439407916171,12,[(0,4),(1,5)]),(11035536886665101451,9483610153272242379,26,[(0,2),(1,5),(2,3)]),(11043717372646311051,9448160679680827595,63,[(0,2),(1,4),(2,4)]),(11043717372677768331,9448143224933736651,63,[(0,2),(1,4),(2,4)]),(11045680000901891211,669695372564664459,26,[(0,3),(1,3),(2,5),(3,5)]),(11045680000933348491,9483470534605828299,26,[(0,2),(1,2),(2,5),(3,4)]),(11045964776021988491,10487527218321069195,12,[(0,4),(1,5)]),(11052689387560420491,9448143226005385419,26,[(0,2),(1,2),(2,5)]),(11052706842041173131,9448144308320628939,26,[(0,2),(1,3),(2,5),(3,5)]),(11052724521969947787,1282239673976262795,12,[(0,4),(1,5)]),(11052794873534256267,1282169322411954315,12,[(0,4),(1,5)]),(11054652015816000651,9448144307248980171,63,[(0,2),(1,3),(2,3),(3,4)]),(11054687150225527947,10479466423830725835,20,[(0,4),(1,5),(3,4)]),(11054757501789836427,10461452042501113035,20,[(0,4),(1,5),(3,4)]),(11062005567637733515,5270701883755114635,62,[(0,3),(1,2),(2,5),(3,5),(4,5)]),(11062013264100901003,5199207239672705163,62,[(0,3),(1,2),(2,4),(3,4)]),(11062285943102816395,4694241131518800011,62,[(0,3),(1,2),(2,5),(3,5),(4,5)]),(11066511091409666187,10576451045984060619,43,[(0,3),(1,3),(2,4),(3,4)]),(11066516726289318027,6352128744278503563,22,[(0,3),(1,2),(2,3),(3,5)]),(11066518787873620107,5209287287618192523,62,[(0,3),(1,2),(2,4),(4,5)]),(11070714661799502987,11070714660726809739,10,[(0,5),(1,3)]),(11071073171192193163,7576544892937351307,27,[(0,3),(1,2),(2,5),(3,4),(4,5)]),(11071330507227968651,1252895991441707147,21,[(0,2),(1,5),(2,5)]),(11071330507497448587,9622902060564648075,12,[(0,5),(1,2),(2,3),(4,5)]),(11071330508570141835,9622831709000339595,12,[(0,5),(1,2),(2,3),(4,5)]),(11071565683681960075,5306730681279488139,27,[(0,3),(1,2),(2,5),(3,4),(4,5)]),(11071635983706661003,5306730680742621323,27,[(0,3),(1,2),(2,5),(3,4),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs160 : imgs160.all (C3Affine.valid donors) = true := by decide +kernel
def imgs200 : List C3Affine.Entry := [(11079745894787368075,5840726921523265675,36,[(1,3)]),(11079745894818825355,5876192768588808331,36,[(1,3)]),(11134890818952799371,5217168587312096459,62,[(0,3),(1,2)]),(11143335068285576331,9482510658690109643,51,[(0,4),(1,3),(2,4)]),(11568383241351385227,9335156567331357835,22,[(0,1),(2,3)]),(11568390937932779659,9334593617377936523,22,[(0,1),(2,3)]),(11572851725828411531,9479037560353235083,37,[(2,3)]),(11572859422409805963,9622554614070034571,38,[(0,1),(2,3)]),(11572886840974561419,9825208849243619467,37,[(0,2),(1,3),(2,3)]),(11572894537555955851,9622545835156881547,41,[(0,2),(1,3)]),(11572944015684052107,3001988164573496459,10,[(0,4),(1,3),(4,5)]),(11572944015700828299,269293507721577675,34,[(0,1),(1,3),(3,5),(4,5)]),(11572944015818268811,2569616212117196939,43,[(1,3),(4,5)]),(11572944016757531787,3001961776495759499,12,[(0,4),(1,2),(2,3),(4,5)]),(11572944016774307979,269280365120868555,36,[(0,1),(1,2),(2,3),(3,5),(4,5)]),(11572944016891748491,840260343888643211,45,[(1,2),(2,3),(4,5)]),(11609869946559938763,9304026938419987659,37,[(1,4),(2,5)]),(11640401459231900811,10647804951640957131,37,[(1,4),(2,3),(3,4)]),(11640401459498239115,10632042352945160395,37,[(1,4),(2,3),(3,4)]),(11640413554882953355,6451523446713385099,34,[(0,5),(1,3),(2,5),(4,5)]),(11640431009630044299,6416057599647842443,34,[(0,5),(1,3),(2,5),(4,5)]),(11640438498927104139,1264424577286587531,22,[(0,1),(2,3)]),(11640438550466711691,5840081798695011467,22,[(0,1),(2,3)]),(11640438636366057611,9334875109534516363,22,[(0,1),(2,3)]),(11640447277840257163,1228958730221044875,22,[(0,1),(2,3)]),(11640448257092800651,111221597703029899,22,[(0,1),(2,3)]),(11644670726095552651,9339492766307348683,56,[(0,1),(1,2),(2,3),(3,4)]),(11645232421159588043,5885094688930964619,38,[(0,1),(2,3),(3,5),(4,5)]),(11645232421159620747,5849628841865421963,38,[(0,1),(2,3),(3,5),(4,5)]),(11861174391835762827,3001958476065064075,43,[(0,5),(1,3),(4,5)]),(11861174392909242507,3001971669801947275,45,[(0,5),(1,2),(2,3),(4,5)]),(12116168919329583243,9810888860053581963,41,[]),(12116731731844051083,10492300146118803595,37,[(0,2),(1,5),(2,5),(3,5),(4,5)]),(12125690415350334603,9423392101518033099,37,[(1,3)]),(12180833414516360331,10647804950567216331,37,[(1,4),(2,3),(3,4)]),(12180833414782698635,10632042351871419595,37,[(1,4),(2,3),(3,4)]),(12188153945584350347,9918339734462313611,10,[(0,5),(2,4)]),(12188153946657043595,9918339733389620363,10,[(0,5),(2,4)]),(12188222115305271435,10487518439406863499,21,[(1,4),(2,3),(3,4),(4,5)]),(12188222116377964683,11027950394691323019,21,[(1,4),(2,3),(3,4),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs200 : imgs200.all (C3Affine.valid donors) = true := by decide +kernel
def imgs240 : List C3Affine.Entry := [(13852679946361652427,11640431008621568139,20,[(0,4),(1,4),(2,4),(3,4),(4,5)]),(13852693192040009931,11640431009695047819,20,[(0,4),(1,4),(3,4),(4,5)]),(13874503533806535819,11640403520713437323,25,[(0,1),(2,3)]),(13874503533923976331,11640403520713445515,25,[(0,1),(2,3)]),(13874503534190314635,9917789857786414219,25,[(0,1),(1,3),(2,3)]),(13878692536052404363,651653552853533835,25,[(0,2),(1,3)]),(13878700232633798795,111221597569074315,25,[(0,2),(1,3)]),(13878729988786667659,5885231854227058891,36,[(1,2),(2,3),(3,5),(4,5)]),(13878729988904108171,6019663935327995019,45,[(0,1),(1,2),(2,3),(4,5)]),(13878737685368062091,6029345942791286987,36,[(1,2),(2,3),(3,5),(4,5)]),(13878737685485502603,5875830222228849803,45,[(0,1),(1,2),(2,3),(4,5)]),(13878745381949456523,5885234053250314443,36,[(1,2),(2,3),(3,5),(4,5)]),(13878745382066897035,6595561737677997195,45,[(0,1),(1,2),(2,3),(4,5)]),(13878755140115153035,6029209603349442763,36,[(1,2),(2,3),(3,5),(4,5)]),(13878755140232593547,6416262177513309323,45,[(0,1),(1,2),(2,3),(4,5)]),(13882083429913248907,651653553119872139,25,[(0,1),(1,3),(2,3)]),(13882117514773709963,111221597835412619,25,[(0,1),(1,3),(2,3)]),(13910321209239966859,10492343989147050123,43,[(0,1),(2,3),(3,4)]),(13912898204933058763,9338929816338985163,37,[(1,4),(2,5)]),(13915149987566874827,9339492766292406475,37,[(1,4),(2,5)]),(13915152186590130379,9483606854856634571,37,[(1,4),(2,5)]),(13915712938560471243,116158115484025035,21,[(1,4),(2,5),(4,5)]),(13915712955740078283,80692268418482379,21,[(1,4),(2,5),(4,5)]),(13915715137583726795,260273303543103691,21,[(1,4),(2,5),(4,5)]),(13915741525862793419,10563822278415777931,37,[(0,1),(1,4),(2,5),(3,4),(4,5)]),(13915741542639747275,9339492784562782411,37,[(1,5),(2,4),(4,5)]),(13915741543159840971,10631983255034037387,45,[(0,1),(1,2),(2,3),(4,5)]),(13917613168205804683,13864945136011890827,63,[(1,4),(2,3),(3,4),(4,5)]),(13917613168340021387,13862974811174916235,63,[(1,4),(2,3),(3,4),(4,5)]),(13917613170353280139,1750522859696997515,34,[(0,4),(1,3),(2,4),(3,5),(4,5)]),(13924719930765504715,9918409965769633931,36,[(0,5),(1,5),(3,5),(4,5)]),(13924719948213535947,11640413553874477195,20,[(0,4),(1,4),(2,4),(3,4),(4,5)]),(13924719999483932875,11641046856465686667,20,[(0,4),(1,4),(3,4),(4,5)]),(13924719999752360139,11640483906512265355,20,[(0,4),(1,4),(3,4),(4,5)]),(13924722129788760267,12188224177964363915,36,[(0,5),(1,5),(3,5),(4,5)]),(13924722198507188427,11641064173773824139,20,[(0,4),(1,4),(3,4),(4,5)]),(13924722198775615691,11640501223820402827,20,[(0,4),(1,4),(3,4),(4,5)]),(13924746336492602571,11640483905438785675,20,[(0,4),(1,4),(2,4),(3,4),(4,5)]),(13924746388031426763,11640413554947956875,20,[(0,4),(1,4),(3,4),(4,5)]),(13924761729655391435,11640501222746923147,20,[(0,4),(1,4),(2,4),(3,4),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs240 : imgs240.all (C3Affine.valid donors) = true := by decide +kernel
def imgs280 : List C3Affine.Entry := [(13935032388032974987,13917604372280553611,63,[(1,3),(2,5),(3,5),(4,5)]),(13935041340186596491,10490162488279331019,34,[(0,3),(1,4),(2,5),(3,5),(4,5)]),(13935050136027959435,1345765056877470859,20,[(0,5),(1,5),(3,5),(4,5)]),(13935050187819222155,10503289817015813259,18,[(0,3),(1,4),(2,5)]),(13935979135991312587,11572613131298721931,49,[(0,4),(1,4),(2,4),(3,4)]),(13935979136259739851,11572605434717327499,49,[(0,4),(1,4),(2,4),(3,4)]),(13935981335014568139,9846621768651162763,49,[(0,4),(2,4),(3,4)]),(13935981335282995403,9846587683790701707,49,[(0,4),(2,4),(3,4)]),(13946246529927131275,13874511230387930251,22,[(0,1),(2,3)]),(13946246529927139467,13874511230505370763,22,[(0,1),(2,3)]),(13946246530462961803,651661249434928267,25,[(0,2),(1,3)]),(13946256564096639115,6383969452334284939,34,[(0,5),(1,3),(2,5),(4,5)]),(13946256564127309963,7575418993097617547,48,[(0,2),(1,3),(2,5),(3,5),(4,5)]),(13946259724202984587,13884648590540066955,22,[(0,2),(1,3)]),(13946259724336940171,2387803166257500299,25,[(0,1),(2,3)]),(13946259724469322891,13874528685518800011,22,[(0,2),(1,2),(2,3)]),(13946259724603278475,651678704448357515,25,[(0,1),(1,3),(2,3)]),(13946274018843730059,6348503605268742283,34,[(0,5),(1,3),(2,5),(4,5)]),(13946274018874400907,5305604780902887563,48,[(0,2),(1,3),(2,5),(3,5),(4,5)]),(13946279360657150091,5838119170439431307,22,[(0,1),(2,3)]),(13946279360793461899,43679560746979467,22,[(0,2),(1,3)]),(13946279360927417483,11568109531675545739,25,[(0,1),(2,3)]),(13946279361059800203,47070454607824011,22,[(0,2),(1,2),(2,3)]),(13946279361193755787,9845495868748514443,25,[(0,1),(1,3),(2,3)]),(13946281853010886795,1246136383201920139,43,[(0,3),(1,3),(2,3)]),(13946282952405074059,5849766005047587019,36,[(1,3),(3,5),(4,5)]),(13946287350451585163,10461452023474974923,36,[(1,3),(3,5),(4,5)]),(13946291731318227083,13920216537295515851,36,[(1,3),(3,5),(4,5)]),(13946300407152165003,5849768204070842571,36,[(1,3),(3,5),(4,5)]),(13946304805198676107,10461454222498230475,36,[(1,3),(3,5),(4,5)]),(13946309186065318027,13920218736318771403,36,[(1,3),(3,5),(4,5)]),(13946314630928576651,9837315639426991243,22,[(0,1),(2,3)]),(13946322516608065675,12107676171459675275,49,[(2,3),(3,4)]),(13946323409841729675,9801849792361448587,22,[(0,1),(2,3)]),(13946339833916203147,12111067065117626507,49,[(1,3),(2,3),(3,4)]),(13946561127810909323,13843672815826388171,62,[(1,3),(3,4)]),(13946842310880838795,11568101835094151307,25,[(0,1),(2,3)]),(13946842311147177099,9845461783888053387,25,[(0,1),(1,3),(2,3)]),(13946854681271648395,13920216537563943115,36,[(1,3),(3,5),(4,5)]),(13946872136018739339,13920218736587198667,36,[(1,3),(3,5),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs280 : imgs280.all (C3Affine.valid donors) = true := by decide +kernel
def imgs320 : List C3Affine.Entry := [(13950264076963979403,13917050220401955979,43,[(0,1),(2,4)]),(13950545603480297611,129248075501835403,56,[(0,1),(1,2),(2,3)]),(13951038047097483467,9339492766275891403,37,[(1,4),(2,5)]),(13951038201867060363,13848176535545341131,62,[(1,3),(3,4)]),(13951038202133398667,13846206210708366539,62,[(1,3),(3,4)]),(13951040246120739019,9483606854840119499,37,[(1,4),(2,5)]),(13951064452707140811,12116731732901015691,25,[(0,4),(1,4),(4,5)]),(13951064452707173515,9846917520706285707,25,[(0,4),(1,4),(4,5)]),(13951064452973479115,12116731731828322443,25,[(0,4),(1,4),(4,5)]),(13951064452973511819,9846917519633592459,25,[(0,4),(1,4),(4,5)]),(13951064590146126987,13848176535578887371,62,[(1,3),(3,4)]),(13951064590412465291,13846206210741912779,62,[(1,3),(3,4)]),(13951066652216942795,11932892306154242187,27,[(0,1),(2,5),(3,4)]),(13951094002568675531,13951076547821617291,21,[(1,5),(2,4)]),(13952439117389549707,1804565024416777355,25,[(0,2),(1,3)]),(13953001929368187019,13874528685135021195,22,[(0,1),(2,3)]),(13953001929368195211,13874528685252461707,22,[(0,1),(2,3)]),(13953001929904017547,651678704182019211,25,[(0,2),(1,3)]),(13953015123910378635,13874511230771709067,22,[(0,2),(1,2),(2,3)]),(13953015124044334219,651661249701266571,25,[(0,1),(1,3),(2,3)]),(13953029418315456651,5305604781439754379,48,[(0,2),(1,3),(2,5),(3,5),(4,5)]),(13953070030369632395,9837333094174082187,22,[(0,1),(2,3)]),(13953078809282785419,9801867247108539531,22,[(0,1),(2,3)]),(13953360301437268107,9810874447973876875,22,[(0,1),(2,3),(3,5)]),(13953560619250664587,658382564281861259,25,[(0,1),(1,3),(2,3)]),(13953571597182095499,120821279592857739,27,[(0,1),(2,4),(4,5)]),(13953573796205351051,129300575323988107,27,[(2,4),(4,5)]),(13953574896341918859,11609766576207974603,49,[(0,1),(2,4),(4,5)]),(13953577936558802059,660352889118835851,25,[(0,1),(1,3),(2,3)]),(13953592213650056331,2979735009738674315,49,[(0,3),(1,3),(2,4),(4,5)]),(13953597659048625291,9916938973225469067,25,[(0,1),(1,3),(2,3)]),(13953613052211414155,695818736184378507,25,[(0,1),(1,3),(2,3)]),(13953627535459008651,10491879857799053515,34,[(0,5),(2,3),(3,5),(4,5)]),(13953632980320695435,1282151729453899915,37,[(1,4),(2,3),(3,4)]),(13953641759234109579,10492311965868769483,56,[(0,3),(1,4),(2,3),(3,4),(4,5)]),(13953641776380163211,11640410118152307851,43,[(0,1),(2,4)]),(13953641776413716619,11640410238411392139,43,[(0,1),(2,4)]),(13953641827785815179,263755746042491019,48,[(0,1),(1,3),(2,4),(4,5)]),(13953641827920031883,9484875983083581579,48,[(0,1),(1,3),(2,4),(4,5)]),(13957863901062541451,9810944747998577803,22,[(0,1),(2,3),(3,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs320 : imgs320.all (C3Affine.valid donors) = true := by decide +kernel
def imgs360 : List C3Affine.Entry := [(13987769432046596299,9339486186402509003,37,[(1,4),(2,5)]),(13987769432164036811,13951031467341541579,37,[(1,4),(2,5)]),(13989661966318481547,13935031288521347211,63,[(1,4),(2,3),(3,4),(4,5)]),(13989669662899875979,13935022509608194187,63,[(1,4),(2,3),(3,4),(4,5)]),(13991632291155456139,13934996172868735115,63,[(1,4),(2,3),(3,4),(4,5)]),(13991639987736850571,13934987393955582091,63,[(1,4),(2,3),(3,4),(4,5)]),(14007482593083147467,2964858875616211083,25,[(0,3),(1,3),(2,5),(3,4),(4,5)]),(14007490289664541899,2992964608521982091,48,[(0,4),(1,2),(2,3),(3,4)]),(14007764050879988939,659015866404614283,25,[(0,3),(1,3),(2,5),(3,4),(4,5)]),(14007771747461383371,840260412607075467,48,[(0,1),(1,2),(2,3)]),(14008052123327284427,10487808434780553355,60,[(0,2),(1,4),(4,5)]),(14008053222805365963,4110390578849825931,41,[(0,3),(1,3),(2,4),(3,4)]),(14009734375716963531,695044663421481099,25,[(0,3),(1,3),(2,5),(3,4),(4,5)]),(14009742072298357963,260273302769258699,57,[(1,2),(2,3),(3,4)]),(14017496120357605515,1282169526452277387,37,[(0,3),(1,2)]),(14018022786427310219,13946271818814103691,62,[(1,3),(4,5)]),(14018030483008704651,13946254364067012747,62,[(1,3),(4,5)]),(14018056871287771275,13946256425651314827,62,[(1,3),(4,5)]),(14025637866138289291,9339492783338054859,34,[(0,1),(1,4)]),(14025637866255729803,9483606871902282955,34,[(0,1),(1,4)]),(14025637866519970955,9483624326649373899,34,[(0,1),(1,4)]),(14025671950998750347,9339492784411795659,34,[(0,1),(1,4)]),(14025671951116190859,9483606872976023755,34,[(0,1),(1,4)]),(14025671951380432011,9483624327723114699,34,[(0,1),(1,4)]),(14057012293497286859,9338932015362240715,37,[(1,4),(2,5)]),(14057014492520542411,9483046103926468811,37,[(1,4),(2,5)]),(14059264076131102923,9339494965315662027,37,[(1,4),(2,5)]),(14059829242220277963,224771187139440843,37,[(1,4),(2,5)]),(14059829243294015691,6459300360183914635,20,[(0,5),(1,5),(2,3),(3,5)]),(14059830324535521483,260098495739883723,37,[(1,4),(2,5)]),(14059830325609259211,5306730681044607115,20,[(0,5),(1,5),(2,5)]),(14059843381303207115,9922594723665858699,22,[(0,4),(1,3),(2,4),(3,5)]),(14059843381569545419,11645195192655463563,22,[(0,4),(1,4),(2,3),(3,5),(4,5)]),(14059846698041106635,6423834513118371979,20,[(0,5),(1,5),(2,3),(3,5)]),(14061727256770032779,13864937439430496395,63,[(1,4),(2,3),(3,4),(4,5)]),(14061727256904249483,13862967114593521803,63,[(1,4),(2,3),(3,4),(4,5)]),(14061727258917508235,1750556944557458571,34,[(0,4),(1,3),(2,4),(3,5),(4,5)]),(14063687686170128523,13934993973845479563,63,[(1,4),(2,3),(3,4),(4,5)]),(14063968061634950283,13928264962683490443,63,[(1,4),(2,3),(3,4),(4,5)]),(14078267210354438283,13928264962684273803,63,[(1,3),(2,4),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs360 : imgs360.all (C3Affine.valid donors) = true := by decide +kernel
def imgs400 : List C3Affine.Entry := [(14078267210354446475,13928264962417935499,63,[(1,3),(2,4),(4,5)]),(14078434009704321227,6362225284899456139,60,[(0,3),(1,3),(2,4),(4,5)]),(14078547585819260043,13934993973846262923,63,[(1,3),(2,4),(4,5)]),(14078549784675005579,13864924296831353995,63,[(1,3),(2,4),(4,5)]),(14078549784808961163,13862953971994379403,63,[(1,3),(2,4),(4,5)]),(14078549786822481035,1246153786409403531,34,[(0,4),(1,3),(2,4),(3,5),(4,5)]),(14078593578309031051,10494666087906701515,34,[(0,3),(1,4),(2,5),(3,5),(4,5)]),(14079537988097819851,2964858874543517835,25,[(0,3),(1,3),(2,5),(3,4),(4,5)]),(14079546766877017291,11062013264101687435,60,[(0,2),(1,4),(4,5)]),(14079546767010972875,5270701883757211787,25,[(0,3),(1,3),(2,5),(3,4),(4,5)]),(14079546767411791051,10487804311611949195,60,[(0,2),(1,4),(4,5)]),(14079546783922406603,10620785569710489803,20,[(1,5),(2,4)]),(14079688606124885195,11066509029825364107,45,[(0,1),(1,4),(2,4)]),(14079827142476055755,11062005567636947083,60,[(0,2),(1,4)]),(14079995180890481867,5298883468622856331,48,[(0,4),(1,2),(2,3),(3,4),(4,5)]),(14081789770731635915,695044662348787851,25,[(0,3),(1,3),(2,5),(3,4),(4,5)]),(14081798566556222667,10605022971014693067,20,[(1,5),(2,4)]),(14081799666452686027,4856196653783470283,57,[(1,2),(2,3),(3,4)]),(14081811692244717771,9483610154314522827,57,[(1,2),(2,3),(3,4)]),(14089527326235992203,11640403658654666891,37,[]),(14089544780983083147,277724682605842635,37,[(0,3)]),(14090088077166157963,14018030483008696459,62,[(1,3),(4,5)]),(14090105531913248907,14018022786427302027,62,[(1,3),(4,5)]),(14090670544457343115,5306730630578479243,20,[(0,5),(1,5),(2,4),(3,5),(4,5)]),(14090675216375137419,13843672815560049867,62,[(1,3),(3,4)]),(14090692671122228363,13843672815442609355,62,[(1,3),(3,4)]),(14090934684929270923,6459933471649603723,20,[(0,5),(1,5),(2,5),(3,4)]),(14090952002237408395,6459370659135135883,20,[(0,5),(1,5),(2,5),(3,4)]),(14090952139676361867,6423904812069593227,20,[(0,5),(1,5),(2,5),(3,4)]),(14095152135661711563,9339494965299146955,37,[(1,4),(2,5)]),(14095156550820720843,224772269454684363,37,[(1,4),(2,5)]),(14095156551894458571,6388104577103732875,20,[(0,5),(1,5),(2,4),(3,5),(4,5)]),(14095174006641549515,6352075917523722379,20,[(0,5),(1,5),(2,4),(3,5),(4,5)]),(14095181840276021451,11071565683681968267,29,[(0,1),(1,5),(2,5),(3,4)]),(14095239976332600459,14025690574358623371,48,[(0,4),(1,4)]),(14095239976466817163,14025698270940017803,48,[(0,4),(1,4)]),(14096280526534258827,10632044552001962187,42,[(1,5),(2,5),(4,5)]),(14096280526534267019,10647807150697758923,42,[(1,5),(2,5),(4,5)]),(14096281608866017419,11627886525970149579,27,[(2,4),(3,5),(4,5)]),(14096281608866025611,11627884326946894027,27,[(2,4),(3,5),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs400 : imgs400.all (C3Affine.valid donors) = true := by decide +kernel
def imgs440 : List C3Affine.Entry := [(14096307945605484683,9810910800809854091,37,[(0,2),(1,3),(2,3),(3,4)]),(14096553205417947275,13953633031860564107,36,[(0,3),(1,3),(2,5),(4,5)]),(14096564183186584715,13953029418316243083,20,[(0,3),(1,3),(2,4),(4,5)]),(14096564183723451531,13946274018875187339,20,[(0,3),(1,3),(2,4),(4,5)]),(14096581501031589003,13946256564128096395,20,[(0,3),(1,3),(2,4),(4,5)]),(14096623299284217995,14025690625898492043,36,[(0,3),(1,3),(2,5),(4,5)]),(14096632078197371019,14025698322479886475,36,[(0,3),(1,3),(2,5),(4,5)]),(14097690083026318475,11071565682609266827,20,[(0,5),(1,5),(2,5),(3,4)]),(14097690083563185291,11071635982633967755,20,[(0,5),(1,5),(2,5),(3,4)]),(14097707400871322763,11071073170119499915,20,[(0,5),(1,5),(2,5),(3,4)]),(14097727346130863243,3570347835229765771,43,[(1,3),(2,3)]),(14097727346395104395,3534881988164223115,43,[(1,3),(2,3)]),(14097749181944083595,9899795233408077963,45,[(0,1),(1,5),(2,5),(4,5)]),(14097755864944391307,9917809648559509643,45,[(0,1),(1,4),(2,4)]),(14097755916350043275,263826097606799499,48,[(0,1),(1,3),(2,4),(4,5)]),(14097755916484259979,9484946334647890059,48,[(0,1),(1,3),(2,4),(4,5)]),(14097757978037104779,9899795181868470411,45,[(0,1),(1,5),(2,5),(4,5)]),(14162443501399482507,11568370116034086027,48,[(4,5)]),(14162443501665820811,11568370116300424331,48,[(4,5)]),(14169198901106876555,9845756452568092811,48,[(1,2),(4,5)]),(14412972860835415179,13946314682468184203,25,[(0,1),(2,3)]),(14412990315582506123,13953070081909239947,25,[(0,1),(2,3)]),(14414935489090995339,11640473872277745803,25,[(0,1),(2,3)]),(14419161944071127179,5885231852113129675,36,[(1,2),(2,3),(3,5),(4,5)]),(14419177337233916043,5885234051136385227,36,[(1,2),(2,3),(3,5),(4,5)]),(14421378627043373195,14068300910540378315,62,[(1,2),(2,5),(4,5)]),(14421378627043381387,14059293780005114059,62,[(1,2),(2,5),(4,5)]),(14421378627580240011,14063797310915104971,62,[(1,2),(2,5),(4,5)]),(14421400325654365323,120765341718594699,22,[(0,2),(1,2),(2,3)]),(14421413742695993483,13987799135920607435,62,[(1,2),(2,5),(4,5)]),(14422016326471300235,4056365868908594315,48,[(2,4),(3,4)]),(14422504511077917835,13951108553161093259,25,[(0,1),(2,4),(3,4),(4,5)]),(14422526225523434699,13957819989852737675,62,[(1,2),(2,4),(3,4)]),(14422526225556980939,13957793601573671051,62,[(1,2),(2,4),(3,4)]),(14422526225557013643,13953290139385254027,62,[(1,2),(2,4),(3,4)]),(14422570480434458763,13935050136279617675,56,[(0,1),(1,5),(3,5)]),(14422570480450187403,10490060234593452171,21,[(0,2),(1,5),(2,5),(3,5)]),(14422574603603062923,9405659177985261771,20,[(1,4),(3,4),(4,5)]),(14422574603618791563,9819847406138737803,49,[(3,4),(4,5)]),(14422579138985768075,9882387904229315723,10,[(0,4),(1,3),(2,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs440 : imgs440.all (C3Affine.valid donors) = true := by decide +kernel
def imgs480 : List C3Affine.Entry := [(14425072849211674763,13953623153020290187,43,[(0,2),(1,2)]),(14430407524659283083,9423673576091828427,37,[(1,3)]),(14440531828073850059,277688484905382091,37,[(1,2),(2,3),(3,4)]),(14484459808152146059,14059856712745373899,62,[(1,2),(2,5),(4,5)]),(14484462007175401611,14057604930111557835,62,[(1,2),(2,5),(4,5)]),(14485030454839788683,14096555404810298507,62,[(1,2),(2,4),(3,4)]),(14485047909586879627,14096555404273431691,62,[(1,2),(2,4),(3,4)]),(14486691679487444107,13884640893958672523,22,[(0,2),(1,3)]),(14486691679753782411,13874494600658338955,22,[(0,2),(1,2),(2,3)]),(14486711316077921419,43671864165585035,22,[(0,2),(1,3)]),(14486711316344259723,47036369747362955,22,[(0,2),(1,2),(2,3)]),(14486714907689533579,5849766007161516235,36,[(1,3),(3,5),(4,5)]),(14486732362436624523,5849768206184771787,36,[(1,3),(3,5),(4,5)]),(14486993083095368843,13850441409406193867,62,[(1,2),(2,3),(3,4)]),(14489218219748126923,9627160192473919691,37,[(1,4),(2,5)]),(14492871072642551947,14079547883818869963,34,[(0,3),(1,4),(2,4),(3,4)]),(14492948020602385547,13878769432879472779,34,[(0,3),(1,4),(2,3),(3,4)]),(14493431823034790027,14068300893360771275,62,[(1,2),(2,5),(4,5)]),(14493431823034798219,14059293762825507019,62,[(1,2),(2,5),(4,5)]),(14493431823571656843,14063797293735497931,62,[(1,2),(2,5),(4,5)]),(14493433885157019787,10461468535325484235,34,[(0,1),(1,2),(2,3),(3,4)]),(14493440327506248843,118513559084778635,22,[(0,2),(1,2),(2,3)]),(14493469137710665867,13985547336107184331,62,[(1,2),(2,5),(4,5)]),(14493487761475027083,4856723406034333899,36,[(1,5),(4,5)]),(14493492158351328395,13953592230830710923,41,[(0,1),(2,5),(3,5),(4,5)]),(14493502123059490955,696147353076285579,48,[(0,2),(1,3),(2,4),(3,4),(4,5)]),(14493502123596357771,9917267590117376139,48,[(0,2),(1,3),(2,4),(3,4),(4,5)]),(14493510781577245835,3001943082902275211,48,[(0,2),(1,3),(2,4),(3,4)]),(14493510833116853387,263775401926758539,48,[(0,1),(1,3),(2,4)]),(14493722093968209035,14489246807687979211,18,[(0,4),(1,3),(2,5),(3,5),(4,5)]),(14493792445532517515,9627160192505376971,49,[(0,4),(1,4),(2,4),(3,4)]),(14493994772985853067,1282151711169881227,37,[(1,4),(2,3),(3,4)]),(14494003551765050507,1255974538367247499,41,[(0,1),(2,4),(3,5),(4,5)]),(14494003568944657547,14096321140147668107,62,[(1,2),(2,4),(3,4)]),(14494055108304749707,14096553205283730571,62,[(1,2),(2,4),(3,4)]),(14494065124416205963,6532528866392835211,62,[(0,2),(1,2),(2,4)]),(14494065124516868235,13935015003447137419,56,[(0,1),(1,5),(3,5)]),(14494065124518965387,10487527218320016523,21,[(1,4),(2,3),(3,4),(4,5)]),(14494071721485972619,11080021890321899723,60,[(0,4),(1,2),(2,4)]),(14494072820997600395,5288169550679942283,56,[(0,1),(1,4),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs480 : imgs480.all (C3Affine.valid donors) = true := by decide +kernel
def imgs520 : List C3Affine.Entry := [(14494285044175380619,13953623153702913163,62,[(1,2),(2,4),(3,4),(4,5)]),(14494285045248860299,14078567104133764235,48,[(0,1),(1,3),(2,5),(4,5)]),(14494336584853536907,11054707903225169035,10,[(0,5),(1,4),(3,4)]),(14494355344200081547,14097707539116631179,10,[(0,1),(1,2),(2,5),(3,4)]),(14494355395739689099,584126979676344459,38,[(0,2),(1,4),(3,4)]),(14496316924229629067,1282147313156932747,37,[(1,4),(2,3),(3,4)]),(14498251945105739915,13915598607638086859,62,[(1,2),(2,5)]),(14504709239075808395,14496035449253180555,10,[(0,3),(1,5),(2,4),(3,5),(4,5)]),(14504725714586354827,5867779306175885515,36,[(1,3),(3,4)]),(14504725714821235851,5867642966734041291,36,[(1,3),(3,4)]),(14504725714852693131,5867781505199141067,36,[(1,3),(3,4)]),(14510892050367689867,13878769432762032267,34,[(0,3),(1,4),(2,3),(3,4)]),(14510918387241373835,14439427866309742731,18,[(0,3),(1,4),(2,3),(4,5)]),(14510918387777196171,14439427866829836427,18,[(0,3),(1,4),(2,3),(4,5)]),(14511448146191896715,678112132312912011,48,[(0,2),(1,5),(2,3),(4,5)]),(14511454726014682251,6009644893444796619,36,[(1,4)]),(14511454811342550155,3001969470778691723,48,[(0,2),(1,4),(2,3)]),(14511454862882157707,263801790608475275,48,[(0,1),(1,4),(2,3),(3,4)]),(14511464638900642955,11079721722577986699,34,[(0,3),(1,5),(2,4)]),(14511481199755841675,9486072235560317067,27,[(0,2),(1,2),(2,4),(4,5)]),(14511481200291664011,9486072234487623819,27,[(0,2),(1,2),(2,4),(4,5)]),(14511481251295449227,9486063439467295883,27,[(0,2),(1,2),(2,4),(4,5)]),(14511481251831271563,9486063438394602635,27,[(0,2),(1,2),(2,4),(4,5)]),(14511483261844508811,9899232369354002571,48,[(0,2),(1,5),(2,3),(4,5)]),(14511506265355895947,3570349896814067851,36,[(0,3),(1,3)]),(14511506265590776971,3534884049748525195,36,[(0,3),(1,3)]),(14513137253111608459,11080030669101097163,60,[(0,3),(1,2),(2,3),(3,4)]),(14561271415739543755,9699213388465336523,37,[(1,4),(2,5)]),(14566056747756467339,1282151711201338507,41,[(0,1),(2,4),(3,5),(4,5)]),(14566122718454133899,3198443385371545739,48,[(1,4),(2,4),(3,4)]),(14997899648125141131,11045960376398431371,41,[(0,2),(1,3)]),(14999110122910019787,4740933835274862795,20,[(1,4),(3,4),(4,5)]),(14999110123027460299,13946291473620156619,20,[(1,4),(3,4),(4,5)]),(14999110140475491531,57182525608743051,48,[(3,4),(4,5)]),(14999112321933275339,4740951290021953739,20,[(1,4),(3,4),(4,5)]),(14999112322050715851,13946308928367247563,20,[(1,4),(3,4),(4,5)]),(14999869972962115723,11045960376366974091,41,[(0,2),(1,3)]),(15001080447746994379,4740933835274895499,20,[(1,4),(3,4),(4,5)]),(15001080447864434891,13946291473620189323,20,[(1,4),(3,4),(4,5)]),(15001080465312466123,57190222190137483,48,[(3,4),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs520 : imgs520.all (C3Affine.valid donors) = true := by decide +kernel
def imgs560 : List C3Affine.Entry := [(15001082646770249931,4740951290021986443,20,[(1,4),(3,4),(4,5)]),(15001082646887690443,13946308928367280267,20,[(1,4),(3,4),(4,5)]),(15026017663908365451,6459300359110434955,62,[(0,3),(1,3),(2,3),(3,5),(4,5)]),(15026025360489759883,6423834512044892299,62,[(0,3),(1,3),(2,3),(3,5),(4,5)]),(15027143563116070027,14162452434660937867,48,[(4,5)]),(15027143563815208075,14162452435360075915,48,[(4,5)]),(15027151259697464459,14162460131242332299,48,[(4,5)]),(15027151260396602507,14162460131941470347,48,[(4,5)]),(15027423938901755019,9334560648938696843,25,[(0,1),(2,3)]),(15027423939019195531,9334560648938705035,25,[(0,1),(2,3)]),(15027450121022391435,13952439116853719179,25,[(0,1),(2,3)]),(15027450121139831947,13952439116853727371,25,[(0,1),(2,3)]),(15031928569317082251,14440259149089752267,49,[(0,2),(1,4)]),(15031928569434522763,13863939134274684107,49,[(0,2),(1,4)]),(15031936265898476683,14440259149056206027,49,[(0,2),(1,4)]),(15031936266015917195,13863939134241137867,49,[(0,2),(1,4)]),(15034435524930618507,10635967419538239691,34,[(0,1),(1,4),(3,4)]),(15061202035736102027,11640434427298107531,25,[(0,1),(2,3)]),(15061482411201184907,9334593617107669131,25,[(0,1),(2,3)]),(15070748822311563467,264901284387132555,22,[(0,1),(2,3),(3,4),(4,5)]),(15070879662198780107,6414579922709300363,62,[(0,4),(1,4),(2,4),(3,4)]),(15071910043499921547,93218177395511435,45,[(0,1),(1,2),(2,5),(3,5),(4,5)]),(15072434646520218763,1282169320264487051,27,[(1,4),(3,4),(4,5)]),(15072997304414007499,13946289549474840715,20,[(1,4),(3,4),(4,5)]),(15072999503437263051,13946307004221931659,20,[(1,4),(3,4),(4,5)]),(15073000604945379531,5281381389880574091,20,[(1,4),(3,4),(4,5)]),(15073000622124986571,10634841519631397067,49,[(0,1),(1,5),(3,5)]),(15073129245809340619,13946256564126007435,20,[(1,4),(3,4),(4,5)]),(15073131444832596171,13946274018873098379,20,[(1,4),(3,4),(4,5)]),(15073135842879107275,13946291611059142795,20,[(1,4),(3,4),(4,5)]),(15073136942390735051,13946291679778619531,20,[(1,4),(3,4),(4,5)]),(15073139141413990603,13946309134525710475,20,[(1,4),(3,4),(4,5)]),(15096104932714267787,13878733063363809419,22,[(0,2),(1,3)]),(15096104932848223371,11640433344966348939,25,[(0,1),(2,3)]),(15097230832616916107,6416270956426462347,62,[(0,3),(1,3),(2,3)]),(15097509009196893323,111221597432762507,25,[(0,1),(2,3)]),(15098333642766983307,1804578357135851659,60,[(0,2),(1,3),(4,5)]),(15098356715348083851,9267051442982932619,22,[(0,2),(1,3)]),(15098356715482039435,11568380148974932107,25,[(0,1),(2,3)]),(15098894393697149067,129247747508588683,56,[(0,1),(1,2),(2,3),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs560 : imgs560.all (C3Affine.valid donors) = true := by decide +kernel
def imgs600 : List C3Affine.Entry := [(15098896455281451147,129247799048196235,56,[(0,1),(1,2),(2,3),(4,5)]),(15098919390423598219,43679423308025995,22,[(0,2),(1,3)]),(15098919390557553803,11568107470091243659,25,[(0,1),(2,3)]),(15099445249173406859,2381038008650748043,25,[(0,1),(2,3)]),(15099447310757708939,11602158245691838603,25,[(0,1),(2,3)]),(15099479334033867915,111223796456018059,25,[(0,1),(2,3)]),(15099481532906128523,10419709151502450827,38,[(0,2),(1,3)]),(15099482288971367563,11639594417594355851,25,[(0,1),(2,3)]),(15099482340510975115,11568099773509849227,25,[(0,1),(2,3)]),(15099482426410321035,11637624092757381259,25,[(0,1),(2,3)]),(15099482615250732171,10487228029040107659,41,[(0,1),(2,3)]),(15099490328462279819,14087300815070220427,45,[(0,1),(1,2),(2,3)]),(15099490328994956427,9477866596456517771,45,[(0,1),(1,2),(2,3)]),(15106211368845734091,14078576123561940107,18,[(0,4),(1,5),(2,3),(3,4),(4,5)]),(15106214667380617419,120821280666584203,22,[(0,1),(2,3),(3,4),(4,5)]),(15106496125177458891,14439414724162798731,48,[(1,4),(2,4)]),(15134234604358362315,12178590410795697291,49,[(1,3),(2,4)]),(15136204929195336907,12178590411062035595,49,[(1,3),(2,4)]),(15138295120140726475,9908810284518129803,49,[(1,4),(2,3),(3,4),(4,5)]),(15138302816722120907,9908827739265220747,49,[(1,4),(2,3),(3,4),(4,5)]),(15138435649326313675,6451455345711939723,62,[(0,4),(1,4),(2,4),(4,5)]),(15138435649443754187,6415989498646397067,62,[(0,4),(1,4),(2,4),(4,5)]),(15140546902774542539,9908812483541385355,49,[(1,4),(2,3),(3,4),(4,5)]),(15140554599355936971,9908829938288476299,49,[(1,4),(2,3),(3,4),(4,5)]),(15140687431960129739,6451453146688684171,62,[(0,4),(1,4),(2,4),(4,5)]),(15140687432077570251,6415987299623141515,62,[(0,4),(1,4),(2,4),(4,5)]),(15140690747808837835,15106527066123715723,36,[(0,4),(1,4),(2,4)]),(15140694029029896395,5957492030899795083,48,[(0,1),(3,4)]),(15140694029147336907,5957499727481189515,48,[(0,1),(3,4)]),(15140694235201958091,11052720121910186123,41,[(0,3),(1,5),(2,3),(3,5),(4,5)]),(15142517502240916619,10487509350454699147,41,[(0,1),(2,4),(3,5),(4,5)]),(15142525198822311051,10488072300408120459,41,[(0,1),(2,4),(3,5),(4,5)]),(15142533736969569419,10487509349381219467,41,[(0,1),(2,5),(3,4)]),(15142542515815875723,9447044813738496203,18,[(0,1),(1,5),(3,5)]),(15142542533062590603,15027137773770679435,41,[(0,1),(2,5),(3,4)]),(15142678870352741579,10476651691245585611,36,[(1,5),(2,4),(4,5)]),(15142678870470182091,10620765779809813707,36,[(1,5),(2,4),(4,5)]),(15144487827077891211,10487509487893652619,41,[(0,1),(2,4),(3,5),(4,5)]),(15144495523659285643,10488072437847073931,41,[(0,1),(2,4),(3,5),(4,5)]),(15144504061806544011,10487509486820172939,41,[(0,1),(2,5),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs600 : imgs600.all (C3Affine.valid donors) = true := by decide +kernel
def imgs640 : List C3Affine.Entry := [(15144512840652850315,2399061186575650955,27,[(1,5),(3,5)]),(15144512857899565195,15027137911209632907,41,[(0,1),(2,5),(3,4)]),(15144649195189716171,10478903473879401675,36,[(1,5),(2,4),(4,5)]),(15144649195307156683,10623017562443629771,36,[(1,5),(2,4),(4,5)]),(15144913061186389195,15144631603389547723,36,[(1,4),(2,5)]),(15144930652986557643,10460889092549788875,36,[(1,5),(2,4),(4,5)]),(15144930653103998155,10605003181114016971,36,[(1,5),(2,4),(4,5)]),(15168992520558650507,6416542550964880523,62,[(0,3),(1,3),(2,3),(3,4)]),(15169001162032850059,11640413554945867915,20,[(1,3),(2,4),(4,5)]),(15169001299471803531,11640431009692958859,20,[(1,3),(2,4),(4,5)]),(15169568801985447051,9483063576792948939,34,[(0,1),(1,4),(3,4)]),(15169568801987544203,9483046122045857995,34,[(0,1),(1,4),(3,4)]),(15170127061872583819,6459404746025631883,20,[(0,5),(1,5),(2,5),(3,4)]),(15170127199311537291,6423938898960089227,20,[(0,5),(1,5),(2,5),(3,4)]),(15170129552915612811,5840722798354661515,43,[(0,3),(1,3),(2,3)]),(15170129552917709963,5876188645420204171,43,[(0,3),(1,3),(2,3)]),(15170404293522277515,14078567241569571979,53,[(0,1),(1,4),(2,5),(3,5),(4,5)]),(15170413227054253195,13946279653987631243,34,[(0,2)]),(15170944291033100427,1804648709673485451,41,[(0,2),(1,3),(4,5)]),(15170944291033108619,1804578358109176971,41,[(0,2),(1,3),(4,5)]),(15170945390648534155,9334588001020579979,21,[(4,5)]),(15170946490022801547,14017462035497136267,37,[]),(15170946490022809739,14017469732078530699,37,[]),(15170946490559668363,14089517430511808651,37,[]),(15170951987614494859,1264216754389025931,41,[(0,2),(1,3),(4,5)]),(15170951987614503051,1264146402824717451,41,[(0,2),(1,3),(4,5)]),(15170954186604195979,14017462035497144459,37,[]),(15170954186604204171,14017469732078538891,37,[]),(15170954187141062795,14089517430511816843,37,[]),(15170962707956671627,14498842108624134347,18,[(0,3),(1,5),(2,4),(3,4),(4,5)]),(15170978375893569675,5839803624233141387,41,[(0,2),(1,3),(4,5)]),(15170979475401003147,15073023847313753227,36,[(0,3),(1,3),(2,3),(3,5),(4,5)]),(15170980574883270795,93219225367531659,37,[(0,3),(1,2)]),(15170987171982397579,15072997459034686603,36,[(0,3),(1,3),(2,3),(3,5),(4,5)]),(15170991501450986635,14494073920508966027,50,[(0,3),(1,3),(2,4)]),(15171539126440739979,15170946472980292747,60,[(0,1),(2,3)]),(15171539126558180491,15170954169561687179,60,[(0,1),(2,3)]),(15171820584619263115,14999834857309503627,41,[(0,1),(2,3)]),(15171820584621360267,14997864532472529035,41,[(0,1),(2,3)]),(15174323708856922315,5885232970935070923,62,[(0,3),(1,3),(2,3),(3,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs640 : imgs640.all (C3Affine.valid donors) = true := by decide +kernel
def imgs680 : List C3Affine.Entry := [(15174323708974362827,5885094432469971147,62,[(0,3),(1,3),(2,3),(3,5)]),(15174331405438316747,5849767123869528267,62,[(0,3),(1,3),(2,3),(3,5)]),(15174331405555757259,5849628585404428491,62,[(0,3),(1,3),(2,3),(3,5)]),(15175449608763764939,14166929509269426315,34,[(0,3),(2,3),(3,4)]),(15175449608881205451,14166955897548492939,34,[(0,3),(2,3),(3,4)]),(15175449608897720523,14166963594129887371,34,[(0,3),(2,3),(3,4)]),(15175457305345159371,15035024725724152971,36,[(0,3),(1,3),(2,3),(3,4)]),(15175457305462599883,15034998337445086347,36,[(0,3),(1,3),(2,3),(3,4)]),(15175457305479114955,15035032422305547403,36,[(0,3),(1,3),(2,3),(3,4)]),(15176012558851141835,11928674578627612811,43,[(0,4),(1,4),(2,4)]),(15176020255432536267,11070738849613530251,45,[(0,4),(2,4)]),(15177138802107134091,12188223214816900235,56,[(0,5),(2,3),(3,5)]),(15177138802107142283,12188223215889593483,56,[(0,5),(2,3),(3,5)]),(15177146498688528523,9918409002622170251,56,[(0,5),(2,3),(3,5)]),(15177146498688536715,9918409003694863499,56,[(0,5),(2,3),(3,5)]),(15178541916376577163,14076717534731858123,34,[(0,1),(1,4),(3,4)]),(15178546297109263499,10456948423847604427,49,[(0,1),(2,4),(4,5)]),(15178546297243480203,14996576848237064395,49,[(0,1),(2,4),(4,5)]),(15178546297243488395,14996576848119623883,49,[(0,1),(2,4),(4,5)]),(15178549612957971595,14076717534865813707,34,[(0,1),(1,4),(3,4)]),(15178553993690657931,10456950622870859979,49,[(0,1),(2,4),(4,5)]),(15178553993824874635,14996579047260319947,49,[(0,1),(2,4),(4,5)]),(15178553993824882827,14996579047142879435,49,[(0,1),(2,4),(4,5)]),(15178559302025659531,11609869928304505035,49,[(0,1),(2,5)]),(15178559302143100043,11609872127327760587,49,[(0,1),(2,5)]),(15178575932522808459,9445891426191962315,49,[(0,1),(1,3),(2,5)]),(15178593386886120587,9304026921238294731,49,[(0,1),(2,5)]),(15178593387003561099,9304029120261550283,49,[(0,1),(2,5)]),(15242440034733040779,9334623116673192075,21,[(4,5)]),(15242448813646193803,1822597135370339467,60,[(0,2),(1,3)]),(15242468622068925579,1282164905342977163,60,[(0,2),(1,3),(4,5)]),(15243574713485927563,6459863172697596043,36,[(0,5),(1,5),(2,5),(3,4),(4,5)]),(15243594521572852875,5875625695902990475,43,[(0,3),(1,3),(2,3)]),(15565612890465551499,13946312620883882123,25,[(0,1),(2,3)]),(15565876635817264267,13917041422329229451,25,[(0,1),(2,3)]),(15566437386747430027,4693678181567475851,25,[(0,1),(2,3)]),(15566449618625545355,3009298936888344715,49,[(1,3),(2,5),(4,5)]),(15566449618627642507,9481947709913186507,49,[(0,1),(1,3),(2,5),(4,5)]),(15566449619161367691,5306730682118086795,50,[(0,3),(1,3),(2,5),(4,5)]),(15567575518400529547,14432672535487500427,48,[(2,3),(4,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs680 : imgs680.all (C3Affine.valid donors) = true := by decide +kernel
def imgs720 : List C3Affine.Entry := [(15567855894186214539,9334631000503005323,25,[(0,1),(2,3)]),(15572360524601541771,14440259149089784971,49,[(0,2),(1,4)]),(15574300131649171595,11053534911997985931,49,[(0,2),(1,3),(3,5),(4,5)]),(15574300131649179787,11035520530668373131,49,[(0,2),(1,3),(3,5),(4,5)]),(15574300132186038411,11052409012095337611,49,[(0,2),(1,3),(3,5),(4,5)]),(15574304529562518667,6362222003357012107,48,[(2,4),(3,4),(4,5)]),(15574867479831299211,10487526960753037515,18,[(0,1),(1,4),(3,4),(4,5)]),(15575148955057833099,15574335247301791883,22,[(0,2),(1,4),(3,4),(4,5)]),(15575430137725087947,4741072373739962571,20,[(1,4),(3,4),(4,5)]),(15575430292345767051,5965769996247519435,18,[(0,1),(1,2),(2,4),(3,4),(4,5)]),(15575430412854674571,10494880750103736459,25,[(0,1),(2,4),(3,4),(4,5)]),(15575432336748343499,4741089828487053515,20,[(1,4),(3,4),(4,5)]),(15575440050514601099,6019103184397829259,62,[(0,2),(1,2),(3,4)]),(15575448829427754123,13946326639776669835,41,[(0,1),(3,4)]),(15575456680441332875,9411016014605603019,18,[(0,1),(1,2),(2,4),(3,4),(4,5)]),(15575456680977155211,10563937519211401419,18,[(0,1),(1,2),(2,4),(3,4),(4,5)]),(15575456749162906763,9481947572474241227,49,[(0,1),(1,3),(2,5),(4,5)]),(15575464377206228107,5965771078579278027,18,[(0,1),(1,2),(2,4),(3,4),(4,5)]),(15636536887998727307,13878725366782414987,22,[(0,2),(1,3)]),(15636544584580121739,13946279361192972427,22,[(0,2),(1,3)]),(15636826042376963211,9334593617643491467,22,[(0,2),(1,3)]),(15637388717452477579,111221597968584843,22,[(0,2),(1,3)]),(15637662787901375627,6026957820715626699,62,[(0,2),(1,2),(3,4)]),(15637662788005971083,5263417570017706123,37,[(0,4),(1,2),(3,4)]),(15637670484469925003,5195863575638605963,37,[(0,4),(1,2),(3,4)]),(15637670484482770059,15070887358780174539,56,[(0,2),(3,4)]),(15637943163471053963,10487263145732653195,38,[(0,2),(1,3)]),(15637951942279611531,10487228030080041099,41,[(0,1),(2,3)]),(15638788670632543371,9267043746401538187,22,[(0,2),(1,3)]),(15639351345708057739,43671726726631563,22,[(0,2),(1,3)]),(15639913488190588043,10419709151385010315,38,[(0,2),(1,3)]),(15639914570535191691,10487228030113587339,41,[(0,1),(2,3)]),(15646354427388142731,11034780492205687947,10,[(0,5),(1,3),(4,5)]),(15646396070755615883,15140692946832093387,57,[(0,2),(2,4),(3,4)]),(15647197752806645899,11061731787797742731,49,[(1,4),(3,4),(4,5)]),(15647205449270599819,14493492158334813323,56,[(0,1),(1,4),(3,4),(4,5)]),(15648324752107676811,11036743120461268107,10,[(0,5),(1,3),(4,5)]),(15648358699011196043,14076718617181057227,51,[(0,2),(1,2),(2,4),(3,4)]),(15718978252362265739,14494065124550161547,10,[(0,1),(1,5),(2,3),(3,4),(4,5)]),(15719023280586278027,129230208593073291,41,[(0,1),(2,5),(3,4)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs720 : imgs720.all (C3Affine.valid donors) = true := by decide +kernel
def imgs760 : List C3Affine.Entry := [(16213281314165805195,15099456038131254411,22,[(0,1),(2,3)]),(16221441752780816523,13946042141142982795,43,[(0,1),(2,5),(3,4),(4,5)]),(16221443814365085899,9339492783489041611,37,[(1,5),(2,4),(4,5)]),(16221443814365118603,9339492783755379915,37,[(1,5),(2,4),(4,5)]),(16222253329048449163,15027416036161930379,22,[(0,1),(2,3)]),(16222253329048457355,15027416036279370891,22,[(0,1),(2,3)]),(16222816141562917003,13874494600274560139,22,[(0,1),(2,3)]),(16222816141562925195,13874494600392000651,22,[(0,1),(2,3)]),(16222884242564362379,9837299009313621131,22,[(0,1),(2,3)]),(16222884294103969931,14412956230722045067,22,[(0,1),(2,3)]),(16222893021477515403,9801833162248078475,22,[(0,1),(2,3)]),(16223174513631998091,9810840363113415819,22,[(0,1),(2,3),(3,5)]),(16223447192515425419,1282151728380420235,37,[(1,4),(2,3),(3,4)]),(16223447244055294091,14096553205417955467,48,[(0,1),(1,3),(2,4),(4,5)]),(16223455971428839563,10492311965868802187,56,[(0,3),(1,4),(2,3),(3,4),(4,5)]),(16223455988574893195,11640410117885969547,43,[(0,1),(2,4)]),(16223455988608446603,11640410238145053835,43,[(0,1),(2,4)]),(16223456039980545163,263755746042499211,48,[(0,1),(1,3),(2,4),(4,5)]),(16223456040114761867,9484875983083589771,48,[(0,1),(1,3),(2,4),(4,5)]),(16227678113257271435,9810910663138116747,22,[(0,1),(2,3),(3,5)])]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okimgs760 : imgs760.all (C3Affine.valid donors) = true := by decide +kernel
def imgs := imgs0 ++ imgs40 ++ imgs80 ++ imgs120 ++ imgs160 ++ imgs200 ++ imgs240 ++ imgs280 ++ imgs320 ++ imgs360 ++ imgs400 ++ imgs440 ++ imgs480 ++ imgs520 ++ imgs560 ++ imgs600 ++ imgs640 ++ imgs680 ++ imgs720 ++ imgs760
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 50000 in
theorem imgsOK : imgs.all (C3Affine.valid donors) = true := by
  simp only [imgs,List.all_append,Bool.and_self,okimgs0,okimgs40,okimgs80,okimgs120,okimgs160,okimgs200,okimgs240,okimgs280,okimgs320,okimgs360,okimgs400,okimgs440,okimgs480,okimgs520,okimgs560,okimgs600,okimgs640,okimgs680,okimgs720,okimgs760]
def available := donors ++ imgs.map Prod.fst
theorem donor {s : Nat} (bound : 1 ≤ s) : ∀ m ∈ donors, ∀ x y z, Marked 24 s m x y z → LightExcluded s 24 m x y z := by
  intro m hm x y z mark
  obtain ⟨⟨a,d⟩,h,rfl⟩ := List.mem_map.mp hm
  exact C24Far.applyCheck (d:=d) (List.all_eq_true.mp bank24OK (a,d) h) bound mark
theorem covered {m x y z s : Nat} (bound : 1 ≤ s) (hm : m ∈ available) (mark : Marked 24 s m x y z) : LightExcluded s 24 m x y z := by
  rcases List.mem_append.mp hm with h | h
  · exact donor bound _ h _ _ _ mark
  obtain ⟨⟨a,d,b,ps⟩,e,rfl⟩ := List.mem_map.mp h
  exact useAny (List.all_eq_true.mp imgsOK (a,d,b,ps) e) (donor bound) mark
end C3Low
end
section
namespace C3Low
open SFE SFS SPP SPL SnakeForestCert SnakeForestJointBudget
def collect : Nat → State → Nat → List Nat
| 0,_,_ => []
| k+1,s,av =>
  let front := if k+1 ≤ 11 then eM l6 (k+1) 24 0 s av else []
  if jointBudget l6 24 (s.selected ||| s.free) then
    front ++ (next l6 s).flatMap (fun t => collect k t (xS l6 t.x av))
  else []
open C3Rank12 C3Rows
set_option maxHeartbeats 600000000 in
theorem collects {r n : Nat} (hr : 1 ≤ r ∧ r ≤ 11) (s : State) (a m : Nat)
    (h : m ∈ eM l6 r 24 n s a) : m ∈ collect (r+n) s a := by
  induction n generalizing s a with
  | zero =>
    rw [Nat.add_zero]
    cases r with
    | zero => omega
    | succ r =>
      rw [collect,if_pos hr.2]
      split
      · exact List.mem_append_left _ h
      · rename_i hj
        simp [eM,hj] at h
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
theorem descend {r n : Nat} (hr : 1 ≤ r ∧ r ≤ 11) (v : C3Rank12.Node) (m : Nat) (k : Nat)
    (h : m ∈ eM l6 r 24 (n+k) v.1 v.2) :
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
theorem low_front {r m : Nat} (hr : 1 ≤ r ∧ r ≤ 11) (h : m ∈ masks 24 r) :
    ∃ w ∈ stems, m ∈ collect 17 w.1 w.2 := by
  unfold masks at h
  rw [show 24-r=17-r+7 by omega] at h
  have u := descend (n:=17-r) hr (starting l6,startAvailable l6) m 7 h
  rw [show r+(17-r)=17 by omega] at u
  exact u
set_option maxHeartbeats 600000000 in
theorem children {s : State} {a : Nat} {l : List Nat}
    (kids : ∀ t ∈ next l6 s,
      (collect 16 t (xS l6 t.x a)).all l.contains = true) :
    (collect 17 s a).all l.contains = true := by
  apply List.all_eq_true.mpr
  intro m mem
  rw [collect,if_neg (by decide : ¬ 16+1 ≤ 11)] at mem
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
def l00 : List Nat := [224771187139440843,224771189284827339,224772269454684363,224772271600070859,260098495739883723,260098497885270219,277688484905382091,4714858901080666315,4714861100103921867,4856723406034333899,4856724488349577419,5849628585404428491,5849766005047587019,5849766007161516235,5849767123869528267,5849768204070842571,5849768206184771787,5865391184100225227,5865528603743383755,5865528605857312971,5865529722565325003,5865530802766639307,5865530804880568523,5867642966734041291,5867779306175885515,5867781505199141067,5885094432469971147,5885231852113129675,5885231854227058891,5885232970935070923,5885234051136385227,5885234053250314443,5991630512115183819,6009644893444796619,6026957820715626699,6029209603349442763,6029345942791286987,9304026919092908235,9304026921238294731,9304029118116163787,9304029120261550283,9337240983524634827,9338929816205029579,9338929816338985163,9338932015228285131,9338932015362240715,9339486186402509003,9339492766275891403,9339492766292406475,9339492766307348683,9339492783338057931,9339494965299146955,9339494965315662027,9339494965330604235,9445891424046575819,9445891426191962315,9448143223859998923,9448143226005385419,9448144306175242443,9448144308320628939,9481355072088862923,9481357271112118475,9483046103792513227,9483046103926468811,9483046120972120267,9483470515280834763,9483470517426221259,9483470532460441803,9483470534605828299,9483606854840119499,9483606854856634571,9483606871902286027,9483609053745934539,9483610153240785099,9483610153272242379,9627160192339964107,9627160192473919691,9627160192505376971,9699213388331380939,9699213388347896011,9699213388465336523,9913560998339702987,9949726134800511179,9985614194331119819,10456948423847604427,10456950622870859979,10461452023474974923,10461454222498230475,10490162488279331019,10494666087906701515,10634841519631397067,10635967419538239691,11609869928304505035,11609872127327760587,11627884326946894027,11627886525970149579,13912898204933058763,13915149987566874827,13915152186590130379,13920216537295515851,13920218736318771403,13924719930765504715,13924719999483932875,13924722129788760267,13924722198507188427,13935979135991312587,13935981335014568139,13951031467341541579,13951038047097483467,13951040246120739019,13987769432046596299,13987769432164036811,14057012293497286859,14057014492520542411,14059264076131102923,14059829242220277963,14059830324535521483,14076717534731858123,14076717534865813707,14076718617181057227,14095152135661711563,14095156550820720843,14489218219748126923,14561271415739543755,14996576848119623883,14996576848237064395,14996579047142879435,14996579047260319947,14999110122910019787,14999110123027460299,14999112321933275339,14999112322050715851,15001080447746994379,15001080447864434891,15001082646770249931,15001082646887690443,15070748822311563467,15070879662198780107,15070887358780174539,15072997304414007499,15072999503437263051,15073000604945379531,15073000622124986571,15073129245809340619,15073131444832596171,15073135842879107275,15073136942390735051,15073139141413990603,15106211368845734091,15106214667380617419,15106496125177458891,15138295120140726475,15138302816722120907,15138435649326313675,15138435649443754187,15140546902774542539,15140554599355936971,15140687431960129739,15140687432077570251,15140690747808837835,15140692946832093387,15140694029029896395,15140694029147336907,15140694235201958091,15174323708856922315,15174323708974362827,15174331405438316747,15174331405555757259,15175449608763764939,15175449608881205451,15175449608897720523,15175457305345159371,15175457305462599883,15175457305479114955,15176012558851141835,15176020255432536267,15575430137725087947,15575432336748343499]
open SFS
set_option maxHeartbeats 600000000 in
theorem f00_0 :
    (collect 16 ⟨29,18446620054636462080,536899787,5⟩
      (xS l6 29 r00.2)).all l00.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c00 :
    (collect 17 r00.1 r00.2).all l00.contains = true := by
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
def l01 : List Nat := [259710352815837387,260273302735704267,260273302769258699,260273303305081035,269280365120868555,272095252326928587,277724682605842635,2565975574494597323,4847752473735352523,4856196653749915851,4856196653783470283,4856724488618004683,4856759466297938123,4858448451482964171,4858448453563338955,5965769996247519435,5965771078579278027,9409890114698760395,9411016014605603019,9447044813738496203,9481947708703133899,9482510658690109643,9483073608609976523,10487526960753037515,10562811619304558795,10563937519211401419,11609766576207974603,11645232421159588043,13850441409406193867,13852693192040009931,13920216537563943115,13920218736587198667,13924719999752360139,13924722198775615691,13924746388031426763,13935979136259739851,13935981335282995403,13985547336107184331,13987799135920607435,14057604930111557835,14059293762825507019,14059293780005114059,14059856712745373899,14063797293735497931,14063797310915104971,14068300893360771275,14068300910540378315,14078434009704321227,14081811692244717771]
open SFS
set_option maxHeartbeats 600000000 in
theorem f01_0 :
    (collect 16 ⟨29,17293733734383878144,805327051,5⟩
      (xS l6 29 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_1 :
    (collect 16 ⟨24,17293733734383878144,285233355,5⟩
      (xS l6 24 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_2 :
    (collect 16 ⟨20,17293733734383878144,269504715,5⟩
      (xS l6 20 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f01_3 :
    (collect 16 ⟨60,17293733734383878144,1152921504875303115,6⟩
      (xS l6 60 r01.2)).all l01.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c01 :
    (collect 17 r01.1 r01.2).all l01.contains = true := by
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
def l02 : List Nat := [224803075107341515,224803075373679819,269293507721577675,856978261418468555,856978263565944011,5217168587312096459,9304026938419987659,9339492783338054859,9339492783489041611,9339492783755379915,9450128943856239819,9452380726490055883,9468143325185852619,9483606871902282955,9483624326649373899,9486157721948677323,10460889092549788875,10461452040923006155,10461452042501113035,10461468535325484235,10476651691245585611,10478903473879401675,10479466422252618955,10479466423830725835,10479482916655097035,10522548605123839179,10524518929960813771,10540562986453451979,10542533311290426571,10549288590472398027,10549288727909254347,10559984774912427211,10560266232709268683,10567021511891240139,10567021649328096459,10575747373608223947,10576028831405065419,10576451045984060619,10576589582335231179,10605003181114016971,10605020773031625931,10620765779809813707,10620783371727422667,10623017562443629771,10623035154361238731,10632042351871419595,10647804950567216331,11609869945486197963,13843672815442609355,13843672815560049867,13843672815826388171,13846206210708366539,13846206210741912779,13848176535545341131,13848176535578887371,13852679946361652427,13863939134241137867,13863939134274684107,13915598607638086859,13924719948213535947,13924746336492602571,13924761729655391435,13951064452707140811,13951064452973479115,14007482593083147467,14007490289664541899,14007764050879988939,14007771747461383371,14008052123327284427,14008053222805365963,14009734375716963531,14009742072298357963,14059843381303207115,14059843381569545419,14079537988097819851,14079546766877017291,14079546767010972875,14079546767411791051,14079546783922406603,14079547883818869963,14079688606124885195,14079827142476055755,14079995180890481867,14081789770731635915,14081798566556222667,14081799666452686027,14422526225523434699,14422526225556980939,14440259149056206027,14440259149089752267,14440531828073850059,14999110140475491531,15001080465312466123,15134234604358362315,15136204929195336907,15142661278552573131,15142678870352741579,15142678870470182091,15144631603389547723,15144649195189716171,15144649195307156683,15144913061186389195,15144930652986557643,15144930653103998155]
open SFS
set_option maxHeartbeats 600000000 in
theorem f02_0 :
    (collect 16 ⟨27,18158438057583321088,201344203,5⟩
      (xS l6 27 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_1 :
    (collect 16 ⟨24,18158438057583321088,83903691,5⟩
      (xS l6 24 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_2 :
    (collect 16 ⟨18,18158438057583321088,67388619,5⟩
      (xS l6 18 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f02_3 :
    (collect 16 ⟨58,18158438057583321088,288230376218838219,6⟩
      (xS l6 58 r02.2)).all l02.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c02 :
    (collect 17 r02.1 r02.2).all l02.contains = true := by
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
def l03 : List Nat := [80692268418482379,116158115484025035,260273303543103691]
open SFS
set_option maxHeartbeats 600000000 in
theorem f03_0 :
    (collect 16 ⟨29,4611614773563629568,3758112971,5⟩
      (xS l6 29 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f03_1 :
    (collect 16 ⟨27,4611614773563629568,3355459787,5⟩
      (xS l6 27 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f03_2 :
    (collect 16 ⟨63,4611614773563629568,9223372040076017867,6⟩
      (xS l6 63 r03.2)).all l03.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c03 :
    (collect 17 r03.1 r03.2).all l03.contains = true := by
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
    (collect 16 ⟨29,12682065305927950336,1879064779,5⟩
      (xS l6 29 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_1 :
    (collect 16 ⟨24,12682065305927950336,1358971083,5⟩
      (xS l6 24 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_2 :
    (collect 16 ⟨20,12682065305927950336,1343242443,5⟩
      (xS l6 20 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f04_3 :
    (collect 16 ⟨60,12682065305927950336,1152921505949040843,6⟩
      (xS l6 60 r04.2)).all l04.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c04 :
    (collect 17 r04.1 r04.2).all l04.contains = true := by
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
def l05 : List Nat := [9304055524799561931,9338958421911683275,9339492784411795659,9339492784562782411,9405659177985261771,9423392101518033099,9423673575974387915,9423673576091828427,9448143224933736651,9448144307248980171,9448160679680827595,9481947572474241227,9481947709913186507,9483046122045857995,9483063576792948939,9483470533534179531,9483487988281270475,9483495821915742411,9483606872976023755,9483610154314522827,9483610154345980107,9483624327723114699,9483636421965144267,10456976960686932171,10491879857799053515,10492311965868769483,10605022971014693067,10620785569710489803,10629792769368146123,10632042352945160395,10632044552001962187,10647804951640957131,10647807150697758923,11080021890321899723,11080030669101097163,11609869946559938763]
open SFS
set_option maxHeartbeats 600000000 in
theorem f05_0 :
    (collect 16 ⟨27,13546756434786525184,1275085003,5⟩
      (xS l6 27 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_1 :
    (collect 16 ⟨24,13546756434786525184,1157644491,5⟩
      (xS l6 24 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_2 :
    (collect 16 ⟨18,13546756434786525184,1141129419,5⟩
      (xS l6 18 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f05_3 :
    (collect 16 ⟨58,13546756434786525184,288230377292579019,6⟩
      (xS l6 58 r05.2)).all l05.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c05 :
    (collect 17 r05.1 r05.2).all l05.contains = true := by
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
def l06 : List Nat := [4740933835274862795,4740951290021953739,4741072373739962571,4741073456189161675,4741089828487053515,13915712938560471243,13915712955740078283,13915715137583726795,13915741525862793419,13915741542639747275,13915741543159840971,13946291473620156619,13946308928367247563,13951066652216942795,13951076547821584587,13951094002568675531,14059829243294015691,14059830325609259211,14059846698041106635,14095156551894458571,14095174006641549515,14095181840276021451,14489246807687979211,14498842108624134347,16221443814365085899]
open SFS
set_option maxHeartbeats 600000000 in
theorem f06_0 :
    (collect 16 ⟨63,3152448494966677504,13835058056355922123,6⟩
      (xS l6 63 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_1 :
    (collect 16 ⟨60,3152448494966677504,5764607524107993291,6⟩
      (xS l6 60 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_2 :
    (collect 16 ⟨58,3152448494966677504,4899916395652858059,6⟩
      (xS l6 58 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f06_3 :
    (collect 16 ⟨54,3152448494966677504,4629700418010628299,6⟩
      (xS l6 54 r06.2)).all l06.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c06 :
    (collect 17 r06.1 r06.2).all l06.contains = true := by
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
def l07 : List Nat := [43671726726631563,43671864165585035,43679423308025995,43679560746979467,57182525608743051,57190222190137483,93218177395511435,93219225367531659,93219276907139211,111221597432762507,111221597968584843,111223796456018059,111223796991840395,129237920623415435,129246699536568459,129247747508588683,129247799048196235,263755746042499211,678112132312912011,1252895991441707147,1282169251578564747,1282169303118172299,1282169320264487051,1282169526452277387,1282169577991884939,2349514873345724555,2349522569927118987,2381038008650748043,2387803166257500299,2399061186575650955,2417066806171979915,2435089983590420619,2889946828076535947,2925412675695726731,2979735009738674315,2992964607986159755,2992964608521982091,2997465871687143563,2997467933271445643,3001969470778691723,3001971669801947275,3009298936080158859,3198443385371545739,4711660368358068363,6362222003357012107,7584956157488582795,7587199161209245835,9267008716648272011,9267016413229666443,9267043746401538187,9267051442982932619,9334560648938705035,9334560649474527371,9334593617107669131,9334593617643491467,9406371952372011147,9406379648953405579,9477866596456517771,9484875983083589771,9622831706852872331,9622831707552010379,9845756452568092811,9899232369354002571,9899795181868470411,9899795233408077963,9908802586743722123,9908804785766977675,9917809648559509643,9922594723665858699,11052720121910186123,11568099773509849227,11568101835094151307,11568107470091243659,11568109531675545739,11568380148974932107,11568383241351385227,11568390937932779659,11572605434717327499,11572613131298721931,11572851725828411531,11572859422409805963,11572886840974561419,11572894537555955851,11602158245691838603,11637624092757381259,11639594417594355851,11640403520713445515,11640403658654666891,11640433344966348939,11640434427298107531,11640438498927104139,11640438550466711691,11640438636366057611,11640447277840257163,11640448257092800651,11645232421159620747,11928674578627612811,12111067065117626507,13862967114593521803,13862974811174916235,13864937439430496395,13864945136011890827,13878692536052404363,13878700232633798795,13878725366782414987,13878733063363809419,13884640893958672523,13884648590540066955,13928264962683490443,13934987393955582091,13934993973845479563,13934996172868735115,13935022509608194187,13935031288521347211,13935032388032974987,13946246529927139467,13946246530462961803,13946279360657150091,13946279361192972427,13952439116853727371,13952439117389549707,13953001929368195211,13953001929904017547,13953290139385254027,13953571597182095499,13953573796205351051,13957793601573671051,13957819989852737675,14017462035497144459,14017469732078538891,14017496120357605515,14018022786427310219,14018030483008704651,14018056871287771275,14078267210354446475,14087300815070220427,14089517430511816843,14096280526534267019,14096281608866025611,14096307945605484683,14096553205417955467,14162452434660937867,14162452435360075915,14162460131242332299,14162460131941470347,14166929509269426315,14166955897548492939,14166963594129887371,14421378627043381387,14421413742695993483,14425072849211674763,14432672535487500427,14439427866309742731,14439427866829836427,14484459808152146059,14484462007175401611,14492871072642551947,14493431823034798219,14493433885157019787,14493469137710665867,14498251945105739915,14510918387241373835,14510918387777196171,14511448146191896715,14511481199755841675,14511481200291664011,14511481251295449227,14511481251831271563,14511483261844508811,15170944291033108619,15170946490022809739,15170951987614503051,15170954186604204171,15170978375893569675,15170979475401003147,15170980574883270795,15170987171982397579,15177138802107142283,15177146498688536715,15178546297243488395,15178553993824882827,15574300131649179787,15574335247301791883,16213281314165805195,16222253329048457355,16222816141562925195]
open SFS
set_option maxHeartbeats 600000000 in
theorem f07_0 :
    (collect 16 ⟨29,17293593269630140416,805359755,5⟩
      (xS l6 29 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_1 :
    (collect 16 ⟨24,17293593269630140416,285266059,5⟩
      (xS l6 24 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_2 :
    (collect 16 ⟨20,17293593269630140416,269537419,5⟩
      (xS l6 20 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f07_3 :
    (collect 16 ⟨60,17293593269630140416,1152921504875335819,6⟩
      (xS l6 60 r07.2)).all l07.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c07 :
    (collect 17 r07.1 r07.2).all l07.contains = true := by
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
def l08 : List Nat := [47036369747362955,47070454607824011,111221597569074315,111221597703029899,111221597835412619,111221597969368203,118513559084778635,120765341718594699,623497122017232011,623531206877693067,651653552853533835,651653553119872139,651661249434928267,651661249701266571,651678704182019211,651678704448357515,658382564281861259,660352889118835851,694974311354647691,695818736184378507,696100193981219979,1228958730221044875,1246136383201920139,1246153786409403531,1264424577286587531,1282147313156932747,1282164905342977163,1750522859696997515,1750556944557458571,1804565024416777355,1804582736861906059,1822597135370339467,2893311333859640459,2928777181277504651,2957503159103440011,2957503159369778315,2965914423322264715,3000817183129388171,3001943082902275211,3001958476065064075,4056365868908594315,4110110203384743051,4110390578849825931,4145576050450285707,5209287287618192523,5838119170439431307,5840081798695011467,5857822126751401099,6362207692713411723,6362225284899456139,6414579922709300363,6416268480411387019,6416542550964880523,6434282878919820427,9270399610509116555,9270433695369577611,9334593617243980939,9334593617377936523,9334593617510319243,9334593617644274827,9334875109534516363,9334875109800854667,9335156567331357835,9335156567597696139,9341876799846532235,9341911915499144331,9341927308661933195,9801833162248078475,9801849792361448587,9801867247108539531,9819847406138737803,9820982377016509579,9837299009313621131,9837315639426991243,9837333094174082187,9845461783888053387,9845495868748514443,9845743241684894859,9845777326545355915,9846587683790701707,9846621768651162763,9846860362778985611,9846869141587543179,9846894447639446667,9846903226448004235,9854750303250859147,9875025572528440459,9875025572794778763,9881754583956767883,9893039971036873867,9893039971271754891,9893039971303212171,9899768982465201291,9899820521806414987,9899820522041296011,9909373233431364747,9909390688178455691,9916938973225469067,9917220431022310539,9917789857786414219,9917798636699567243,9917834645705376907,9918064873128117387,9918337552116401291,9918346330924958859,9918372667769013387,9918388060931802251,10487522835308004491,10487522836007142539,10492300145045062795,11035520530668373131,11043717372646311051,11043717372677768331,11045680000901891211,11045680000933348491,11045960376366974091,11045960376398431371,11052409012095337611,11052689387560420491,11052706842041173131,11053534911997985931,11054652015816000651,11061731787797742731,11070738849613530251,11079745894787368075,11079745894818825355,11568370116034086027,11568370116300424331,11640401459231900811,11640401459498239115,11640410117885969547,11640410118152307851,11640410238145053835,11640410238411392139,11645195192655463563,12107676171459675275,12125690415350334603,12178590410795697291,12178590411062035595,12180833414516360331,12180833414782698635,13862953971994379403,13864924296831353995,13874494600274560139,13874494600392000651,13874494600658338955,13874503533806535819,13874503533923976331,13874503534190314635,13874511230387930251,13874511230505370763,13874511230771709067,13874528685135021195,13874528685252461707,13874528685518800011,13882083429913248907,13882117514773709963,13928264962417935499,13928264962684273803,13934993973846262923,13946259724202984587,13946259724336940171,13946259724469322891,13946259724603278475,13946279360793461899,13946279360927417483,13946279361059800203,13946279361193755787,13946561127810909323,13946842310880838795,13946842311147177099,13951038201867060363,13951038202133398667,13951064452707173515,13951064452973511819,13951064590146126987,13951064590412465291,13953015123910378635,13953015124044334219,13953560619250664587,13953577936558802059,13953597659048625291,13953613052211414155,13953623153020290187,13953623153702913163,14025637866138289291,14025637866255729803,14025637866519970955,14025671950998750347,14025671951116190859,14025671951380432011,14090675216375137419,14090692671122228363,14096321140147668107,14097727346130863243,14097727346395104395,14412956230722045067,14412972860835415179,14412990315582506123,14414935489090995339,14421400325654365323,14422526225557013643,14430407524659283083,14432650528379946123,14432668120565990539,14439414724162798731,14440259149089784971,14485030454839788683,14485047909586879627,14486691679487444107,14486691679753782411,14486711316077921419,14486711316344259723,14486993083095368843,14493440327506248843,14493492158334813323,14493492158351328395,14494055108304749707,14504725714586354827,14504725714821235851,14504725714852693131,14511454726014682251,14511506265355895947,14511506265590776971,15026017663908365451,15026025360489759883,15027143563116070027,15027143563815208075,15027151259697464459,15027151260396602507,15027416036161930379,15027416036279370891,15027423938901755019,15027423939019195531,15027450121022391435,15027450121139831947,15031928569317082251,15031928569434522763,15031936265898476683,15031936266015917195,15034435524930618507,15034998337445086347,15035024725724152971,15035032422305547403,15061202035736102027,15061482411201184907,15072434646520218763,15072997459034686603,15073023847313753227,15096104932714267787,15096104932848223371,15097230832616916107,15097509009196893323,15098356715348083851,15098356715482039435,15098919390423598219,15098919390557553803,15099445249173406859,15099447310757708939,15099456038131254411,15099479334033867915,15099481532906128523,15099482288971367563,15099482340510975115,15099482426410321035,15099482615250732171,15099490328462279819,15099490328994956427,15106527066123715723,15169568801985447051,15169568801987544203,15170129552915612811,15170129552917709963,15170404293522277515,15170413227054253195,15170973977984418955,15170991501450986635,15171539126440739979,15171539126558180491,15171820584619263115,15171820584621360267,15178559302025659531,15178559302143100043,15178575932522808459,15178593386886120587,15178593387003561099,15242468622068925579,15243594521572852875,15565612890465551499,15565876635817264267,15566437386747430027,15566449618625545355,15566449618627642507,15566449619161367691,15567575518400529547,15567855894186214539,15572360524601541771,15574304529562518667,15574867479831299211,15575148955057833099,15575430292345767051,15575430412854674571,15575456680441332875,15575456680977155211,15575456749162906763,15575464377206228107,15636536887998727307,15636544584580121739,15636826042376963211,15637388717452477579,15637662787901375627,15637662788005971083,15637670484469925003,15637670484482770059,15637943163471053963,15637951942279611531,15638788670632543371,15639351345708057739,15639913488190588043,15639914570535191691,15646396070755615883,15648358699011196043,15719023280586278027]
open SFS
set_option maxHeartbeats 600000000 in
theorem f08_0 :
    (collect 16 ⟨27,18158297592829575168,201376907,5⟩
      (xS l6 27 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_1 :
    (collect 16 ⟨24,18158297592829575168,83936395,5⟩
      (xS l6 24 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_2 :
    (collect 16 ⟨18,18158297592829575168,67421323,5⟩
      (xS l6 18 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f08_3 :
    (collect 16 ⟨58,18158297592829575168,288230376218870923,6⟩
      (xS l6 58 r08.2)).all l08.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c08 :
    (collect 17 r08.1 r08.2).all l08.contains = true := by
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
    (collect 16 ⟨29,12681924843317493760,1879097483,5⟩
      (xS l6 29 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_1 :
    (collect 16 ⟨24,12681924843317493760,1359003787,5⟩
      (xS l6 24 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_2 :
    (collect 16 ⟨20,12681924843317493760,1343275147,5⟩
      (xS l6 20 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f09_3 :
    (collect 16 ⟨60,12681924843317493760,1152921505949073547,6⟩
      (xS l6 60 r09.2)).all l09.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c09 :
    (collect 17 r09.1 r09.2).all l09.contains = true := by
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
def l10 : List Nat := [3009298936888344715,9267043970426388619,9267043970543829131,9267051667007783051,9267051667125223563,9267059363589177483,9267059363706617995,9267069121754873995,9267069121872314507,9807475925710848139,9807491318873637003,9825208849243619467,9825224242406408331,10419709151385010315,10419709151502450827,10492300146118803595,10492311965868802187,11640413554945867915,11640431009692958859]
open SFS
set_option maxHeartbeats 600000000 in
theorem f10_0 :
    (collect 16 ⟨27,13546615972176068608,1275117707,5⟩
      (xS l6 27 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_1 :
    (collect 16 ⟨24,13546615972176068608,1157677195,5⟩
      (xS l6 24 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_2 :
    (collect 16 ⟨18,13546615972176068608,1141162123,5⟩
      (xS l6 18 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f10_3 :
    (collect 16 ⟨58,13546615972176068608,288230377292611723,6⟩
      (xS l6 58 r10.2)).all l10.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c10 :
    (collect 17 r10.1 r10.2).all l10.contains = true := by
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
def l11 : List Nat := [120821279592857739,696147353076285579,1804578357135851659,9334570545702813835,9334588000449904779,9334596933981880459,9334601332028391563,9334603531051647115,9334605455196995723,9334605592635949195,9334605661355425931,9334605712895033483,9334614388728971403,9334618786775482507,9334620985798738059,9334622909944086667,9334623116102516875,9334623167642124427,9335168662848454795,9335186117595545739,9341941517035815051,9622545835156881547,9622554614070034571,9622563289903972491,9622572068817125515,9837870893923090571,9837875017091694731,9875028889266339979,9875046344013430923,9881801743051833483,9882650566430343307,9908802588054175883,9908804787077431435,9908810284518129803,9908812483541385355,9908827739265220747,9908829938288476299,9917267590117376139,9918393215146311819,9918400070315982987,9918679363447210123,10487228030080041099,10487263145732653195,10487790842594508939,10487804311611949195,10487808434780553355,10490060234593452171,10994455696394993803,11035536886665101451,11062005567636947083,11062005567637733515,11062013264100901003,11062013264101687435,11062285943102816395,11066509029825364107,11066511091409666187,11066516726289318027,11066518787873620107,11071565683681968267,11640413554882953355,11640431009630044299,11644670726095552651,11932892306154242187]
open SFS
set_option maxHeartbeats 600000000 in
theorem f11_0 :
    (collect 16 ⟨20,13816831949968244736,1079033995,5⟩
      (xS l6 20 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f11_1 :
    (collect 16 ⟨18,13816831949968244736,1078247563,5⟩
      (xS l6 18 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f11_2 :
    (collect 16 ⟨54,13816831949968244736,18014399587467403,6⟩
      (xS l6 54 r11.2)).all l11.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c11 :
    (collect 17 r11.1 r11.2).all l11.contains = true := by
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
def l12 : List Nat := [4740933835274895499,4740951290021986443,5281381389880574091,6416264375559045259,13878729988786667659,13878729988904108171,13878737685368062091,13878737685485502603,13878745381949456523,13878745382066897035,13878755140115153035,13878755140232593547,13946256564126007435,13946274018873098379,13946279653987631243,13946281853010886795,13946282952405074059,13946287350451585163,13946289549474840715,13946291473620189323,13946291611059142795,13946291679778619531,13946291731318227083,13946300407152165003,13946304805198676107,13946307004221931659,13946308928367280267,13946309134525710475,13946309186065318027,13946854681271648395,13946872136018739339,13951076547821617291,13951094002568708235,13953627535459008651,14419161944071127179,14419177337233916043,14486714907689533579,14486732362436624523,14493487761475027083,14494336584853536907,16221441752780816523,16221443814365118603]
open SFS
set_option maxHeartbeats 600000000 in
theorem f12_0 :
    (collect 16 ⟨63,3152308032356220928,13835058056355954827,6⟩
      (xS l6 63 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_1 :
    (collect 16 ⟨60,3152308032356220928,5764607524108025995,6⟩
      (xS l6 60 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_2 :
    (collect 16 ⟨58,3152308032356220928,4899916395652890763,6⟩
      (xS l6 58 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f12_3 :
    (collect 16 ⟨54,3152308032356220928,4629700418010661003,6⟩
      (xS l6 54 r12.2)).all l12.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c12 :
    (collect 17 r12.1 r12.2).all l12.contains = true := by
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
def l13 : List Nat := [263755746042491019,263826097606799499,659015866404614283,695044662348787851,695044663421481099,2964858874543517835,2964858875616211083,4693678181567475851,4694241131518800011,5199207239672705163,5199207239688433803,5270138882297737355,5270701883654452363,5270701883755114635,5270701883757211787,5270701883788407947,5270701884827807883,5272672208491426955,5272944887509070987,5305604780902887563,5306167541877747851,5306167593417355403,5306730680742621323,5306730681844674699,5307847784623550603,5957492030899795083,5957499727481189515,6352128744278503563,7575418993097617547,7575981754072477835,7575981805612085387,7576544892937351307,7576544894039404683,9334560648938696843,9334631000503005323,9484875983083581579,9484946334647890059,9486063438394602635,9486063439467295883,9486072234487623819,9486072235560317067,9810888860053581963,9810888861126275211,9846354707134853259,9846917519633592459,9846917519649321099,9846917520706285707,9882381306189623435,9882387902081840267,9918339733389620363,9918339734462313611,9918407903110541451,9918407904183234699,9918409002622170251,9918409003694863499,9918409965769633931,9918416561661850763,10494880750103736459,11071330507227968651,11640403520713437323,11640473872277745803,12116168919329583243,12116731731828322443,12116731731844051083,12116731732901015691,12188153945584350347,12188153946657043595,12188222115305271435,12188222116377964683,12188223214816900235,12188223215889593483,12188224177964363915,12188230773856580747,13279716104189817995,13917041422329229451,13917604372280553611,13917613168205804683,13917613168340021387,13946246529927131275,13946312620883882123,13946314630928576651,13946314682468184203,13946323409841729675,13951108553161093259,13952439116853719179,13953001929368187019,13953070030369632395,13953070081909239947,13953078809282785419,13953360301437268107,13953632980320695435,13953633031860564107,13953641759234109579,13953641776380163211,13953641776413716619,13953641827785815179,13953641827920031883,13957863901062541451,13989661966318481547,13989669662899875979,13991632291155456139,13991639987736850571,14017462035497136267,14017469732078530699,14018022786427302027,14018030483008696459,14025690574358623371,14025690625898492043,14025698270940017803,14025698322479886475,14061727256770032779,14061727256904249483,14063687686170128523,14063968061634950283,14078267210354438283,14078547585819260043,14078549784675005579,14078549784808961163,14089517430511808651,14096280526534258827,14096281608866017419,14096553205283730571,14096553205417947275,14096555404273431691,14096564183186584715,14096623299284217995,14096632078197371019,14097690083026318475,14097749181944083595,14097755864944391307,14097755916350043275,14097755916484259979,14097757978037104779,14421378627043373195,14422016326471300235,14422570480434458763,14422570480450187403,14422574603603062923,14422574603618791563,14422579138985768075,14492948020602385547,14493431823034790027,14493502123059490955,14493510781577245835,14493510833116853387,14493722093968209035,14493792445532517515,14493994772985853067,14494003551765050507,14494003568944657547,14494065124416205963,14494065124516868235,14494065124518965387,14494065124550161547,14494071721485972619,14494072820997600395,14494073920508966027,14496035449253180555,14496316924229629067,14510892050367689867,14511454811342550155,14511454862882157707,14513137253111608459,14566056747756467339,14566122718454133899,15170944291033100427,15170946490022801547,15170951987614494859,15170954186604195979,15177138802107134091,15177146498688528523,15178541916376577163,15178546297109263499,15178546297243480203,15178549612957971595,15178553993690657931,15178553993824874635,15574300131649171595,15718978252362265739,16222253329048449163,16222816141562917003,16222884242564362379,16222884294103969931,16222893021477515403,16223174513631998091,16223447192515425419,16223447244055294091,16223455971428839563,16223455988574893195,16223455988608446603,16223456039980545163,16223456040114761867,16227678113257271435]
open SFS
set_option maxHeartbeats 600000000 in
theorem f13_0 :
    (collect 16 ⟨30,17293628454002230272,1342222475,5⟩
      (xS l6 30 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_1 :
    (collect 16 ⟨24,17293628454002230272,285257867,5⟩
      (xS l6 24 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_2 :
    (collect 16 ⟨20,17293628454002230272,269529227,5⟩
      (xS l6 20 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f13_3 :
    (collect 16 ⟨60,17293628454002230272,1152921504875327627,6⟩
      (xS l6 60 r13.2)).all l13.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c13 :
    (collect 17 r13.1 r13.2).all l13.contains = true := by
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
def l14 : List Nat := [5270138882834604171,5288169550679942283,5305604781439754379,5306167542414614667,5306167593954222219,5306730681279488139,5307847785160417419,14096555404810298507,14096564183723451531,14096581501031589003,14097690083563185291,14097707400871322763,14162443501665820811,14169198901106876555,14421378627580240011,14493431823571656843,14493502123596357771,14511464638900642955,15170946490559668363,15170954187141062795,15574300132186038411]
open SFS
set_option maxHeartbeats 600000000 in
theorem f14_0 :
    (collect 16 ⟨30,14987803036938929152,1879089291,5⟩
      (xS l6 30 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_1 :
    (collect 16 ⟨24,14987803036938929152,822124683,5⟩
      (xS l6 24 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_2 :
    (collect 16 ⟨20,14987803036938929152,806396043,5⟩
      (xS l6 20 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f14_3 :
    (collect 16 ⟨60,14987803036938929152,1152921505412194443,6⟩
      (xS l6 60 r14.2)).all l14.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c14 :
    (collect 17 r14.1 r14.2).all l14.contains = true := by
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
def l15 : List Nat := [1255974538367247499,1282151711201338507,1282151728380420235,1282151729453899915,1345765056877470859,5235183141216362635,5306660330553778315,5306730630578479243,5306730681044607115,5306730682118086795,5849628841865421963,5885094688930964619,6352075917523722379,6388104577103732875,6423834512044892299,6423834513118371979,6423904812069593227,6423904863609200779,6459300359110434955,6459300360183914635,6459370659135135883,6459370710674743435,6459863172697596043,6459933471649603723,6460700038485288075,6460700038486074507,9267101006520688779,9267101006638129291,9267101007594168459,9267101007711608971,9814569974735347851,9815132787249815691,9816812978456010891,9841309959010427019,9841309960083906699,10492343989147050123,10981777209509848203,11070714660726809739,11070714661799502987,11070714661800289419,11071073170119499915,11071073171192193163,11071277474314757259,11071330507497448587,11071330508570141835,11071565682609266827,11071565683681960075,11071635982633967755,11071635983706661003,11143335068285576331,13878769432762032267,13878769432879472779,13946256564127309963,13946256564128096395,13946274018874400907,13946274018875187339,13950264076963979403,13950545603480297611,13953029418315456651,13953029418316243083,13953574896341918859,13953592213650056331,13953592230830710923,14422504511077917835,14494285044175380619,14494285045248860299,14494355344200081547,14494355395739689099,15575440050514601099,15575448829427754123,15646354427388142731,15647197752806645899,15647205449270599819,15648324752107676811]
open SFS
set_option maxHeartbeats 600000000 in
theorem f15_0 :
    (collect 16 ⟨24,15996609354410492928,587243659,5⟩
      (xS l6 24 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f15_1 :
    (collect 16 ⟨27,15996609354410492928,704684171,5⟩
      (xS l6 27 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f15_2 :
    (collect 16 ⟨57,15996609354410492928,144115188646322315,6⟩
      (xS l6 57 r15.2)).all l15.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c15 :
    (collect 17 r15.1 r15.2).all l15.contains = true := by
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
def l16 : List Nat := [129300575323988107,1282151711169881227,5281414150855107723,9334570544662880395,9334570545736360075,9334587999409971339,9334588000483451019,9334640896227188875,9334640897300668555,9334658213535326347,9334658214608806027,9335203847254089867,9335221164562227339,9478984526097064075,9479037560353235083,9479046098748219531,9479054877661372555,9479248666568991883,9479265983877129355,9479266121316082827,9479310239220147339,9479327556528284811,9926870586732093579,10487228029040107659,10487228030113587339,10487509349381219467,10487509350454699147,10487509486820172939,10487509487893652619,10487790842628055179,10488072300408120459,10488072437847073931,10631897234594112651,10631906013507265675,10631906150946219147,11079721722577986699,11134890818952799371,13946042141142982795,13946254364067012747,13946256425651314827,13946256564096639115,13946271818814103691,13946274018843730059,13946322516608065675,13946326639776669835,13946339833916203147,14089527326235992203,14089544780983083147,14090088077166157963,14090105531913248907,14090670544457343115,14090934684929270923,14090952002237408395,14090952139676361867,14095239976332600459,14095239976466817163,14097707539116631179,14162443501399482507,14504709239075808395,15027137773770679435,15027137911209632907,15098333642766983307,15098894393697149067,15098896455281451147,15168992520558650507,15169001162032850059,15169001299471803531,15170127061872583819,15170127199311537291,15170945390648534155,15170946472980292747,15170954169561687179,15170962707956671627,15242440034733040779,15242448813646193803,15243574713485927563]
open SFS
set_option maxHeartbeats 600000000 in
theorem f16_0 :
    (collect 16 ⟨20,16131717343381554176,540057739,5⟩
      (xS l6 20 r16.2)).all l16.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f16_1 :
    (collect 16 ⟨53,16131717343381554176,9007199793750155,6⟩
      (xS l6 53 r16.2)).all l16.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c16 :
    (collect 17 r16.1 r16.2).all l16.contains = true := by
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
def l17 : List Nat := [11572944015684052107,11572944015700828299,11572944015818268811,11572944016757531787,11572944016774307979,11572944016891748491,11640413553874477195,11640413554947956875,11640431008621568139,11640431009695047819,11640483905438785675,11640483906512265355,11640501222746923147,11640501223820402827,11641046856465686667,11641064173773824139,11861174391835762827,11861174392909242507]
open SFS
set_option maxHeartbeats 600000000 in
theorem f17_0 :
    (collect 16 ⟨60,5611308613845124096,3458764514357452939,6⟩
      (xS l6 60 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_1 :
    (collect 16 ⟨63,5611308613845124096,11529215046605381771,6⟩
      (xS l6 63 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_2 :
    (collect 16 ⟨57,5611308613845124096,2449958197826461835,6⟩
      (xS l6 57 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f17_3 :
    (collect 16 ⟨53,5611308613845124096,2314850209005346955,6⟩
      (xS l6 53 r17.2)).all l17.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c17 :
    (collect 17 r17.1 r17.2).all l17.contains = true := by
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
    (collect 16 ⟨24,3458623175072678912,3506471051,5⟩
      (xS l6 24 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_1 :
    (collect 16 ⟨20,3458623175072678912,3490742411,5⟩
      (xS l6 20 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_2 :
    (collect 16 ⟨12,3458623175072678912,3489697931,5⟩
      (xS l6 12 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f18_3 :
    (collect 16 ⟨60,3458623175072678912,1152921508096540811,6⟩
      (xS l6 60 r18.2)).all l18.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c18 :
    (collect 17 r18.1 r18.2).all l18.contains = true := by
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
    (collect 16 ⟨24,4323314303528603648,3305144459,5⟩
      (xS l6 24 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_1 :
    (collect 16 ⟨18,4323314303528603648,3288629387,5⟩
      (xS l6 18 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_2 :
    (collect 16 ⟨10,4323314303528603648,3288368267,5⟩
      (xS l6 10 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f19_3 :
    (collect 16 ⟨58,4323314303528603648,288230379440078987,6⟩
      (xS l6 58 r19.2)).all l19.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c19 :
    (collect 17 r19.1 r19.2).all l19.contains = true := by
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
def l20 : List Nat := [120821281606108299,2967094047081006219]
open SFS
set_option maxHeartbeats 600000000 in
theorem f20_0 :
    (collect 16 ⟨20,4593530281186563072,3226501259,5⟩
      (xS l6 20 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f20_1 :
    (collect 16 ⟨18,4593530281186563072,3225714827,5⟩
      (xS l6 18 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f20_2 :
    (collect 16 ⟨54,4593530281186563072,18014401734934667,6⟩
      (xS l6 54 r20.2)).all l20.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c20 :
    (collect 17 r20.1 r20.2).all l20.contains = true := by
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
    (collect 16 ⟨60,3152308031685137408,5764607526255493259,6⟩
      (xS l6 60 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_1 :
    (collect 16 ⟨58,3152308031685137408,4899916397800358027,6⟩
      (xS l6 58 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_2 :
    (collect 16 ⟨54,3152308031685137408,4629700420158128267,6⟩
      (xS l6 54 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f21_3 :
    (collect 16 ⟨46,3152308031685137408,4611756390392823947,6⟩
      (xS l6 46 r21.2)).all l21.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c21 :
    (collect 17 r21.1 r21.2).all l21.contains = true := by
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
def l22 : List Nat := [263801790608475275,268305321515324555,772708479780820107,808735215215481995,840260343888643211,840260412607075467,840260412608119947]
open SFS
set_option maxHeartbeats 600000000 in
theorem f22_0 :
    (collect 16 ⟨24,5764466184322024448,2969600139,5⟩
      (xS l6 24 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_1 :
    (collect 16 ⟨20,5764466184322024448,2953871499,5⟩
      (xS l6 20 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_2 :
    (collect 16 ⟨12,5764466184322024448,2952827019,5⟩
      (xS l6 12 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f22_3 :
    (collect 16 ⟨60,5764466184322024448,1152921507559669899,6⟩
      (xS l6 60 r22.2)).all l22.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c22 :
    (collect 17 r22.1 r22.2).all l22.contains = true := by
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
def l23 : List Nat := [43697085976187019,584126979676344459,5195863575638605963,6348503605268742283,6383969452334284939,6423938898960089227,6459404746025631883,6532528866392835211]
open SFS
set_option maxHeartbeats 600000000 in
theorem f23_0 :
    (collect 16 ⟨24,6773272500854068224,2734719115,5⟩
      (xS l6 24 r23.2)).all l23.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f23_1 :
    (collect 16 ⟨57,6773272500854068224,144115190793797771,6⟩
      (xS l6 57 r23.2)).all l23.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c23 :
    (collect 17 r23.1 r23.2).all l23.contains = true := by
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
def l24 : List Nat := [111215964702675083,111251080355287179,129230208593073291,651680974055444619,669686576471643275,669688638055945355,669695372564664459,1264146402824717451,1264155181737870475,1264216754389025931,1804578358109176971,1804648709673485451,4722985666272854155,4722989789441458315,5263417570017706123,5281414153002583179,5281427347142116491,5298883468622856331,5839803624233141387,5839812403146294411,5875625695902990475,5875629819071594635,5875830222228849803,5875840925287351435,5875902497938506891,5947608540313322635,6019103184397829259,6019663935327995019,6415987299623141515,6415989498646397067,6416057599647842443,6416262177513309323,6416270956426462347,6416334453222966411,6451453146688684171,6451455345711939723,6451523446713385099,6523506342663324811,6595561737677997195]
open SFS
set_option maxHeartbeats 600000000 in
theorem f24_0 :
    (collect 16 ⟨20,6908380489690911744,2687533195,5⟩
      (xS l6 20 r24.2)).all l24.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f24_1 :
    (collect 16 ⟨53,6908380489690911744,9007201941225611,6⟩
      (xS l6 53 r24.2)).all l24.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c24 :
    (collect 17 r24.1 r24.2).all l24.contains = true := by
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
def l25 : List Nat := [3001961776495759499]
open SFS
set_option maxHeartbeats 600000000 in
theorem f25_0 :
    (collect 16 ⟨60,5611308612637168640,3458764516504928395,6⟩
      (xS l6 60 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_1 :
    (collect 16 ⟨57,5611308612637168640,2449958199973937291,6⟩
      (xS l6 57 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_2 :
    (collect 16 ⟨53,5611308612637168640,2314850211152822411,6⟩
      (xS l6 53 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f25_3 :
    (collect 16 ⟨45,5611308612637168640,2305878196270170251,6⟩
      (xS l6 45 r25.2)).all l25.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c25 :
    (collect 17 r25.1 r25.2).all l25.contains = true := by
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
def l26 : List Nat := [129248075501835403,255973387672786059,255973387674883211,263775264487805067,263775401660420235,263775401926758539,264883829906379915,264901284387132555,264901284653470859,264945402557535371,1282169322411954315,1282239673976262795,2435081189110879371,2498686699829236875,2561814197863224459,2561814197865321611,2569616212117196939]
open SFS
set_option maxHeartbeats 600000000 in
theorem f26_0 :
    (collect 16 ⟨24,8358539569891643392,2365620363,5⟩
      (xS l6 24 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_1 :
    (collect 16 ⟨18,8358539569891643392,2349105291,5⟩
      (xS l6 18 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_2 :
    (collect 16 ⟨10,8358539569891643392,2348844171,5⟩
      (xS l6 10 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f26_3 :
    (collect 16 ⟨58,8358539569891643392,288230378500554891,6⟩
      (xS l6 58 r26.2)).all l26.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c26 :
    (collect 17 r26.1 r26.2).all l26.contains = true := by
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
def l27 : List Nat := [47074837034992779,118569480853161099,120821280666584203,3534873192071201931,3534881988164223115,3534884049748525195,3570339039136744587,3570347835229765771,3570349896814067851,5840722798354661515,5840726921523265675,5876188645420204171,5876192768588808331]
open SFS
set_option maxHeartbeats 600000000 in
theorem f27_0 :
    (collect 16 ⟨24,8502654757967762432,2332065931,5⟩
      (xS l6 24 r27.2)).all l27.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f27_1 :
    (collect 16 ⟨57,8502654757967762432,144115190391144587,6⟩
      (xS l6 57 r27.2)).all l27.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c27 :
    (collect 17 r27.1 r27.2).all l27.contains = true := by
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
def l28 : List Nat := [3001988164573496459,5306730682890096779,7576544895084826763]
open SFS
set_option maxHeartbeats 600000000 in
theorem f28_0 :
    (collect 16 ⟨58,8212163785926120448,864691130736869515,6⟩
      (xS l6 58 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_1 :
    (collect 16 ⟨57,8212163785926120448,720575942661013643,6⟩
      (xS l6 57 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_2 :
    (collect 16 ⟨51,8212163785926120448,578712554398843019,6⟩
      (xS l6 51 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f28_3 :
    (collect 16 ⟨43,8212163785926120448,576469550678179979,6⟩
      (xS l6 43 r28.2)).all l28.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c28 :
    (collect 17 r28.1 r28.2).all l28.contains = true := by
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
def l29 : List Nat := [13910321209239966859,13917050220401955979,13917613170353280139,13935015003447137419,13935041340186596491,13935050136027959435,13935050136279617675,13935050187819222155,14061727258917508235,14078549786822481035,14078567104133764235,14078567241569571979,14078576123561940107,14078593578309031051,14997864532472529035,14997899648125141131,14999834857309503627,14999869972962115723,15071910043499921547,15142517502240916619,15142525198822311051,15142533736969569419,15142542515815875723,15142542533062590603,15144487827077891211,15144495523659285643,15144504061806544011,15144512840652850315,15144512857899565195]
open SFS
set_option maxHeartbeats 600000000 in
theorem f29_0 :
    (collect 16 ⟨60,233975473488794624,14987979562036527243,6⟩
      (xS l6 60 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_1 :
    (collect 16 ⟨58,233975473488794624,14123288433581392011,6⟩
      (xS l6 58 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_2 :
    (collect 16 ⟨54,233975473488794624,13853072455939162251,6⟩
      (xS l6 54 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f29_3 :
    (collect 16 ⟨46,233975473488794624,13835128426173857931,6⟩
      (xS l6 46 r29.2)).all l29.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c29 :
    (collect 17 r29.1 r29.2).all l29.contains = true := by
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
    (collect 16 ⟨60,387133045191480320,12682136552822833291,6⟩
      (xS l6 60 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_1 :
    (collect 16 ⟨57,387133045191480320,11673330236291842187,6⟩
      (xS l6 57 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_2 :
    (collect 16 ⟨53,387133045191480320,11538222247470727307,6⟩
      (xS l6 53 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f30_3 :
    (collect 16 ⟨45,387133045191480320,11529250232588075147,6⟩
      (xS l6 45 r30.2)).all l30.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c30 :
    (collect 17 r30.1 r30.2).all l30.contains = true := by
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
def l31 : List Nat := [9810840363113415819,9810874447973876875,9810910663138116747,9810910800809854091,9810944747998577803,9829728804647507083,9875025591551693963,9875095943116002443,9881754602713683083,9881824954277991563,9882387904229315723,9893058612789548171,9893060674373850251,9901786398651880587,10982650309254349963,11027950394691323019,11027950394692375691,11028020746255631499,11028020746256684171,11034780492205687947,11036743120461268107,11045964776021988491,11052724521969947787,11052794873534256267,11054687150225527947,11054707903225169035,11054757501789836427]
open SFS
set_option maxHeartbeats 600000000 in
theorem f31_0 :
    (collect 16 ⟨58,1258605961366737920,10088063167457427595,6⟩
      (xS l6 58 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_1 :
    (collect 16 ⟨57,1258605961366737920,9943947979381571723,6⟩
      (xS l6 57 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_2 :
    (collect 16 ⟨51,1258605961366737920,9802084591119401099,6⟩
      (xS l6 51 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f31_3 :
    (collect 16 ⟨43,1258605961366737920,9799841587398738059,6⟩
      (xS l6 43 r31.2)).all l31.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c31 :
    (collect 17 r31.1 r31.2).all l31.contains = true := by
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
def l32 : List Nat := [9267069122294091915,9270446873755550859,9334588001020579979,9334593636267234443,9334623116673192075,9334663987831542923,9341941517573719179,9407006355412522123,9413963927554135179,9479063949416895627,9479345424393344139,9479345424395441291,9484919896842474635,9486019322568807563,9622831709000339595,9622902060564648075,10487518439406863499,10487518439407916171,10487522837455471755,10487527218320016523,10487527218321069195,10487588790971171979,10487588790972224651,10487593189019780235,10503289817015813259,10559927860019365003,10563822278415777931,10566885432160978059,10631983255034037387]
open SFS
set_option maxHeartbeats 600000000 in
theorem f32_0 :
    (collect 16 ⟨54,1663938723923104768,9277415234530738315,6⟩
      (xS l6 54 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f32_1 :
    (collect 16 ⟨53,1663938723923104768,9268408035275997323,6⟩
      (xS l6 53 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem f32_2 :
    (collect 16 ⟨51,1663938723923104768,9261652635834941579,6⟩
      (xS l6 51 r32.2)).all l32.contains = true := by
  decide +kernel
set_option maxHeartbeats 600000000 in
theorem c32 :
    (collect 17 r32.1 r32.2).all l32.contains = true := by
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
open C3Rows SnakeCross3PortColor
def below (v : C3Rank12.Node) := collect 17 v.1 v.2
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
theorem low_covered {r m : Nat} (hr : 1 ≤ r ∧ r ≤ 11) (hm : m ∈ masks 24 r) : m ∈ available := by
  obtain ⟨v,hv,mem⟩ := low_front hr hm
  have hit := List.contains_iff_mem.mp (List.all_eq_true.mp root_list.2 v hv)
  obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp hit
  have localMem : m ∈ l := List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked (t,l) ht) m mem)
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp routed (t,l) ht) m localMem)
theorem done {r : Nat} (hr : 1 ≤ r ∧ r ≤ 11) : C3Banks.Ranked 24 r := by
  apply ranked_of_rows
  intro m hm x y z mark
  exact covered (s:=r) (by omega) (low_covered hr hm) mark
end C3Low
end
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro s q inj rel _ a b c d total hb hc seq ac le _ _ _ _ _ _ rank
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
  exact C3Low.done (r:=min a c) (by omega) p good win ac rfl (fun _ => le)
