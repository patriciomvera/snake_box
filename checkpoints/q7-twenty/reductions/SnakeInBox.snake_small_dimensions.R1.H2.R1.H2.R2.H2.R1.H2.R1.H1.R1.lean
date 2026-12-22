import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/- Translate the first port to zero and permute the six projected coordinates.
   The triangle becomes [0,40,48]. Normalize a fourth distinct port by
   the stabilizer of that triple. H1 collects the fourth ports used in the
   existing 6-crossing groups. H2 keeps the other forms explicitly.
   The run lengths, crossing order along the path and both layers are
   preserved by each coordinate change. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 40 → has 48 → ∀ n ∈ [7, 9, 11, 25, 33], has n → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f g : Nat, a+b+c+d+e+f+g = 45 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e → 2 ≤ f →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 40 → has 48 → ∀ n ∈ [3, 15, 24, 27, 31, 35, 39], has n → False

theorem support (u v : (Fin 6 → Bool))
    (near : (u ≠ v ∧ ∃ z : (Fin 6 → Bool), (∃ i, u i ≠ z i ∧ ∀ j, j ≠ i → u j = z j) ∧ (∃ i, v i ≠ z i ∧ ∀ j, j ≠ i → v j = z j))) :
    ∃ a b : Fin 6, a ≠ b ∧ ∀ i, (u i ≠ v i ↔ i=a ∨ i=b) := by
  obtain ⟨ne,x,⟨a,ha,ta⟩,⟨b,hb,tb⟩⟩ := near
  have ab : a ≠ b := by
    rintro rfl
    apply ne
    funext i
    by_cases e : i=a
    · subst i; cases y : u a <;> cases z : v a <;> cases t : x a <;> simp_all
    exact (ta i e).trans (tb i e).symm
  refine ⟨a,b,ab,fun i => ⟨?_,?_⟩⟩
  · intro h
    by_cases ea : i=a
    · exact .inl ea
    by_cases eb : i=b
    · exact .inr eb
    exact (h ((ta i ea).trans (tb i eb).symm)).elim
  · rintro (rfl|rfl)
    · exact fun e => ha (e.trans (tb _ ab))
    · exact fun e => hb (e.symm.trans (ta _ ab.symm))

theorem common (u v w : (Fin 6 → Bool)) (a b c d : Fin 6)
    (ab : a≠b) (cd : c≠d)
    (sv : ∀ i, (u i ≠ v i ↔ i=a ∨ i=b))
    (sw : ∀ i, (u i ≠ w i ↔ i=c ∨ i=d))
    (vw : (v ≠ w ∧ ∃ z : (Fin 6 → Bool), (∃ i, v i ≠ z i ∧ ∀ j, j ≠ i → v j = z j) ∧ (∃ i, w i ≠ z i ∧ ∀ j, j ≠ i → w j = z j))) :
    a=c ∨ a=d ∨ b=c ∨ b=d := by
  obtain ⟨j,k,jk,h⟩ := support v w vw
  apply Classical.byContradiction
  intro none
  simp only [not_or] at none
  have left (i) (hi : i=a ∨ i=b) : i=j ∨ i=k := by
    have eq : u i = w i := Classical.byContradiction fun e => by
      have := (sw i).mp e
      omega
    exact (h i).mp fun e => (sv i).mpr hi (eq.trans e.symm)
  have right (i) (hi : i=c ∨ i=d) : i=j ∨ i=k := by
    have eq : u i = v i := Classical.byContradiction fun e => by
      have := (sv i).mp e
      omega
    exact (h i).mp fun e => (sw i).mpr hi (eq.trans e)
  have ha := left a (.inl rfl)
  have hb := left b (.inr rfl)
  have hc := right c (.inl rfl)
  omega

theorem swapTo (s t : Fin 6 → Fin 6) (back : ∀ i, t (s i) = i) (forth : ∀ i, s (t i) = i)
    (a b : Fin 6) :
    ∃ s' t' : Fin 6 → Fin 6, (∀ i, t' (s' i) = i) ∧ (∀ i, s' (t' i) = i) ∧
      s' a=b ∧ ∀ i, i ≠ a → s i ≠ b → s' i=s i := by
  let c := t b
  let r := fun i => if i=a then c else if i=c then a else i
  have twice (i) : r (r i)=i := by
    by_cases e : i=a
    · subst i; by_cases eq : a=c <;> simp [r,eq]
    by_cases eq : i=c
    · subst i; simp [r,e]
    simp [r,e,eq]
  refine ⟨fun i => s (r i),fun i => r (t i),?_,?_,?_,?_⟩
  · intro i; simp only [back,twice]
  · intro i; simp only [twice,forth]
  · simp [r,c,forth]
  · intro i ia ib
    have ic : i≠c := fun e => ib ((congrArg s e).trans (forth b))
    simp [r,ia,ic]

theorem placeThree (a b c : Fin 6) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ s t : Fin 6 → Fin 6, (∀ i, t (s i)=i) ∧ (∀ i, s (t i)=i) ∧
      s 5=a ∧ s 4=b ∧ s 3=c := by
  obtain ⟨s,t,h,g,e,_⟩ := swapTo id id (fun _ => rfl) (fun _ => rfl) 5 a
  obtain ⟨s',t',h',g',f,x⟩ := swapTo s t h g 4 b
  have eq := (x 5 (by decide) (by rwa [e])).trans e
  obtain ⟨s'',t'',h'',g'',hh,y⟩ := swapTo s' t' h' g' 3 c
  exact ⟨s'',t'',h'',g'',(y 5 (by decide) (by rwa [eq])).trans eq,
    (y 4 (by decide) (by rwa [f])).trans f,hh⟩

theorem supportBits (u v : (Fin 6 → Bool)) (a b i j : Fin 6) (s t : Fin 6 → Fin 6)
    (hs : ∀ i, t (s i)=i) (si : s i=a) (sj : s j=b)
    (sv : ∀ i, (u i ≠ v i ↔ i=a ∨ i=b)) (m : Nat)
    (bits : ∀ l : Fin 6, m.testBit l.val = true ↔ l=i ∨ l=j) :
    (fun l => u (s l) != v (s l)) = (fun l : Fin 6 => m.testBit l.val) := by
  funext l
  have inj (x y) : s x=s y ↔ x=y :=
    ⟨fun e => (hs x).symm.trans ((congrArg t e).trans (hs y)),congrArg s⟩
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,bits,sv,←si,←sj,inj,inj]

theorem strict (u v w : (Fin 6 → Bool)) (a b c : Fin 6)
    (sv : ∀ i, u i ≠ v i ↔ i=a ∨ i=b) (sw : ∀ i, u i ≠ w i ↔ i=a ∨ i=c)
    (ne : v≠w) : b≠c := by
  rintro rfl
  apply ne
  funext i
  have h := (sv i).trans (sw i).symm
  cases h0 : u i <;> cases h1 : v i <;> cases h2 : w i <;> simp [h0,h1,h2] at h ⊢

theorem normTriangle (u v w : (Fin 6 → Bool)) (uv : (u ≠ v ∧ ∃ z : (Fin 6 → Bool), (∃ i, u i ≠ z i ∧ ∀ j, j ≠ i → u j = z j) ∧ (∃ i, v i ≠ z i ∧ ∀ j, j ≠ i → v j = z j))) (uw : (u ≠ w ∧ ∃ z : (Fin 6 → Bool), (∃ i, u i ≠ z i ∧ ∀ j, j ≠ i → u j = z j) ∧ (∃ i, w i ≠ z i ∧ ∀ j, j ≠ i → w j = z j))) (vw : (v ≠ w ∧ ∃ z : (Fin 6 → Bool), (∃ i, v i ≠ z i ∧ ∀ j, j ≠ i → v j = z j) ∧ (∃ i, w i ≠ z i ∧ ∀ j, j ≠ i → w j = z j))) :
    ∃ s t : Fin 6 → Fin 6, (∀ i, t (s i)=i) ∧ (∀ i, s (t i)=i) ∧
      (fun l => u (s l) != v (s l)) = (fun i : Fin 6 => (48 : Nat).testBit i.val) ∧ (fun l => u (s l) != w (s l)) = (fun i : Fin 6 => (40 : Nat).testBit i.val) := by
  obtain ⟨a,b,ab,sv⟩ := support _ _ uv
  obtain ⟨c,d,cd,sw⟩ := support _ _ uw
  have useCommon (a b c : Fin 6) (ab : a≠b) (ac : a≠c)
      (av : ∀ i, u i ≠ v i ↔ i=a ∨ i=b) (aw : ∀ i, u i ≠ w i ↔ i=a ∨ i=c) :
      ∃ s t : Fin 6 → Fin 6, (∀ i, t (s i)=i) ∧ (∀ i, s (t i)=i) ∧
      (fun l => u (s l) != v (s l)) = (fun i : Fin 6 => (48 : Nat).testBit i.val) ∧ (fun l => u (s l) != w (s l)) = (fun i : Fin 6 => (40 : Nat).testBit i.val) := by
    obtain ⟨s,t,h,g,i,j,k⟩ := placeThree a b c ab ac (strict u v w a b c av aw vw.1)
    exact ⟨s,t,h,g,supportBits u v a b 5 4 s t h i j av 48 (by decide),
                    supportBits u w a c 5 3 s t h i k aw 40 (by decide)⟩
  rcases common u v w a b c d ab cd sv sw vw with e|e|e|e
  · subst c; exact useCommon a b d ab cd sv sw
  · subst d; exact useCommon a b c ab cd.symm sv (fun i => (sw i).trans or_comm)
  · subst c; exact useCommon b a d ab.symm cd (fun i => (sv i).trans or_comm) sw
  · subst d; exact useCommon b a c ab.symm cd.symm (fun i => (sv i).trans or_comm)
      (fun i => (sw i).trans or_comm)

theorem flipInj (a b c : Bool) : (a != b) = (a != c) ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem isometry (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i) = i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    (∀ x y, f x = f y ↔ x=y) ∧ (∀ x y, edge (f x) (f y) ↔ edge x y) := by
  intro edge f
  have bit (x y : (Fin 6 → Bool)) (i : Fin 6) : f x i = f y i ↔ x (r i) = y (r i) := flipInj _ _ _
  constructor
  · intro x y
    refine ⟨fun e => ?_,congrArg f⟩
    funext j
    simpa only [forth] using (bit x y (t j)).mp (congrFun e _)
  intro x y
  constructor
  · rintro ⟨i,d,e⟩
    refine ⟨r i,fun same => d ((bit x y i).mpr same),fun j ji => ?_⟩
    have ne : t j ≠ i := fun eq => ji ((forth j).symm.trans (congrArg r eq))
    simpa only [forth] using (bit x y _).mp (e (t j) ne)
  · rintro ⟨i,d,e⟩
    refine ⟨t i,?_, fun j ji => (bit x y _).mpr (e _ ?_)⟩
    · intro same
      apply d
      simpa only [forth] using (bit x y _).mp same
    exact fun eq => ji ((back j).symm.trans (congrArg t eq))

theorem nextPort (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (t0 t1 t2 t3 : Fin 51) (lt1 : t0.val+2≤t1.val)
    (lt2 : t1.val+2≤t2.val) (lt3 : t2.val+2≤t3.val)
    (d0 : s t0.castSucc ≠ s t0.succ) (d1 : s t1.castSucc ≠ s t1.succ)
    (d2 : s t2.castSucc ≠ s t2.succ) (d3 : s t3.castSucc ≠ s t3.succ)
    (u v w : (Fin 6 → Bool)) :
    ∃ z : (Fin 6 → Bool), z ≠ u ∧ z ≠ v ∧ z ≠ w ∧
      ∃ i j, s i ≠ s j ∧ q i = z ∧ q j = z := by
  let flips := fun t : Fin 51 => s t.castSucc ≠ s t.succ
  have continuous (t) (ht : flips t) : q t.castSucc=q t.succ :=
    (((rel _ _).mpr (.inl (show t.castSucc.val+1=t.succ.val from rfl))).resolve_left
      (fun h => ht h.1)).2
  have diff (i j : Fin 51) (di : flips i) (dj : flips j) (ij : i.val+2 ≤ j.val) :
      q i.castSucc ≠ q j.castSucc := by
    intro e
    by_cases same : s i.castSucc = s j.castSucc
    · have eq := inj _ _ same e
      have le := congrArg Fin.val eq
      rw [Fin.val_castSucc,Fin.val_castSucc] at le
      omega
    have eq : s i.castSucc = s j.succ := by
      unfold flips at dj
      cases x : s i.castSucc <;> cases y : s j.castSucc <;> cases z : s j.succ <;>
        simp [x,y,z] at same dj ⊢
    have le := congrArg Fin.val (inj _ _ eq (e.trans (continuous j dj)))
    rw [Fin.val_castSucc,Fin.val_succ] at le
    omega
  have d01 := diff t0 t1 d0 d1 lt1
  have d02 := diff t0 t2 d0 d2 (by omega)
  have d03 := diff t0 t3 d0 d3 (by omega)
  have d12 := diff t1 t2 d1 d2 lt2
  have d13 := diff t1 t3 d1 d3 (by omega)
  have d23 := diff t2 t3 d2 d3 lt3
  have other : ∃ t : Fin 51, flips t ∧ q t.castSucc≠u ∧ q t.castSucc≠v ∧ q t.castSucc≠w := by
    apply Classical.byContradiction
    intro none
    have hit (t : Fin 51) (ht : flips t) :
        q t.castSucc=u ∨ q t.castSucc=v ∨ q t.castSucc=w := by
      by_cases h : q t.castSucc=u
      · exact .inl h
      by_cases l : q t.castSucc=v
      · exact .inr (.inl l)
      exact .inr (.inr (Classical.byContradiction fun r => none ⟨t,ht,h,l,r⟩))
    have e0 := hit t0 d0
    have e1 := hit t1 d1
    have e2 := hit t2 d2
    have e3 := hit t3 d3
    clear hit none diff continuous rel inj
    grind
  obtain ⟨t,ht,a,b,c⟩ := other
  exact ⟨_,a,b,c,t.castSucc,t.succ,ht,rfl,(continuous t ht).symm⟩

theorem code (z : (Fin 6 → Bool)) : ∃ x : Fin 64, z = (fun j : Fin 6 => x.val.testBit j.val) := by
  let b := BitVec.ofBoolListLE (List.ofFn z)
  have sz : b.toNat < 64 := by
    have h := b.isLt
    simpa using h
  refine ⟨⟨_,sz⟩,?_⟩
  funext i
  change z i = (BitVec.ofBoolListLE (List.ofFn z)).getLsbD i.val
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  rw [dif_pos (by simp [i.isLt])]; rfl

theorem transport (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (inj : ∀ i j, s i=s j → q i=q j → i=j)
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (u : (Fin 6 → Bool)) (r t : Fin 6 → Fin 6)
    (back : ∀ i, t (r i) = i) (forth : ∀ i, r (t i)=i) :
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    let f := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
    let p := fun i => f (q i)
    let port := fun (z : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ z i=x ∧ z j=x
    let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
    let triangle := fun z => ∃ x y w, port z x ∧ port z y ∧ port z w ∧
      near x y ∧ near x w ∧ near y w
    (∀ i j, s i=s j → p i=p j → i=j) ∧
    (∀ i j, ((s i=s j ∧ edge (p i) (p j)) ∨ (s i ≠ s j ∧ p i=p j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val) ∧
    (∀ x, port q x → port p (f x)) ∧ (¬triangle q → ¬triangle p) := by
  intro edge f p port near tri
  obtain ⟨iso,adj⟩ := isometry u r t back forth
  have eq (x y) : f x=f y ↔ x=y := iso _ _
  have ed (x y) : edge (f x) (f y) ↔ edge x y := adj _ _
  refine ⟨fun i j z e => inj i j z ((eq _ _).mp e),?_,?_,?_⟩
  · intro i j
    unfold p
    rw [eq,ed]
    exact rel i j
  · rintro x ⟨i,j,d,e,g⟩
    exact ⟨i,j,d,congrArg f e,congrArg f g⟩
  · intro nt h
    have surj (x : (Fin 6 → Bool)) : ∃ y, f y=x := by
      refine ⟨fun i => u i != x (t i),?_⟩
      funext j
      simp only [f,back]
      cases u (r j) <;> cases x j <;> rfl
    have lift (x) (hp : port p (f x)) : port q x := by
      obtain ⟨i,j,d,e,g⟩ := hp
      exact ⟨i,j,d,(eq _ _).mp e,(eq _ _).mp g⟩
    have liftEdge (x y) (h : near (f x) (f y)) : near x y := by
      obtain ⟨ne,z,a,b⟩ := h
      obtain ⟨z,rfl⟩ := surj z
      exact ⟨fun e => ne (congrArg f e),z,(ed _ _).mp a,(ed _ _).mp b⟩
    obtain ⟨a,b,c,x,y,z,h1,h2,h3⟩ := h
    obtain ⟨a,rfl⟩ := surj a
    obtain ⟨b,rfl⟩ := surj b
    obtain ⟨c,rfl⟩ := surj c
    exact nt ⟨a,b,c,lift _ x,lift _ y,lift _ z,liftEdge _ _ h1,liftEdge _ _ h2,liftEdge _ _ h3⟩

theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega

/- After anchoring the three ports, sort the coordinates of the fourth.
   Every row below contains a permutation, its inverse, the preimages of
   the three anchors, and the image of the remaining port. The kernel
   checks the entire table against adjacency and the fixed anchors. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem fourth (x : Fin 64) :
    let word := fun n : Nat => fun i : Fin 6 => n.testBit i.val
    let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    (∀ i, word x.val i = word 0 i) ∨ (∀ i, word x.val i = word 40 i) ∨
    (∀ i, word x.val i = word 48 i) ∨ edge (word x.val) (word 0) ∨
    edge (word x.val) (word 40) ∨ edge (word x.val) (word 48) ∨
    (∃ (r t : Fin 6 → Fin 6) (a b c n : Nat),
      let f := fun u : (Fin 6 → Bool) => fun i => word a (r i) != u (r i)
      (∀ i, t (r i) = i) ∧ (∀ i, r (t i) = i) ∧
      a ∈ [0,40,48] ∧ b ∈ [0,40,48] ∧ c ∈ [0,40,48] ∧ n ∈ [3, 7, 9, 11, 15, 24, 25, 27, 31, 33, 35, 39] ∧
      f (word a) = word 0 ∧ f (word b) = word 40 ∧ f (word c) = word 48 ∧
      f (word x.val) = word n) := by
  intro word edge
  let tab : List (List (Fin 6) × List (Fin 6) × Nat × Nat × Nat × Nat) :=
    [([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0, 40, 48, 3),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 2, 1, 3, 4, 5], [0, 2, 1, 3, 4, 5], 0, 40, 48, 3),
     ([1, 2, 0, 3, 4, 5], [2, 0, 1, 3, 4, 5], 0, 40, 48, 3),
     ([0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0, 40, 48, 7),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 1, 2, 5, 4, 3], [0, 1, 2, 5, 4, 3], 40, 0, 48, 9),
     ([1, 0, 2, 5, 4, 3], [1, 0, 2, 5, 4, 3], 40, 0, 48, 9),
     ([0, 1, 2, 5, 4, 3], [0, 1, 2, 5, 4, 3], 40, 0, 48, 11),
     ([2, 0, 1, 5, 4, 3], [1, 2, 0, 5, 4, 3], 40, 0, 48, 9),
     ([0, 2, 1, 5, 4, 3], [0, 2, 1, 5, 4, 3], 40, 0, 48, 11),
     ([1, 2, 0, 5, 4, 3], [2, 0, 1, 5, 4, 3], 40, 0, 48, 11),
     ([0, 1, 2, 5, 4, 3], [0, 1, 2, 5, 4, 3], 40, 0, 48, 15),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 1, 2, 5, 3, 4], [0, 1, 2, 4, 5, 3], 48, 0, 40, 9),
     ([1, 0, 2, 5, 3, 4], [1, 0, 2, 4, 5, 3], 48, 0, 40, 9),
     ([0, 1, 2, 5, 3, 4], [0, 1, 2, 4, 5, 3], 48, 0, 40, 11),
     ([2, 0, 1, 5, 3, 4], [1, 2, 0, 4, 5, 3], 48, 0, 40, 9),
     ([0, 2, 1, 5, 3, 4], [0, 2, 1, 4, 5, 3], 48, 0, 40, 11),
     ([1, 2, 0, 5, 3, 4], [2, 0, 1, 4, 5, 3], 48, 0, 40, 11),
     ([0, 1, 2, 5, 3, 4], [0, 1, 2, 4, 5, 3], 48, 0, 40, 15),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 24),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 25),
     ([1, 0, 2, 4, 5, 3], [1, 0, 2, 5, 3, 4], 40, 48, 0, 25),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 27),
     ([2, 0, 1, 4, 5, 3], [1, 2, 0, 5, 3, 4], 40, 48, 0, 25),
     ([0, 2, 1, 4, 5, 3], [0, 2, 1, 5, 3, 4], 40, 48, 0, 27),
     ([1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], 40, 48, 0, 27),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 31),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 33),
     ([1, 0, 2, 4, 5, 3], [1, 0, 2, 5, 3, 4], 40, 48, 0, 33),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 35),
     ([2, 0, 1, 4, 5, 3], [1, 2, 0, 5, 3, 4], 40, 48, 0, 33),
     ([0, 2, 1, 4, 5, 3], [0, 2, 1, 5, 3, 4], 40, 48, 0, 35),
     ([1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], 40, 48, 0, 35),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 39),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 3),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 2, 1, 4, 5, 3], [0, 2, 1, 5, 3, 4], 40, 48, 0, 3),
     ([1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], 40, 48, 0, 3),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 7),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4], 48, 40, 0, 3),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 2, 1, 3, 5, 4], [0, 2, 1, 3, 5, 4], 48, 40, 0, 3),
     ([1, 2, 0, 3, 5, 4], [2, 0, 1, 3, 5, 4], 48, 40, 0, 3),
     ([0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4], 48, 40, 0, 7),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 9),
     ([1, 0, 2, 4, 5, 3], [1, 0, 2, 5, 3, 4], 40, 48, 0, 9),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 11),
     ([2, 0, 1, 4, 5, 3], [1, 2, 0, 5, 3, 4], 40, 48, 0, 9),
     ([0, 2, 1, 4, 5, 3], [0, 2, 1, 5, 3, 4], 40, 48, 0, 11),
     ([1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], 40, 48, 0, 11),
     ([0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], 40, 48, 0, 15)]
  let pick := fun x : Fin 64 => tab[x.val]!
  have checked : ∀ y : Fin 64,
      let (r0,t0,a,b,c,n) := pick y
      let r := fun i : Fin 6 => r0[i.val]!
      let t := fun i : Fin 6 => t0[i.val]!
      let f := fun u : (Fin 6 → Bool) => fun i => word a (r i) != u (r i)
      (∀ i, word y.val i = word 0 i) ∨ (∀ i, word y.val i = word 40 i) ∨
      (∀ i, word y.val i = word 48 i) ∨ edge (word y.val) (word 0) ∨
      edge (word y.val) (word 40) ∨ edge (word y.val) (word 48) ∨
      ((∀ i, t (r i) = i) ∧ (∀ i, r (t i) = i) ∧
       a ∈ [0,40,48] ∧ b ∈ [0,40,48] ∧ c ∈ [0,40,48] ∧ n ∈ [3, 7, 9, 11, 15, 24, 25, 27, 31, 33, 35, 39] ∧
       (∀ i, f (word a) i = word 0 i) ∧ (∀ i, f (word b) i = word 40 i) ∧
       (∀ i, f (word c) i = word 48 i) ∧ (∀ i, f (word y.val) i = word n i)) := by
    decide +kernel
  have h := checked x
  generalize pick x = row at h
  obtain ⟨r0,t0,a,b,c,n⟩ := row
  rcases h with h|h|h|h|h|h|⟨rt,tr,ha,hb,hc,hn,ea,eb,ec,en⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · right; right; right; right; right; right
    exact ⟨fun i => r0[i.val]!,fun i => t0[i.val]!,a,b,c,n,rt,tr,ha,hb,hc,hn,
      funext ea,funext eb,funext ec,funext en⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro direct remaining s q inj rel a b c d e f g sum min1 min2 min3 min4 min5 shape
  let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
  let port := fun (p : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ p i=x ∧ p j=x
  let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
  let tri := fun p => ∃ x y z, port p x ∧ port p y ∧ port p z ∧
    near x y ∧ near x z ∧ near y z
  let word := fun n : Nat => fun i : Fin 6 => n.testBit i.val
  change tri q → False
  rintro ⟨u,v,w,pu,pv,pw,uv,uw,vw⟩
  obtain ⟨r,t,back,forth,ev,ew⟩ := normTriangle u v w uv uw vw
  let image₁ := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
  let p := fun i => image₁ (q i)
  obtain ⟨inj',rel',move,preserve⟩ := transport s q inj rel u r t back forth
  have zero : image₁ u = word 0 := by
    funext i
    have h : word 0 i = false := (show ∀ j, word 0 j = false by decide) i
    simp [image₁,h]
  have p0 : port p (word 0) := zero ▸ (show port p (image₁ u) from move u pu)
  have pm : port p (word 40) := by
    change image₁ w = word 40 at ew
    rw [← ew]
    exact move w pw
  have p48 : port p (word 48) := by
    change image₁ v = word 48 at ev
    rw [← ev]
    exact move v pv
  have block (u : Bool) (lo n : Nat) (L R : List Bool) (idx : L.length = lo)
      (eq : List.ofFn s = L ++ List.replicate (n+1) u ++ R)
      (i : Fin 52) (pos : lo ≤ i.val ∧ i.val ≤ lo+n) : s i = u := by
    have t : (List.ofFn s)[i.val]? = some (s i) := by
      rw [List.getElem?_ofFn,dif_pos i.isLt]
    rw [eq,List.getElem?_append_left (by simp only [List.length_append,List.length_replicate]; omega),
        List.getElem?_append_right (by omega),List.getElem?_replicate,if_pos (by omega)] at t
    exact (Option.some.inj t).symm
  have side0 := block false (0) a
    ([]) (List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t0 : Fin 51 := ⟨0+a,by omega⟩
  have side1 := block true ((a+1)) b
    (List.replicate (a+1) false) (List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t1 : Fin 51 := ⟨(a+1)+b,by omega⟩
  have side2 := block false ((a+1)+(b+1)) c
    (List.replicate (a+1) false ++ List.replicate (b+1) true) (List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t2 : Fin 51 := ⟨(a+1)+(b+1)+c,by omega⟩
  have side3 := block true ((a+1)+(b+1)+(c+1)) d
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false) (List.replicate (e+1) false ++ List.replicate (f+1) true ++ List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t3 : Fin 51 := ⟨(a+1)+(b+1)+(c+1)+d,by omega⟩
  have side4 := block false ((a+1)+(b+1)+(c+1)+(d+1)) e
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true) (List.replicate (f+1) true ++ List.replicate (g+1) false) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  have bef0 := side0 t0.castSucc (by simp only [Fin.val_castSucc,t0]; omega)
  have aft0 := side1 t0.succ (by simp only [Fin.val_succ,t0]; omega)
  have bef1 := side1 t1.castSucc (by simp only [Fin.val_castSucc,t1]; omega)
  have aft1 := side2 t1.succ (by simp only [Fin.val_succ,t1]; omega)
  have bef2 := side2 t2.castSucc (by simp only [Fin.val_castSucc,t2]; omega)
  have aft2 := side3 t2.succ (by simp only [Fin.val_succ,t2]; omega)
  have bef3 := side3 t3.castSucc (by simp only [Fin.val_castSucc,t3]; omega)
  have aft3 := side4 t3.succ (by simp only [Fin.val_succ,t3]; omega)
  obtain ⟨z,h0,hm,h48,hz⟩ := nextPort s p inj' rel' t0 t1 t2 t3
    (by simp only [t0,t1]; omega) (by simp only [t1,t2]; omega) (by simp only [t2,t3]; omega)
    (by rw [bef0,aft0]; decide) (by rw [bef1,aft1]; decide)
    (by rw [bef2,aft2]; decide) (by rw [bef3,aft3]; decide)
    (word 0) (word 40) (word 48)
  obtain ⟨x,hx⟩ := code z
  change z = word x.val at hx
  subst z
  rcases fourth x with h|h|h|h|h|h|⟨r',t',l1,l2,l3,n,rt,tr,la,lb,lc,slot,ea,eb,ec,en⟩
  · exact h0 (funext h)
  · exact hm (funext h)
  · exact h48 (funext h)
  · exact separate s p rel' _ _ hz p0 h
  · exact separate s p rel' _ _ hz pm h
  · exact separate s p rel' _ _ hz p48 h
  have anchors (l : Nat) (hl : l ∈ [0,40,48]) : port p (word l) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · exact p0
    · exact pm
    · exact p48
  let image₂ := fun x : (Fin 6 → Bool) => fun j => word l1 (r' j) != x (r' j)
  let q' := fun i => image₂ (p i)
  obtain ⟨ii,ee,act,trns⟩ := transport s p inj' rel' (word l1) r' t' rt tr
  have pz : port q' (word 0) := by
    change image₂ (word l1) = word 0 at ea
    rw [← ea]
    exact act _ (anchors _ la)
  have pb : port q' (word 40) := by
    change image₂ (word l2) = word 40 at eb
    rw [← eb]
    exact act _ (anchors _ lb)
  have pc : port q' (word 48) := by
    change image₂ (word l3) = word 48 at ec
    rw [← ec]
    exact act _ (anchors _ lc)
  have pn : port q' (word n) := by
    change image₂ (word x.val) = word n at en
    rw [← en]
    exact act _ hz
  have choose (l : Nat) (mem : l ∈ [3, 7, 9, 11, 15, 24, 25, 27, 31, 33, 35, 39]) : l ∈ [7, 9, 11, 25, 33] ∨ l ∈ [3, 15, 24, 27, 31, 35, 39] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases choose n slot with in1|in2
  · exact direct s q' ii ee a b c d e f g sum min1 min2 min3 min4 min5 shape  pz pb pc n in1 pn
  · exact remaining s q' ii ee a b c d e f g sum min1 min2 min3 min4 min5 shape  pz pb pc n in2 pn

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
