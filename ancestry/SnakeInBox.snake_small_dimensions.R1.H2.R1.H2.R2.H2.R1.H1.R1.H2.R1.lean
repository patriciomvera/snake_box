Warning: truncated output (original token count: 7580)
Total output lines: 559

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/- Translate the first port to zero and permute the six projected coordinates.
   The triangle-free fork becomes [0,12,48]. Normalize a fourth distinct port by
   the stabilizer of that triple. H1 collects the fourth ports used in the
   existing 5-crossing groups. H2 keeps the other forms explicitly.
   The run lengths, crossing order along the path and both layers are
   preserved by each coordinate change. -/
namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [7, 21, 31, 61], has n → False

def H2 : Prop :=
  let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  let port := fun u : Fin 6 → Bool => ∃ i j, s i ≠ s j ∧ q i = u ∧ q j = u
  let near := fun u v : Fin 6 → Bool => u ≠ v ∧ ∃ x, edge u x ∧ edge v x
  let triangle := ∃ u v w, port u ∧ port v ∧ port w ∧
    near u v ∧ near u w ∧ near v w
  ¬triangle →
  let has := fun n : Nat => ∃ i j, s i ≠ s j ∧
    q i = (fun h : Fin 6 => n.testBit h.val) ∧ q j = (fun h : Fin 6 => n.testBit h.val)
  has 0 → has 12 → has 48 → ∀ n ∈ [3, 15, 23, 29, 60, 63], has n → False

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

theorem edgeFlip (u v : (Fin 6 → Bool)) (a b : Fin 6)
    (ab : a ≠ b) (sv : ∀ i, (u i ≠ v i ↔ i=a ∨ i=b)) :
    (∃ i, v i ≠ (fun j => if j=a then !(u j) else u j) i ∧ ∀ j, j ≠ i → v j = (fun j => if j=a then !(u j) else u j) j) := by
  refine ⟨b,?_,fun j jb => ?_⟩
  · simp only [if_neg ab.symm]
    exact ((sv b).mpr (.inr rfl)).symm
  by_cases ja : j=a
  · have diff := (sv j).mpr (.inl ja)
    simp only [if_pos ja]
    cases x : u j <;> cases y : v j <;> simp [x,y] at diff ⊢
  simp only [if_neg ja]
  exact Eq.symm (Classical.byContradiction fun e => ((sv j).mp e).elim ja jb)

theorem disjoint (u v w : (Fin 6 → Bool)) (a b c d : Fin 6)
    (ab : a≠b) (cd : c≠d)
    (sv : ∀ i, (u i ≠ v i ↔ i=a ∨ i=b))
    (sw : ∀ i, (u i ≠ w i ↔ i=c ∨ i=d))
    (vw : v ≠ w) (nf : ¬ (v ≠ w ∧ ∃ z : (Fin 6 → Bool), (∃ i, v i ≠ z i ∧ ∀ j, j ≠ i → v j = z j) ∧ (∃ i, w i ≠ z i ∧ ∀ j, j ≠ i → w j = z j))) :
    a≠c ∧ a≠d ∧ b≠c ∧ b≠d := by
  have v' := edgeFlip u v b a ab.symm (fun i => (sv i).trans or_comm)
  have w' := edgeFlip u w d c cd.symm (fun i => (sw i).trans or_comm)
  have v0 := edgeFlip u v a b ab sv
  have w0 := edgeFlip u w c d cd sw
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl; exact nf ⟨vw,_,v0,w0⟩
  · rintro rfl; exact nf ⟨vw,_,v0,w'⟩
  · rintro rfl; exact nf ⟨vw,_,v',w0⟩
  · rintro rfl; exact nf ⟨vw,_,v',w'⟩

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

theorem normFork (u v w : (Fin 6 → Bool)) (uv : (u ≠ v ∧ ∃ z : (Fin 6 → Bool), (∃ i, u i ≠ z i ∧ ∀ j, j ≠ i → u j = z j) ∧ (∃ i, v i ≠ z i ∧ ∀ j, j ≠ i → v j = z j))) (uw : (u ≠ w ∧ ∃ z : (Fin 6 → Bool), (∃ i, u i ≠ z i ∧ ∀ j, j ≠ i → u j = z j) ∧ (∃ i, w i ≠ z i ∧ ∀ j, j ≠ i → w j = z j))) (vw : v≠w) (nf : ¬ (v ≠ w ∧ ∃ z : (Fin 6 → Bool), (∃ i, v i ≠ z i ∧ ∀ j, j ≠ i → v j = z j) ∧ (∃ i, w i ≠ z i ∧ ∀ j, j ≠ i → w j = z j))) :
    ∃ s t : Fin 6 → Fin 6, (∀ i, t (s i)=i) ∧ (∀ i, s (t i)=i) ∧
      (fun l => u (s l) != v (s l)) = (fun i : Fin 6 => (48 : Nat).testBit i.val) ∧ (fun l => u (s l) != w (s l)) = (fun i : Fin 6 => (12 : Nat).testBit i.val) := by
  obtain ⟨a,b,ab,sv⟩ := support _ _ uv
  obtain ⟨c,d,cd,sw⟩ := support _ _ uw
  obtain ⟨ac,ad,bc,bd⟩ := disjoint u v w a b c d ab cd sv sw vw nf
  obtain ⟨s,t,h,g,i,j,k⟩ := placeThree a b c ab ac bc
  obtain ⟨r,l,f,e,m,x⟩ := swapTo s t h g 2 d
  exact ⟨r,l,f,e,supportBits u v a b 5 4 r l f
    ((x 5 (by decide) (by rwa [i])).trans i)
    ((x 4 (by decide) (by rwa [j])).trans j) sv 48 (by decide),
    supportBits u w c d 3 2 r l f
    ((x 3 (by decide) (by rwa [k])).trans k) m sw 12 (by decide)⟩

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
    (t0 …2580 tokens truncated…, 2, 3, 5, 4], 0, 12, 48, 29),
     ([0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4], 0, 12, 48, 31),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 1, 4, 5, 2, 3], [0, 1, 4, 5, 2, 3], 0, 48, 12, 15),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 1, 4, 5, 2, 3], [0, 1, 4, 5, 2, 3], 0, 48, 12, 29),
     ([1, 0, 4, 5, 2, 3], [1, 0, 4, 5, 2, 3], 0, 48, 12, 29),
     ([0, 1, 4, 5, 2, 3], [0, 1, 4, 5, 2, 3], 0, 48, 12, 31),
     ([0,1,2,3,4,5],[0,1,2,3,4,5],0,0,0,0),
     ([0, 1, 4, 5, 3, 2], [0, 1, 5, 4, 2, 3], 0, 48, 12, 29),
     ([1, 0, 4, 5, 3, 2], [1, 0, 5, 4, 2, 3], 0, 48, 12, 29),
     ([0, 1, 4, 5, 3, 2], [0, 1, 5, 4, 2, 3], 0, 48, 12, 31),
     ([0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0, 12, 48, 60),
     ([0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0, 12, 48, 61),
     ([1, 0, 2, 3, 4, 5], [1, 0, 2, 3, 4, 5], 0, 12, 48, 61),
     ([0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], 0, 12, 48, 63)]
  let pick := fun x : Fin 64 => tab[x.val]!
  have checked : ∀ y : Fin 64,
      let (r0,t0,a,b,c,n) := pick y
      let r := fun i : Fin 6 => r0[i.val]!
      let t := fun i : Fin 6 => t0[i.val]!
      let f := fun u : (Fin 6 → Bool) => fun i => word a (r i) != u (r i)
      (∀ i, word y.val i = word 0 i) ∨ (∀ i, word y.val i = word 12 i) ∨
      (∀ i, word y.val i = word 48 i) ∨ edge (word y.val) (word 0) ∨
      edge (word y.val) (word 12) ∨ edge (word y.val) (word 48) ∨
      ((∀ i, t (r i) = i) ∧ (∀ i, r (t i) = i) ∧
       a ∈ [0,12,48] ∧ b ∈ [0,12,48] ∧ c ∈ [0,12,48] ∧ n ∈ [3, 5, 7, 15, 20, 21, 23, 29, 31, 60, 61, 63] ∧
       (∀ i, f (word a) i = word 0 i) ∧ (∀ i, f (word b) i = word 12 i) ∧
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
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1.H2 := by
  intro direct remaining s q inj rel a b c d e f sum min1 min2 min3 min4 shape
  let edge := fun x y : (Fin 6 → Bool) => (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
  let port := fun (p : Fin 52 → (Fin 6 → Bool)) (x : (Fin 6 → Bool)) => ∃ i j, s i ≠ s j ∧ p i=x ∧ p j=x
  let near := fun x y : (Fin 6 → Bool) => x ≠ y ∧ ∃ z, edge x z ∧ edge y z
  let tri := fun p => ∃ x y z, port p x ∧ port p y ∧ port p z ∧
    near x y ∧ near x z ∧ near y z
  let word := fun n : Nat => fun i : Fin 6 => n.testBit i.val
  change (¬tri q ∧ ∃ u v w, port q u ∧ port q v ∧ port q w ∧ near u v ∧ near u w ∧ v ≠ w) → False
  rintro ⟨nt,u,v,w,pu,pv,pw,uv,uw,vw⟩
  have nf : ¬near v w := fun e => nt ⟨u,v,w,pu,pv,pw,uv,uw,e⟩
  obtain ⟨r,t,back,forth,ev,ew⟩ := normFork u v w uv uw vw nf
  let image₁ := fun x : (Fin 6 → Bool) => fun j => u (r j) != x (r j)
  let p := fun i => image₁ (q i)
  obtain ⟨inj',rel',move,preserve⟩ := transport s q inj rel u r t back forth
  have zero : image₁ u = word 0 := by
    funext i
    have h : word 0 i = false := (show ∀ j, word 0 j = false by decide) i
    simp [image₁,h]
  have p0 : port p (word 0) := zero ▸ (show port p (image₁ u) from move u pu)
  have pm : port p (word 12) := by
    change image₁ w = word 12 at ew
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
    ([]) (List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t0 : Fin 51 := ⟨0+a,by omega⟩
  have side1 := block true ((a+1)) b
    (List.replicate (a+1) false) (List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t1 : Fin 51 := ⟨(a+1)+b,by omega⟩
  have side2 := block false ((a+1)+(b+1)) c
    (List.replicate (a+1) false ++ List.replicate (b+1) true) (List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t2 : Fin 51 := ⟨(a+1)+(b+1)+c,by omega⟩
  have side3 := block true ((a+1)+(b+1)+(c+1)) d
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false) (List.replicate (e+1) false ++ List.replicate (f+1) true) (by simp [Nat.add_assoc])
    (by simpa only [List.nil_append,List.append_nil,List.append_assoc] using shape)
  let t3 : Fin 51 := ⟨(a+1)+(b+1)+(c+1)+d,by omega⟩
  have side4 := block false ((a+1)+(b+1)+(c+1)+(d+1)) e
    (List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true) (List.replicate (f+1) true) (by simp [Nat.add_assoc])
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
    (word 0) (word 12) (word 48)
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
  have anchors (l : Nat) (hl : l ∈ [0,12,48]) : port p (word l) := by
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
  have pb : port q' (word 12) := by
    change image₂ (word l2) = word 12 at eb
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
  have choose (l : Nat) (mem : l ∈ [3, 5, 7, 15, 20, 21, 23, 29, 31, 60, 61, 63]) : l ∈ [7, 21, 31, 61] ∨ l ∈ [3, 15, 23, 29, 60, 63] ∨ l=5 ∨ l=20 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have none : ¬ tri q' := trns (preserve nt)
  have rel0 : near (word 0) (word 12) :=
    ⟨fun e => (show word 0 2 ≠ word 12 2 by decide) (congrFun e 2),word 4,by decide,by decide⟩
  rcases choose n slot with in1|in2|e5|e20
  · exact direct s q' ii ee a b c d e f sum min1 min2 min3 min4 shape none pz pb pc n in1 pn
  · exact remaining s q' ii ee a b c d e f sum min1 min2 min3 min4 shape none pz pb pc n in2 pn
  · subst n
    have r0 : near (word 0) (word 5) :=
      ⟨fun e => (show word 0 2 ≠ word 5 2 by decide) (congrFun e 2),word 4,by decide,by decide⟩
    have r1 : near (word 12) (word 5) :=
      ⟨fun e => (show word 12 3 ≠ word 5 3 by decide) (congrFun e 3),word 4,by decide,by decide⟩
    exact none ⟨_,_,_,pz,pb,pn,rel0,r0,r1⟩
  · subst n
    have r0 : near (word 0) (word 20) :=
      ⟨fun e => (show word 0 2 ≠ word 20 2 by decide) (congrFun e 2),word 4,by decide,by decide⟩
    have r1 : near (word 12) (word 20) :=
      ⟨fun e => (show word 12 3 ≠ word 20 3 by decide) (congrFun e 3),word 4,by decide,by decide⟩
    exact none ⟨_,_,_,pz,pb,pn,rel0,r0,r1⟩

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
