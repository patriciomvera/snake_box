import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Wedge
def adjacent (p x: Nat): Bool:= [1,2,4,8,16,32].contains (p ^^^ x)
def odd6 (x: Nat): Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)

abbrev Word (n : Nat) := Fin n → Bool
def FlipAt {n : Nat} (x y : Word n) (i : Fin n) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
def wordAdj {n : Nat} (x y : Word n) : Prop := ∃ i, FlipAt x y i
def singleFlip (n x y : Nat) := (List.range n).any (fun i => x ^^^ (1 <<< i) == y)

def pack {n : Nat} (w : Word n) : Nat := (BitVec.ofBoolListLE (List.ofFn w)).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt {n : Nat} (w : Word n) : pack w < 2^n := by
  simpa only [pack,List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_bit {n : Nat} (w : Word n) (i : Fin n) : (pack w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = w i
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getD_getElem?]
  rw [dif_pos (by simp [i.isLt]),List.getElem_ofFn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective {n : Nat} : Function.Injective (@pack n) := by
  intro a b he
  funext i
  rw [←pack_bit a i,←pack_bit b i,he]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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



abbrev Path := Fin 52 → Bool × Word 6
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧
  ∀ i j, (((p i).1 = (p j).1 ∧ wordAdj (p i).2 (p j).2) ∨
    ((p i).1 ≠ (p j).1 ∧ (p i).2 = (p j).2)) ↔ i.val+1=j.val ∨ j.val+1=i.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Word 6) : adjacent (pack x) (pack y) ↔ wordAdj x y := by
  rw [← packAdj, adjacent, List.contains_iff_mem, singleFlip, List.any_eq_true]
  have h : [1,2,4,8,16,32] = (List.range 6).map (fun i => 1 <<< i : Nat → Nat) := by decide
  rw [h,List.mem_map]
  apply exists_congr
  intro i
  rw [beq_iff_eq]
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩
  · rintro ⟨m,e⟩
    exact ⟨m, by rw [← e, ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩


def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1


def changes : Bool → List Bool → Nat
  | _, [] => 0
  | s, t :: xs => (if s = t then 0 else 1) + changes t xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

def bit (x : Nat) := if odd6 x then 1 else 0
def tailSides (p : Path) (i : Fin 52) (n : Nat) (h : i.val+n=51) :=
  List.ofFn fun j : Fin n => (p ⟨i.val+j.val+1,by omega⟩).1
def Starts (p : Path) (x : Nat) (u : Nat) :=
  ∃ i j : Fin 52, u ≤ i.val ∧ i.val+1=j.val ∧ col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close {p : Path} (g : Good p) {i j : Fin 52} (eq : col p i = col p j) :
    i = j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
  by_cases h : (p i).1 = (p j).1
  · exact .inl (g.1 (Prod.ext h (pack_injective eq)))
  exact .inr ((g.2 i j).mp (.inr ⟨h,pack_injective eq⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projectAux (p : Path) (g : Good p) (n : Nat) (i : Fin 52) (h : i.val+n=51) :
    ∃ w d : List Nat, w.Nodup ∧ d.Nodup ∧
      (∀ x, x ∈ w ↔ ∃ j : Fin 52, i.val ≤ j.val ∧ col p j = x) ∧
      (∀ x, x ∈ d ↔ Starts p x i.val) ∧
      d.length = changes (p i).1 (tailSides p i n h) ∧
      w.length + d.length = n+1 ∧
      2*w.countP odd6 + 1 = w.length + bit (col p i) + bit (col p 51) := by
  induction n generalizing i with
  | zero =>
    have e : i=51 := Fin.ext (by omega)
    subst i
    refine ⟨[col p 51],[],by simp,by simp,?_,?_,by simp [tailSides,changes],rfl,?_⟩
    · intro x
      simp only [List.mem_singleton]
      exact ⟨fun eq => ⟨51,Nat.le_refl _,eq.symm⟩,fun ⟨j,hj,c⟩ => c.symm.trans (congrArg (col p) (Fin.ext (by omega)))⟩
    · intro x
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨a,b,ha,hb,_⟩
      omega
    · simp [bit]; split <;> omega
  | succ n ih =>
    let j : Fin 52 := ⟨i.val+1,by omega⟩
    have ij : i.val+1=j.val := rfl
    have hj : j.val+n=51 := by omega
    obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := ih j hj
    have ts : tailSides p i (n+1) h = (p j).1 :: tailSides p j n hj := by
      unfold tailSides
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext a
      exact congrArg (fun l => (p l).1) (Fin.ext (by simp; omega))
    rw [ts, changes]
    have sm (x) : Starts p x i.val ↔
        (col p i=x ∧ col p j=x ∧ (p i).1 ≠ (p j).1) ∨ Starts p x j.val := by
      constructor
      · rintro ⟨a,b,ha,hb,r⟩
        by_cases e : i=a
        · have f : j=b := Fin.ext (by omega)
          exact .inl (e.symm ▸ f.symm ▸ r)
        exact .inr ⟨a,b,by omega,hb,r⟩
      · rintro (r|⟨a,b,ha,hb,r⟩)
        · exact ⟨i,j,Nat.le_refl _,ij,r⟩
        exact ⟨a,b,by omega,hb,r⟩
    have wm (x) : (∃ a : Fin 52, i.val ≤ a.val ∧ col p a=x) ↔ x=col p i ∨ x ∈ w := by
      rw [mw]
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_cases e : a=i
        · exact .inl (congrArg _ e)
        exact .inr ⟨a,by omega,rfl⟩
      · rintro (rfl|⟨a,ha,rfl⟩)
        · exact ⟨i,Nat.le_refl _,rfl⟩
        exact ⟨a,by omega,rfl⟩
    rcases (g.2 i j).mpr (.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have f := flip (col p i) (col p j) (pack_lt (p i).2) ((adj_pack _ _).mpr a)
      have ne : col p i ≠ col p j := by intro e; rw [e] at f; simp at f
      refine ⟨col p i :: w,d,List.nodup_cons.mpr ⟨?_,nw⟩,nd,fun x => List.mem_cons.trans (wm x).symm,?_,by simp [s,sz],by simp; omega,?_⟩
      · rw [mw]
        rintro ⟨b,hb,e⟩
        have := close g e
        exact ne (e.symm.trans (congrArg _ (Fin.ext (by omega))))
      · intro x
        simp [sm,s,md]
      · simp only [List.countP_cons,List.length_cons,bit] at bal ⊢
        cases u : odd6 (col p i) <;> cases v : odd6 (col p j) <;> simp [u,v] at f bal ⊢ <;> omega
    · have eq : col p i = col p j := congrArg pack a
      refine ⟨w,col p i :: d,nw,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,by simp [s,sz,Nat.add_comm],by simp; omega,by rwa [eq]⟩
      · rw [md]
        rintro ⟨a,b,ha,hb,_,e,_⟩
        have := close g e
        omega
      · intro x
        rw [wm]
        exact ⟨Or.inr,fun z => z.elim (fun ex => (mw x).mpr ⟨j,Nat.le_refl _,eq.symm.trans ex.symm⟩) id⟩
      · intro x
        simp [sm,eq,s,md,eq_comm]

structure Sheet (p : Path) (k : Nat) (w d : List Nat) : Prop where
  good : Good p
  nd : w.Nodup
  distinct : d.Nodup
  seen : ∀ x, x ∈ w ↔ ∃ j, col p j = x
  ports : ∀ x, x ∈ d ↔ Double p x
  size : d.length = k
  area : w.length + k = 52
  balance : 2*w.countP odd6 + 1 = w.length + bit (col p 0) + bit (col p 51)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem projection (p : Path) (ord : Good p) :
    ∃ w d, Sheet p (changes (p 0).1 (tailSides p 0 51 rfl)) w d := by
  obtain ⟨w,d,nw,nd,mw,md,sz,len,bal⟩ := projectAux p ord 51 0 rfl
  refine ⟨w,d,ord,nw,nd,?_,?_,sz,by omega,bal⟩
  · simp [mw]
  · simp [md,Starts,Double]

variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.bound (h : Sheet p k w d) : ∀ x ∈ w, x < 64 := by
  intro x hx
  obtain ⟨i,rfl⟩ := (h.seen x).mp hx
  exact pack_lt _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.degree (h : Sheet p k w d) (x : Nat) (hx : x ∈ d) :
    w.countP (adjacent x) ≤ 2 := by
  have dbl := (h.ports x).mp hx
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : w.filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.seen y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.good.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]


def cube := List.range 64
def emptyCols (w : List Nat) := cube.filter fun x => !w.contains x
def shade (b : Bool) (x : Nat) := odd6 x == b
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (subsetCount cube w f List.nodup_range)
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset (h.nd.sublist List.filter_sublist)
    intro x hx
    simp only [cube,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
    exact ⟨⟨h.bound x hx.1,hx.1⟩,hx.2⟩
  rwa [eq] at a

def cap (k : Nat) := (13+k)/2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.capacity (h : Sheet p k w d) :
    (emptyCols w).length = 12+k ∧
    ∀ b, (12+k)/2 ≤ (emptyCols w).countP (shade b) ∧
         (emptyCols w).countP (shade b) ≤ cap k := by
  have ar := h.area
  have a := h.split (fun _ => true)
  have t (l : List Nat) : l.countP (fun _ => true) = l.length := by
    induction l <;> simp_all only [List.countP_cons, List.length_cons, ↓reduceIte, List.countP_nil,List.length_nil]
  rw [t,t,t,show cube.length = 64 by rfl] at a
  have b := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at b
  have c := h.balance
  have e (x) : bit x ≤ 1 := by unfold bit; split <;> decide
  have e0 := e (col p 0)
  have e1 := e (col p 51)
  have comp (l : List Nat) : l.countP (shade false) + l.countP odd6 = l.length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases hx : odd6 x <;> simp [shade,hx] at * <;> omega
  refine ⟨by omega,?_⟩
  intro z
  have := comp (emptyCols w)
  unfold cap
  cases z
  · omega
  · rw [show shade true = odd6 by funext x; simp [shade]]
    omega


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2

def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset
      ((List.nodup_range.sublist (show List.Sublist (emptyCols w) cube from List.filter_sublist)).sublist List.filter_sublist)
    intro x hx
    obtain ⟨hx,ex⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ad⟩ := List.any_eq_true.mp ex
    obtain ⟨i,j,_,e,_⟩ := (h.ports y).mp (sub hy)
    have lt : y<64 := e ▸ (show col p i < 64 from pack_lt _)
    have f := flip y x lt ad
    rw [mono y hy] at f
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

end Wedge


namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.OrbitH7
open Wedge
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
  have nine : missing w (columns true) ≤ 10 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 7 = 10 by decide] using a
  have paid := charge w (columns true)
  have zero : allowance = 0 := rfl
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 16 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
  constructor
  · unfold PoolCut; omega
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega
end Q7.OrbitH7
namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,63]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertH7

namespace Q7.OrbitH7
open Wedge CertH7
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 7 t d
  ends : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  exact if_neg (Ne.symm h.ends)

def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
    (a : assign p (257+2*k) = true) (b : assign p (258+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨s,i,hs,hi,dx⟩ := a
  obtain ⟨u,j,hu,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : s = u ∧ i = j := by
    cases bx : (endCol p s).testBit i <;> cases byy : (endCol p u).testBit j <;>
      simp only [bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> omega
  rw [eq.1,eq.2] at dx
  omega

theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

end Q7.OrbitH7
namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7

def rank (d : List Nat) (n : Nat) := d.countP (fun a => decide (a<n))
def D (x : Nat) := 281+x
def T (x j : Nat) := 344+7*x+j
noncomputable def ext (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else if n ≤ 344 then decide (n-281 ∈ d)
  else decide ((n-345)%7+1 ≤ rank d ((n-345)/7))

theorem countStep (d : List Nat) (nd : d.Nodup) (x : Nat) :
    rank d (x+1) = rank d x + if x ∈ d then 1 else 0 := by
  induction d with
  | nil => simp [rank]
  | cons y t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h := ih n
    simp only [rank,List.countP_cons,decide_eq_true_eq,List.mem_cons] at h ⊢
    by_cases e : x=y
    · subst y; simp [ne] at h ⊢; omega
    simp only [e,false_or]
    simp only [show y<x+1 ↔ y<x by omega]; omega

theorem delta (p : Path) (d : List Nat) (x) (b : x<64) :
    ext p d (D x) = true ↔ x ∈ d := by
  simp [ext,D,show ¬281+x≤280 by omega,show 281+x≤344 by omega]

theorem value (p : Path) (d : List Nat) (x j) (l : 1≤j) (u : j≤7) :
    ext p d (T x j) = true ↔ j ≤ rank d x := by
  unfold ext T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
    show (344+7*x+j-345)%7+1=j by omega, show (344+7*x+j-345)/7=x by omega]

variable {d t : List Nat} {p : Path} (h : Physical d t p)
include h

theorem finish : Valid (ext p d) (pos (T 64 7)) := by
  apply posOk
  rw [value _ _ _ _ (by decide) (by decide)]
  have sub : d ⊆ d.filter (fun a => decide (a<64)) := by
    intro x hx
    obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩
  have := h.sh.distinct.length_le_of_subset sub
  rw [h.sh.size] at this
  rwa [rank,List.countP_eq_length_filter]

theorem start (j : Nat) (ok : 1 ≤ j ∧ j ≤ 7) : Valid (ext p d) (neg (T 0 j)) := by
  apply negOk
  rw [ne_eq,value _ _ _ _ ok.1 ok.2]
  have : rank d 0 = 0 := by simp [rank]
  omega

theorem inc (x j) (ok : x < 64 ∧ 1 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (D x)) := by
  by_cases a : ext p d (T (x+1) j)
  · by_cases b : ext p d (T x j)
    · exact left (right (posOk b))
    apply right; apply posOk
    rw [delta p d x ok.1]
    rw [value _ _ _ _ ok.2.1 ok.2.2,countStep d h.sh.distinct] at a
    rw [value _ _ _ _ ok.2.1 ok.2.2] at b
    split at a <;> first | assumption | omega
  exact left (left (negOk a))

theorem prev (x j) (ok : x < 64 ∧ 2 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (T x (j-1))) := by
  by_cases a : ext p d (T (x+1) j)
  · apply right; apply posOk
    rw [value _ _ _ _ (by omega) (by omega)]
    rw [value _ _ _ _ (by omega) ok.2.2,countStep d h.sh.distinct] at a
    split at a <;> omega
  exact left (left (negOk a))

theorem pinD (x s : Nat) (ok : x < 64 ∧ s < 2) :
    Valid (ext p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : ext p d (D x)
  · apply right; apply posOk
    rw [delta p d x ok.1] at a
    obtain ⟨i,j,_,ci,cj,ne⟩ := (h.sh.ports x).mp a
    rw [ext,if_pos (by unfold slot;omega),cell ok.1 ok.2]
    have dif := mt (layer_eq p i j).mp ne
    have := layer_lt p i
    have := layer_lt p j
    by_cases eq : layer p i=s
    · exact ⟨i,ci,eq⟩
    exact ⟨j,cj,by omega⟩
  exact left (negOk a)
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
theorem Physical.even (h : Physical d t p) (s : Nat) : odd6 (endCol p s) = false := by
  have a := Wedge.tight h.sh (by decide) ports h.sub (by decide)
  rw [show Wedge.cube.countP (Wedge.nearSet ports) = 16 by decide +kernel,
      show ports.length=3 by rfl, show Wedge.cap 7=10 by rfl] at a
  have b := (Wedge.oddBudget h.sh (by decide)).1
  unfold Wedge.bit at a
  unfold endCol
  split <;> first | rw [←b]; split at a <;> simp_all | split at a <;> simp_all

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    (odd6 (project x) = false ∧ assign p (endpoint (project x) (sheet x))) ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact ⟨h.even 0,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact ⟨h.even 1,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.horiz (h : Physical d t p) (x s : Nat) (ns : List Nat)
    (hx : x ∈ ports) (hs : s < 2) (all : ∀ y : Fin 64, adjacent x y.val → y.val ∈ ns) :
    ∃ y ∈ ns, assign p (slot y s) = true := by
  have b := (geometry h.sh h.sub true).2 x hx
  rw [List.countP_eq_length_filter] at b
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ci,li⟩ := h.both x (1-s) hx (by omega)
  obtain ⟨j,cj,lj⟩ := h.both x s hx hs
  have ij := (h.ord.2 i j).mp (.inr ⟨fun e => by have := (layer_eq _ _ _).mpr e; omega,
    pack_injective (ci.trans cj.symm)⟩)
  let a : Fin 52 := ⟨i.val-1,by omega⟩
  let z : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : t.filter (adjacent x) ⊆ [col p (if i.val+1=j.val then a else z)] := by
    intro y hy
    obtain ⟨m,ad⟩ := List.mem_filter.mp hy
    obtain ⟨u,rfl⟩ := (h.sh.seen y).mp m
    have nsu := all ⟨_,col_lt p u⟩ ad
    have ne : layer p u ≠ s := fun e => no ⟨_,nsu,(cell (col_lt p u) hs).mpr ⟨u,rfl,e⟩⟩
    have su := (layer_eq p i u).mp (by have := layer_lt p u; omega)
    rw [←ci] at ad
    have e := (h.ord.2 i u).mp (.inl ⟨su,(adj_pack _ _).mp ad⟩)
    have ju : j ≠ u := by intro q; subst u;omega
    apply List.mem_singleton.mpr
    apply congrArg (col p)
    apply Fin.ext
    split <;> simp [a,z] <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega
  have c := (h.sh.nd.sublist List.filter_sublist).length_le_of_subset sub
  simp at c
  omega
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat} (h : Physical d t p)

theorem before {x} (b : x ≤ 280) : ext p d x = assign p x := if_pos b
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      (if odd6 (project x) then 0 else pos (endpoint (project x) (sheet x)))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [e,if_neg (by decide)]
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)

theorem row (x s ns) (ok : x ∈ ports ∧ s < 2 ∧ (∀ y : Fin 64, adjacent x y.val → y.val ∈ ns)
    ∧ (∀ z ∈ ns, z < 64)) : Valid (ext p d) (lits (fun z => pos (slot z s)) ns) := by
  obtain ⟨y,hy,e⟩ := h.horiz x s ns ok.1 ok.2.1 ok.2.2.1
  apply anyOk (g:=fun z => pos (slot z s)) hy
  apply posOk
  have := ok.2.2.2 y hy
  rw [before (by unfold slot;omega)]
  exact e

theorem regular (x : Nat) (hx : x ∈ columns true) : bad t x = false := by
  have cut := (geometry h.sh h.sub true).1
  unfold PoolCut allowance at cut
  apply Bool.eq_false_iff.mpr
  intro e
  have := List.countP_pos_iff.mpr ⟨x,hx,e⟩
  omega

theorem forced (x s : Nat) (ok : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid (ext p d) (neg (slot x s)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  apply negOk
  rw [ne_eq,before (by unfold slot;omega),cell b ok.2.2]
  intro seen
  obtain ⟨i,e,_⟩ := seen
  have m := List.contains_iff_mem.mpr ((h.sh.seen x).mpr ⟨i,e⟩)
  rw [bad,if_pos m] at a
  simp [ok.2.1] at a

theorem filled (x : Nat) (ok : x ∈ columns true ∧ mult x = 0) :
    Valid (ext p d) (pos (slot x 0) ||| pos (slot x 1)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  have hit : x ∈ t := by
    by_cases e : x ∈ t
    · exact e
    simp [bad,e,ok.2] at a
  rcases (h.present_iff b).mpr hit with e|e
  · apply left; apply posOk; rw [before (by unfold slot;omega)]; exact e
  · apply right; apply posOk; rw [before (by unfold slot;omega)]; exact e
end Q7.OrbitH7


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae35469893)) (.fork (leaf 0xf61bc3584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d452825) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19e2444788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ba2744a88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12689c)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c45682d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122814)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3785f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3cc728e3)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1298a2)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x610a212422843084)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3945a8a5)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe35bf37c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c456831) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x124898)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x202384688a1)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb7d68236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14e29451883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf05d9256)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4f01e)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12223c46889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021e43a859) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x109147) (leaf 0x1be33c4f88f)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61ec39863) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x123896)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11a804)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844e891) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xecdd2254)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235462855)) (.fork (leaf 0x1021c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x1622b45582d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xcbd9031e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8c5)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe65c5388)) (leaf 0x1a233c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d4598a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdbdb024a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e639471863)) (.fork (leaf 0x15a2744888d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbcd722e2)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1161fb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf45e1258)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x85)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc2d7e23c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f63746d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e440879)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdfdb824c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3b873) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd1d9c244)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be36c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c48821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xeadce252)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1121ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc9d8c240)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128820)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd95ab248)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ce394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb9d6c236)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1662ac51883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x5d03a)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2dc4f897)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe25bd24e)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe618c29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c456891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd5da4246)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023846e8d1)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5d64234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844e821) (leaf 0x149862))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xee5d53a8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3544a855)) (.fork (leaf 0xee1d439863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x19222424809)) (.fork (leaf 0x1da2f4568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcdd94242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1151dd)) (.fork (leaf 0x1021f43a86d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe75c738c)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62d459893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1422744a81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdcdb224a)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da394718a5)) (.fork (leaf 0x10e18d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11d88a)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x12d82a)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 20 0 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e478881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11e80c)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63746d8cb)) (.fork (leaf 0xee1cc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdf5b724c)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xba1540e815)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd0d9a244)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb0d5a2b2)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe9dcc252)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b2354698c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x10d1ab) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c71867)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120810)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2ec568ab)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14585a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe45c124e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf61cc1d833)) (.fork (leaf 0x1101b1) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd85a9248)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb8d6a236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x14a864))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e434839) (leaf 0x13583a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba3544e895)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12781e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61ec39853) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd4da2246)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x116a2b)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023e4748b9)) (.fork (leaf 0x14227448821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeddd4254)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba35462895)) (.fork (leaf 0x1021c436831) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x15a2ac5288d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16a2644a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x121892)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x104a07) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe6dc638a)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646a859)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744a88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdc5b124a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbdd742e6)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf55e3258)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x87)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f2fc)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d452895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b924c)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c69897)) (.fork (leaf 0x1e61dc39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1be35c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb2d5e2ba)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844e899) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12a824)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12620c09803)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xcad8e240)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe5dc4250)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba15426845)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12589a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbbd702de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10ea1b)) (.fork (leaf 0x1c62cc51883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12c8a8)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758723e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2d4568a5)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe2dbe37a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd65a5348)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023846c8d1)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6d66234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x10e1a1) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12b826)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61d439853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10213d) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xced96242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe7dc838e)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdd5b324a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11518d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbfd782ee)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xf7de825a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469853)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023f470881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x109151) (leaf 0xc157b2f4)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1cc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc71873)) (.fork (leaf 0x13a2544681d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdedb624c)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2944682d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122894)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ee3cc738e3)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe95cb252)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10d1d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc8589310)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee39c5b8a7)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe3dc037e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc1b833)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd7da8248)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb8569236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15629451883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43a839) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d44e895)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe0dba372)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be35c63857)) (.fork (leaf 0xf61cc29833) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd45a1246)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb4561234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xed5d3254)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c436851) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12222408809)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121812)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x102a03) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c678c7)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe6dc6250)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d439855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762d459893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdbdb035e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbd5732e4)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf4de2258)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469853)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x7)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc357f23c)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023f44087d)) (.fork (leaf 0x1111b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdfdb836e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c69857)) (.fork (leaf 0xee1cc31833) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd259d338)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xeb5cf252)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11620c05803)) (.fork (leaf 0x1161ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xca58d240)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1288a0)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133836))) (.fork (.fork (leaf 0x9611421803) (leaf 0x20230440841)) (.fork (leaf 0x16e2d459893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd9dac248)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce39471863)) (.fork (leaf 0x13a2444688b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1c62ac51883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12c828)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b43584d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c4f897)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd5da4346)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6565234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1d439833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45588d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xce595242)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43a83d) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc8250)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb215c2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdcdb2362)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea394718c5)) (.fork (leaf 0x10f18d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbf57723a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf75e725a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e88c)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2744681d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b736c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439833) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744a815) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd159b244)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb155b2b4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c22844f891) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea5cd252)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10f1ab) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x120890)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c1380)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x114a27)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd8daa248)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce394718c3)) (.fork (leaf 0x1962ac45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb956b236)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15629c51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf1ddc256)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1b43582d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x5a034)) (.fork (leaf 0x1d22c454889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e42c839) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3545a895)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12789e)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39833) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1422741081d)) (.fork (leaf 0x1622b454831) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd55a3246)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5563234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee5d5254)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcd593242)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10e1dd)) (.fork (leaf 0x1021f43d875) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c678cb)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe75c7250)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b23544c859)) (.fork (leaf 0x10c175) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2844e895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11d80a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf5de4258)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 19 7 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x4e01c)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x11161b434))) (.fork (.fork (leaf 0x101147) (leaf 0x17a2b44e88d)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe05b9370)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61dc39833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x123816)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x112a23)) (.fork (leaf 0x1422744c821) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12a8a4)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xcb58f240)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc5d8b3)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xe65c5250)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2d459833) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdb5af24a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbc5712e0)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x110a1f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf3de0258)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c63867)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc758730c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da394568a5)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe35bf24e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc29833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10ca17) (leaf 0xde19c17827)) (.fork (leaf 0x1622b448831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10f1ed)) (.fork (leaf 0x16e27c4b817) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x124818)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11b806)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1141a1) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12b8a6)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61d439833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b45582d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcf597242)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d239c728e3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x129822)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12681c)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc05792f0)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf85e925a)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x211c50d427387aa109420142098a66082210ec21d143109c64e081cb04df24dc559893a84db17d42f7426b811602742d6412b9c6a04ac71b42679432092411542659b260dbc6ca42638612119a130cd6b1afd097e6e681291b9d094672b825084bb0f54230425994fa11a2129ca1913ca1c52116c22d1cc109461168e5e8487250c4a08a28847f27844de875113fd08ee49a8ac3127108de2fd811a846b279444f421981420862119ca1508520782116ce5b02623972115ca1903d2082a0dfc1bf1429089e464889c8447028c069811a84371cdc50b421981e2046a107c21f1431071e0e38a1a841b072c0b3420b84362862104c81f0d0614c2103c81d021d0816098849884070aa4151810c83ff28540bc842502ad070e15981c283e707c40f481ef03e604344e586c90002181c08741f786da0da408941e392ca07860dc8a1483bf00244ef8963137a27fa0eec7310e7228a20edc7dd15661f820ecca1d13262af44c741cb91e623d408741c99176230c51441c590b607120e3c1ab1086071642f811a83870ab4086408181021a4a0e0c48508c106ce3bd8945121906c623081ad863a0c6c08641ab943620fc0788842835311cc34941a786260c4408641a58ff6227a0d1c2ed05de044a0d0ce7d1d1905660ac8ce2833f0564670419d82b2337a0cdc15919b906660ac8cda826f04dc5fb4197826e2fd20cac13717e5064e09b8bf0832304dc5f7413b82762fa20c7c13b17cd063609d8be4831704ec5f1418982762f8209fc13f1795061e09f8bc8830b04fc5e34183827e2f120c0c13f178505fe0058bba82a7054c5b4417b82a62d9a0bbc15316c905d60a98b62828305045a44147828e2ce20b8c147166d05360a68b2a827b05345944139963604e409e8b0c82db04e4584416991362adc44f4167937e1e5c49941659026230444c416393ca1c6a0b0c5c50b8e28a20afc11f0a7a2024298415b99ea1e6467b415999ae000466c4157836e28520aaca0b0c1205ea0a7c07f00f105165a08b430287151c50b413f977e04845e0413b97ba18245ef413797d604945f6413597562ea45bf8a5680172db4005815102a62e9409a8b5916d22de4005815302822e9409a8ba7171a2e3c5bf8b7516ce05545ab4135972a2d3c5258b508017055c0ac815316d605445ae814f169a051c59f8145026e04ec09f8143026a002c7458e89159d002e0058adc826b04d4575414382862bd209fc13f160504ee09d8b12826f04dc5914145828a2cc20accb6d16f9055e0a9815102822e445c98b7f16da2de45b48b5b02ab2d245a08a47168504e609c8af7023a2be209cc13915f5054e5af812316c105460a0814f169505060a88153028204f409c8b1d163e2c5c5858b0d160e2bec0308af882a705345964151828e2cea0a7c14f029a0514597414f828e2cf20a6cb2500062c9a0a3cb33023e2cd20a2c13702822c8209bc13b026e2c4209dc13f02762c0209fc143027e2bca0a1c143028a3a247438acc828b002c56d4143826a2ba20a0c137027a2c3a09bc13b026e2bfa09dc13f02762bc209fc13f02823a1c7428aca8283002c56c413f826a2b9a09ec13702722bf209bc13b026e2bba09dc13b027a3a147418ac8827b002c56b413b826a2b9209cc13715da04e409d8e811cfe2b1209dc00b15a504e609a8ae0826f04dc09c8e831d022b1a09cc00b15a904de571813594162b7a005ca0715a100260048a8d001504ce0048a8b001504c60048a89001504ae0048a87001504a60048a810015001e0048a6b001500160028a39000d04960028a37000d048e0028a35000d000e0028a33000d00060008a31000504860008a2f0005047e0008a2d000504760008a2b0005046e5068a091449044e5058a071445043e5048a0d144104365038a0b143d042e0058a03001104260058a010011041e4fd800a820b2754005410393a6002a080c96b001503fe4b4800a81fb238400540fb91b2002a07cc7a7000d03de3d2800681e71e8c00340f18f42001a077c79f000d03b63ce800681d71db400140e98ed2000a072c7670005038e3b2800281c31d7400540df8c32001a06ec617000d036e30a800681b3184c00340d38c22001a068c60f000d033e3068006819b17b400140ab8bd2000a054c5e70005029e2f18002814b15c400340a38ade001a050c56d000d027e2b58006813b15a4003409b8ace001a04cc565000d02362b180068117158400340898a5e000a043c52b00050216294800280fb149c001407b8a46001a03bc521000d01d628f800680e7147400340718a36001a037c519000d01b628b800680d7145400340698a26001a033c511000d0196271800280c7137c001406189ba000a02fc00709b6001202ec00709b2001202dc00709ae001202cc00709aa001202bc00709a6001202ac00709a20012029c003099e0002026c003099a0002023c00309960002022c0030992000201fc003098e000201ec003098a000201dc3c9001100e61328008806f0984004403583060012019c0a5000900be04d8004805301dc000402780de0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xde2095ce1f025510d670e812a8623386c18843279c320c420cfce17033d06766df819c833736f40cd425f9b76097c1938dc684bf097c6e9435d9a6a0cae0ad8d20832b33cc0ca419399e2064a0c6ccef03190ca6675818a82b70664194832b19d2056c67c432b8656341a194c3291a29056665c8158830732dc0c14175996a05d2196ccb102e106662198199065a32bc1ae8cbe865b0cb46664433993210c6641842d98da10ae62c8423988e107e618832f983a06460c08c0883132ebc0a24181864a0cbc0c8818917a22eb40c0432f97f22fea192cb9903432dbc5c1413d960e04f20bdcb050279054e0d0815302f639ca0a9c1531cf506860d0832502f639c2192c1531cf104ae0958e33064a38a2095c12b1c790c461888e31064a389a188c12b1c75067e0cf8e2f064a38920cfc12b1c7106760ce83271b95067612f8dd68337066c1938dc88337097c6ea4195832a066c0ad8d0083370cac6874195865234720c9c193032a056c67f4195865634320c9c3291a3506360c6819302b633f20c9c32b1a1506361948d188317062c0c6815b19f506361958d0883170ca468b415982b2062c1ae8cc683170cb466a4183833e060c1ae8cc483070cb46694175833a05d41ae8cc282eb0cb46684171833605c41ae8cc082e30cb4667416d82da06540a68bd5031905b65fc8bfe828b05140c9818b03062f4a0a2cbf917f904f60ba8311028a05c409e816d065d10763008a16883338ac4b28e2c85ef36dc6da82f71b6a0e9c6db42f7915a286a179c6d70db61b7436c82f30f1a046c28187dd05c60bda0d8ca1d090a06c20aec12102e6057220bc0010f561e4c3b94413823e14dc298440f8d461a7c499440d823e02b4048807885af047416b426d824209b214cc11f012a01e214bc94112860a6414b4409823e01fc1858078847f047c2984009801208fa18fca1d063e0702200c67302bd0ff61b28a4906bd0fee2c68a950b250fe650b869b152e1a621faca1d08d50fce2348a1c87e3118450e43ef88d628721f5c697142d0f9e34a8a1687cb1a6c50b43e3800e1d8a1eec65114250cf619e8a1a87b700043b941318262275a1e9c0050f5104ce09984bc87a31c5450c43cf8e2228621e6c8411435077e46381de84eb000413a43cb800614921e4c12911c50f1e090815c86770cec50d433f867e286a1a0c34114350d161a28a1a878704a41e943438686286a1d9c1250c350ebe08f80788057047401541bb83762852150c00505410eb609085ee84d3001c13443ab8c9a284a1d1c64714250e863278a12873b1924509439b931e28721cac99314390e3e00489fe871b262c50e438b8d26285a1c4c99114390e1e4c68a1c870b118c50e42218442286210fc21f14310e0e08f853087031c6450c42bb8e2628620c2c70f143105de00484c2829b06140a68bb317522eac2de414d82ee0aec0bb8b6d029a2e1c5b78175062205140b8813d065e05b45828a3f160d0aee5bf8b8516da0532143cd93050e365215bc8ab02d1031615b82bb0219030606280c102190dfe39185450b1d0cbe1978b1886470c8c72843798646393a0bbc177174105160a28b4486230c445a94377942e1b6c34b42f19a8e0bc46a4437398fe1b7c6404371942e1b642fc869a86bb32f43ab8cba86b7323463f8a6719010d662af80950d910d2e16f8a3d05b50d262128338837b06f450a4347933e266c5144339881629cc201433790ba2164514433583e207bc08643338aba169a198c38110c2286a0bfc11d09d1054650b869b15421a5a0a0c5f70d2504fe4048805021d04ee1b58367144d04de44e8ab91131002e1988333026e04ec0a38bdb027e002c5b6814116ea05fc09a8b88801705fc09a8151171a2e8c0058bbc86672fe46014331982a30120c3cbf91801051e0c3833102ee2e8c0a38151171d0cc65dc8177173e2e545db8bab14b22ea20bbc14717162db40a6c13916e1051e09c814116ed04e60bb83310666051c0a6832f02710cce0a28b4686630c445aa432f962a141c58b432d9992001c665432b9a06001468243299a221ebc68943279b82234c6e14325942638844ad8e22864739341608e4a82f739b40998e6e82a739d40048e7682a305045bd8153062205445ac414182f60c8c0a2814086470c445ab4321840e043c3d588988633285c4d183158bfe1a4a188cb4f0abe2d42181cd411aaa355c6a38d491a7629e469941b994360c1c13c8344836f13bc2c54035942a06dc01a81b88603046c0918112844f1eb411342fb858225dc23542f78fe228a2179c7d90fc6140c171811b0fd228a2177c7e30fba03b4281811a85c71f9c17142eb8a7e1a72174c2c105cf1a6450b42e58bfe1a62171c7ed02350b8607c80ef12190b5e27784e8859f243c558891085971a4450b42c985fe0bd408942c788ce2872162c64b14250b0e4ee8a28858326d450b42bf8b56023415ec5b702350ad62088415144d0a8e05a80b902190a7e1f083df02190a7650d884315622112046c5ab011a169a14dc83f14350a662e885d314510a5e4a389431282251408d85cb0b9a28a214ace051292381a149c8bd118e28a2148c9e5103e2262147c8f108050a3632e865914510a2e32d86611451081e40f820685131b8c3708a28850f21b4434811a850b29740dd428398663122138c60704e109fe54885b084ef)) (q (ReplayFast.packedGroup 6 0xa9c20342d585aa29cc16e433b94360cec53d833c8073232444c4037807200dc0f043cd824a046a13bca1b04ee0f3220cc41909c10bde17b846a833f10640cf425f85ee097a0bdc17b08790ca627a8328831b13d40c6419389ea064a0adc4f5089905360bd814c828f05ec0a3413d82f613d409e815a864705ec09e832285eb05ec09e82f482e304f40bd84f502e2358a0c0c17b027a06020c4c17b027a062209ac17b027a04d20c8c17b027a064463a418f8016063a21ac419086904ae20c812a8873106421c431188320c42193c419064d11ce2b1847288db158c236419b85ee066a0cec2f71b6606722ccc5631bbd165e2b18de08b131bbc376811a8b0f285c33385818db605422bfc11b09261e3449c42c592ca100a158ca1307ba2a7c16242719a8e09c46a4429b91560a6a155c2ab056204322beca1d0cfe270c1c64573975616f45d4457189262394137456f91ca124c488456d94320924110456b942613bc39b839c8ad304f40bd8c1b0301159e3658aa70d91159613787970486258c49945098cde285a005c17b180a142400545639bb223ac6ed417b979a10745e7413d942604f4279817a8a1305340a343a98aae0e0a118c2310a120e2a1cfc39f0752289a1d8c3b1072114b6296893a8ac301ac03a85a88ab301842d345558b5a01a42d34551952616322a5c5b90b7628a22a4c5b50aa216c214dc545053509de54a82768a8f14cc5498498857f046c28182be8a6f16d42a885ac808700b4021802a847f155c11f4499942e1b6424c4533942e1b642fe82e68a631cfc10740d38716034c1f543a7874e22cc50d452f8f26043a296c0ed126504e636f81388a5717042df8a288a53270425945279432092410541d7985a075c61745258c121b42291cc7f0dca3202290cc1b0315147e50b86db0a8604e228eca170e621b5c1fc41459b0e366209cca1707ce2a741f54135827204d40a245098a12285a28dcd271a7514666168657185d0b5e28282d686fb364c1be8d948a2f284c2fc8657074114566f48df88a27315c62f4511849a083a0f3cc7f0dce32020f2c1e503ce0432287c8fd0715143606780df047513f650b86d909f9142e1178229144d13ee36b84fa89671b6425945098bfe284a27fca1304620b9450b44fd942e08c417385f91425036606c82e689f71b7451444f99b16367227bcd9d1b5913d6672827d19cd13ae08f810c89d32864126820a89cf01bc03385a88457092c1154071873a01c41d044e59bda138e6fe8e0c86630cc408944e1886a0c9c116843702da09440a944df8bfe0e8a26ec6db0235136e62f8c7289b3197c1d144d7884a100a26ac6db0aaa1b3a269c5390705134606f80d10da1133e2da85530b5913362ac83828997151439b858a899328641148241043d131e2148402898b01dc039858c813f0e2c04f82e6898716d429f858e8983284c2ff895b122102ee0fa81f902ad02de05b80bb021912fe39084a30e3512f64b2840684fb1df413e8a1a8977229c45782428973259421487d8896f1de420b44b59222124c0378075074512ce30286d08963157c04985a6895f259420344ad8ef624220a5c8eb080905260a58149144d06160c28aa507a112ae2a885b50b6512a63ba878507b5129e1dc80b30721129604685ab00ee124a139c2731429128e30f861d021d11fe060847e8943026405185ac84db1874136449f8a8216d42c7449d915615042da87290b1d126e2fe811a81e72444079890a893317f41f3449791ce23a408744958aa21b6c246c6d315461b3a0e9c8e7091907360e681d303ed05760f2815c89272514248c9470235123e47583d513460e1a142ca15050a0782246c777082d122e13c82748913287424283f1090f07b40f5810c82e705cc1e34483818e11fe1dc839088f700c4015443391da23bc08744318cda285a216c8ad074e286a215cd9d1b3e09946c38d6f1aed108e6b98d88883f35cc6c2435d9a9a358a197cd231a6d0cb66918d3c86530cb4194432b990a326a192cc8519410c8e0c88c6e8603316c63742ff98b631d20c0c181189106666058c248317302c60f417182b60d746a7415b82b60cac69c415b82b605c40c5819919d9056e0ad8d2482e30bfc0b8843319650bfe17f843119390bfe17a842d190d0bd60c8842b18e106460c8842318b906460c0841f189506060c0832f186906060c081911841053e08f8013034e053a0c0c1890302303203cc11f016a01fc0f3807884e30bfc3f587f505ea0c02023c047007e09c2104c11f0a9a082211ec8d50f0506864f68780830f12cc11e41398272061a0a2c139173605141928bb0831304e40c481a1173904ae0958322887304ac21c4435886a10e223bce031c2111d67008e1088e7378c6f9446d9bc637c2235cdb1033911a66c78da288cf36446d044659b1e3682231cd6b1b0111866b68d7e88af350c6ac44559a8a3562229cd431ab511466a28d5a889b06546974159994e0562224cca902b1110663e8c90887f31ec648419798fa324a0c7cc5118cd002e0058c40830f2e6c0c44139830e04e45b9418796de2e1a0a9ce6302a505b67318e68828f051c614400b828e002c615414d82da303a0a3c43f030e065c0c7814d028e2f6221fc16d182510f60b68c1082a7399c0a9422d9cb208b2191ce49064510e6723832286f339141bc44379c86) (ReplayFast.packedGroup 6 0x14dc15f470780b20afa29dc05700b61c3a11fc53b047d0cae02b805b0bfa15ba13bc77b0655071e13b81c681db03b4383470f892624f4137878d0c0a046a091c60504dd0106091811a805b00b402047078fbe2a443f146fb8cd608fa14dc77705351ba63f5811a8cc71b6c36c84fb0fd2046a230c6ab0d4e24ca21bc43704a10d6e331835b08c10566331835b02b115a63748b6d0ad110661ad841886bb198c1ae44638cc6118a130c66304c10c8e5b686e906450bd65b686e905e906065b686e9030104d65b6813485071ba414141918dd22db40c8418f8dd2063a005c6e900163144634422d86b608b2128c35b04a11be63318d668def1ba462746f58dd23132379c6631ad109fe13f85ac8de32334377c5050fb10106020802a89bb28741f78a630709088e0d5822282e31b6426e40cf819e037c49c413d8dd2198c5b6813d06ba0fac0b843d787ae0ce42128a148ddb1ba45b68c0503011bae1808325864a05d21c3ca1d13460e1a1dec3bd02ed0f662ab86e287af0f641eb82a287d717bc699435b9ca6273472a41cf98f20d6a0e6c1cd039e04ea06cc0df01b1088e1c5822307d51ba6621850918891b9e2d5857b02fd1b962e48dfc8dc71eac3d6810e8dc3017402c849286572514489432986560ca2279c4f3142501e604a830b00f11b564a285a08d9b1eb42ee46cb8836101a1edc10f0bba0f6a0c4cb6d0311098e24282628d83166469f46bd8ce219cc0874189831215ca35dc55d10ad1ae630b83b509c91ad650984f305611ace49c8ab512750b266a382c91a911a960ba8c89193d19966a383cd1a91192e37083b281a70ddc0694183867a00cc1a241758cca05d20acc665032e31e40ac8c8d02b6328c22b818304c216642328d3f05ee355423a8d690c961062194c66506511a6e33281828893199422446998cca056209ec665027905c633281708d2f26642a54695851a0e8a348c507009e23243ee468f88e6176a186c30d1016286a0fec1fd03f6055a272c393060a0e42230cd271a820c0c2288d6908c235ec2328d8b05ee367423a861b09ca10621c6ca1d13ca204c1c6468b8e461c6a289cc8d06b60dcc2894527943215b452885268d1330b432f8c2e8d0f351c3fa8d488d0b106c48440dd80e203741d0468392662afc49a454182860f9a0e3ca1b0a82071a13bca1b10b609da33cc9e50b3d19de33b8679021d1a0650a824903fd19be50989b30c1d1996656863d1955051e0a38c1b1845198e6af8d5d061a202c50d4661942e268c1c5465b9212194655f890a895b26cc36d86d9092612b408d464f8a0a043a326ca290dba26ac1f5464b9af638346c58dfd1b3a186c2e44649938e0e3a115c22b1431034e069811a8c8b1d342d642778ef609da321c4f10b1907561eb83d90c2d073e0e781d503ed190627785928883286410e8a530441065e220819718fe320463b8a6718d5165e14f83f089eb268c4854473942e268c04f409d8b1a02742c541039216040c487446d80ee01b42d7425f848628a44d4890c833b067412f418d833a11b20bac1750319051e0a38c3c84bf165c239419584be365c6d54193832613d40ca8d308c7f064c6964599832634aa12fc25f0b31066e6d7819a8c2f032430b463d942e1cfa30ac0570c2918063c48600856f0c5c15b45478a8e285a298c7230a6118e63a485b90b5512de47384b688f70acc23d414f801a053a266c81509990f363f582c90fea0f322ebc5d7143118de33585350a9a0e0a0c2c185143117ce33885f30c3a0eb20e9c80503a518d61608979058d18ce13e8a090efd06660bd81988c631d5c3a6821e8c5722ac44f438993860e221c3c675070d18a650e829f0709189e14f82748c43285c2a287370631186e6d6819a8c33013c01541a5818e069230bc0cb0219185624985fd1219184e2fb83ac8c2325143c789368597285c165838a8c1f285c39d85ff059608c21ddc3bb0721069645581a48c1b02fc061810c85ef0bdc23645f59a3e349a17ec5f505fa289a301c7ab0f5a180a305cd990b3236a412f42bb8e520aea301c67d0cf6043a06ec0dd02350aee15d8aad079d13de6c584f703350bf66a382fd1a91180624b877507b517d66a482f91a8d17be6a38a791a9117b609b8309143517ae0288a1487e728741c28a7f07e5171e2e38a148bd323242d345e7821e179629c866b0ab50b2e55382ca856f0c2450d880b056d178e635837318e632222f0c32709cb165c272429b8536286a2efca170e6e0dc22eec811102a043a2adc8150ab60e0a2edc9a30add176600682b3006217421adcc8f06b631ac63945d78442294410545d3818600aa2e8c10d054600aa291c4ef02fd079e29181e70235173e05f85cc8b1331fc2c48c808b37166c44c42d985b629b416c45cd81260eba2e5c0ad015e04322e4c5971bd9171e21481568b8b29b41a045418a82046a2e1c721071517063cc83fc86bf0d84537835e8b7f286c1a28a45067d168e022803d0b4628622dec74d0d9116a604b83608b4b1c8c2a2858a8b471c8425183ce8b43243454f89128b3f19fc4e089968b3b268c4cb459b8f5a0c820ddca150376290c0de456384fa1ddc19e44e191ca26fc4cb446b9a66354c68f832e8437086c18c444d943a07a40e042bd8b6a0af2097c5ab153216ba096c12d025e289a21eca130bfe256c1ce42dd92b6))) (q (q (ReplayFast.packedGroup 6 0xe6e4d1839a90db286419a860d09d121ae1f0833890d3285c33a8a170bfe1c8423946278c4e0432206c07f0819219e475833890cb1d344b1864890c7218c277832090c72144371881d0e8121862ff89a31221217627d866709190c5618a8a16860f286c18382790685216e20d840490b30b044d184dc83b3287433689c103b1214e0a183408273050c09c8a1690a31b8c01c459d8cea1672425c84b142d13d62ff84f48397072c0878207082d213e4d18433132d212e33a8721063121260a18660908f268c270c81309c10d863a781de81b31d342b34033813e036408d402f806600bc1b04203821a080c30c45c59436171419f477f98be31e42894719942e1cdc38c4191831205ec611876118c206443bf8a1683af383419381d68fe337943f840b3872e02ca422c6730705210e2a5864481f3124c0b085030b55001e43880f910ea001a420c421080d0c9617a8324907f23342a9885683af10e421b815283a330b46178a1503ae074241ec30508fd0e3650e89bf071920ee0fb85be90731e5c46687d8906f285c4d183e6906b0d1c41348338cbe0f2a28bc51703c120963ab88248f371d343cd46858ef61b52258c74d0cfe1a12204c4b1081120c61308464905f096c0bb47cb87c21f2a29ec16f02250c5629e8314905b1c842ff83a08eef17ec4a382ce81bb10a416e882d11d6285c39085ff13661c74485853d0eee128c06e482d854e10a420140dd942e1c742ff89b30a860b3c07980dc8be7181c2f9482b8a8a0c52414c56b021d1a16394871a8713287433f838883a3074408946518ca21a12413c1311451209630481568a43148460243fb9c2a0c9a158c4f107f601d415848238582242a410c47d144d05864a0894302c10ef623e83bc8fa7141c02885a6879f1c8435e83ce8a43066429086f486671d3419947cb8852100a1c8c3b507211a1e62a8c5f0f96285a229c7d3142d079e699845708a6351c6a486871a7e1fac2cc81e71037322434d48198db60baa3d3c76b0f9117f649e8aa31271091e2cc87a6825b015c2fe87c8824f04b45138247024d203e3a682be86b3181c1ac480d8a9616b2405c8e90c0e24ea401cd5508c50c8e19186d186520dcc50b40998d92026436844d18582151a04cc09909a120063f38662894f0abc253452d98be178a268c93b0a5a134408d437b831a361c23a837a8f1723343c547ff8f5e10123fec5570b4d0c961b983248ff313ec173419b9b32066a1ddca190c2e099a059c0b307751fde31f8d3e881b07b420647f387be0f8414f85cb0126053a2e6c1ad0b9919264f188cb0c91030606083ba800f001c51445d98bb2046a3f8c7a108c61e122d4c4850b511fbe16089a107e51fb646488a08fab199c0b883f88fa7151439182ca8f970bfc3bf47c98cce05c434e416d93821c443a6853b057d054e0b681528e231c443b5466b8c0e1b8a334c6690cd61b8a1ecc3d90bd11f0e3d18d8a8ef318343bc47b78f821a0a3dac8c50f151ec62f181748283285c338872302811ea609a818a8f4f34fc3d1cd550ded106618b87a2812302441d7437b883236641bd8e0c8f4b199c34547a389020fc22c4c4130df21a1c1978589065119e647286788e27272c3cb86828de736346ce460193921c4a2ecc045009a1802224c011001e17620c9c44903251a6634c819282b711240ad422d8d32056a0b6c22d02d9118e37984628f431bcc6be46f78de635ea0a3c1470ded1a6e652869a8deb30e437a46b9854a1ae22cbc59714391d8e3b18a1884c7098c50e461580b6185211cc63d04711e063c08a188cfb202433e447b91d211ea37dc5390df519ee33d88e90c0e09b22dec55d0b791e7e14b83c904851cb636286b28e3f1cb438f82428f3b32540ba479b8cce1c6a3c7cc8906491e2e2ae89cb0a6e16b42aa84930d6624f4302878f05791ade35b86a902a11e26032810e8f0b11946c582f71b3a186c3c1cdf51bca0a54271428385060bfa0a2c14503351be66a986f88f031d343b1477f86e632223bec2bd0b211de612682248ee712543b8c4b3023519363268a168edf28642eb821f01720cd2076c78d01da24f23b6c9450f1a24f224dc49b059d1dae02f805900ba15fa3b4c3b5054a0e623b3c9bb0a951ba60f4826288f719a423d45ef9a8e352434386e888d7140c097437b9bfa066c2e440d3942e19ac069806f80de162a1bac6f90bde11aa07cc37506f6289a076c0f901d91d96651869a8ec7199c39183d08ec330dc37a467d8a7a0ea2209cd510df10ff62a6841282c3058424943a98cd60ea20afc66b02bd0bb614083fc85430bb4150423f8cfa08fa3afc605128e17f43aec6d907651d6e1418c6086f30a0c180425186f209423accd291a751d4e6a886f91aed1d166c3860a82eb327c0ba432396fe2e542b9832289c711d42e484e308311d0e2ff891088f7181c30940af809602bc23d4741821e14140bf4399862e0e6405e839086bb0cbc1ae473f862e0e64241473d8ef6245218aca1713660c5239dc8cd0aba16b2399c4f10b6e0fea397c1ab0235129e18b8399094d163e29d858e8e57140c26287da83830c5c0e04727937228a2392c7570bad1c7650b89b30e3317fc165471195461c4238bc8c91141163e38882be80df01bc2c741418a8a26cc0a047159156162a042c085021d1c4e467838e8e23016402e870e857f) (ReplayFast.packedGroup 6 0x1b8c44e403988520b72012c8eb091e133401280391022128c5094039899a00e4054826d142500e63868850804b0e341f083df0c1a133446283d5091e009439188eb042a040423d856507c20f7c30684cd118a0f54304848f004a1c8c10a83a107c20f7c30688c5042a1c1450a858d12ca10a437180390f2e1bc42ee43a1874223ac4b287b48743101c21e857b0b56141c0ab41018c26191c38289dd13c6133c080896501f21aca080c8c5099e101c20d85ad021e10f450984f10bfe124c26083a1121e1acc4d481010eea152c08d85ab0a0e145a323c613099a1c8c34587490ea221442ee85ad12ca1acc25d82268b5b101c21e84ef14250e36475838c8b1b18242c6456587c20f7c30688c50c1208542b2896502ae141c199456587c20f7c30688c50c12159428383328acb0f841ef82a30e46130c46282150f2e159424985c70e5515961ea88eb0bf9123e47580cb01920a7c1c64025804a0f5450e89e51026123a012c02511d6159405f829f071915961ff87af11d6085415788c5054e1594475821507fe231438289dd13c616b430481570a0e0cca2d6c4cf01f209bc35989b912c2152c42a85ac8acb226444e88a7115e163430485650a0614142ee86130e06133c249864704de1acc4dc884d12c220322b2c7970c7220e407f856512c61c9a2c6c1570a0e0cca205ca1b03ee17121a5c4a310c50b7e4b2840a8093073402442db85be0e9c16d84f306961632266c539099919461538a150852100a323c797138a258c49e452598362dfc2b986ec862b285c3908314878f1b8c46087d88107286c041887082bb0b9c20e815d0a4a0f1a046c08d0b5601dc08d46258bfe0e722bec81d103e2864251857c8c4709f424988e512190a3e69d8413051e352230cc7af055e00e20ebcdfd08ee075a30acaa5074517e609a81890b472e540578b7e81ff1f6407f87e08b131b141374567919a0cca12ec48104b9154e464808c8a5b104c3f84387943a23941c3450f92b6194206cc0d90e4a159a06bc5f90eb9035606b80d5067903160628402895f02e4018861888db347c36040418a3201040e8443183d2285c62a852c826708bc09943cb821e1e441ed43b384fa0f6a1a3c9cd1386096219bc8fb0a1d08de50b8c55046d0a260b88a16846f31ac1b986ea82cf050c0a840e18842109c51340a5942e14fc2c3408b9166102c4b28932810b13b4280817e80c7204c46087970f5a018c45082af142a022c28287ad1026230403188a11146279450a8085142613ba042c08514321e5c46084b90672284c20d82af11ca26fc40980bd073610c4052883f0d92083c3f28647142d02164728a171426106c4d185a3065602143be408b880e12e4282406391ca154c4f28a190f5a1e5c46089bf102604742c4806501c208dc3d6855313be27644f2858900c6019450c80e10116230415387bd0f2e285425c824d00a2059c0ab42378fb2259419c8a15073602fc14f8a17134607620d0c8a504e1022e50c8797118226fc40987e503b6259419c8a15049a0144509815703c20e6c30483ed01621844137894712860a5c25d88a705161cd41e585930116046a070c58900ca1eb43cb88c111760a2407d82371176204c4df88c10f2e162403280a50aa627944ec89df0f5a011401f855d025e285431188570b4e11b425c862501ee038408d840703420a9c3ec8961142e0cdc1a386330c290a263f281db054e12ba11bc8bb102626fc46087970b120194052855313b2277c3d68a150972101c15387d90fc2258407d8237153e18bc2ae812f1186215c236816101ee0a2408d423793be1574097846d046d0a2614483b2918726fc409855d025e181442b80f7057908de34b82368c8f18f44d185ff046e01ec32348bb902626fc46087970b120194052855313b2277c20d8a13142e21840b0812e846f124c2d0856f01de08da41fc7570aba169a1cdc4e90a1211741cd8a168b131eb4282817f142613ba2a9c431108e285a147c4130b121fac6a340a18c12171a045c0a10116215a0b3c60908060a3c1f68166814b20fc2a980a50b5d1b264df855d0b4e1d5c1058a1712ca0b14147845d073505e630481790d9122e64e684810c0e09ba45bc141027d22d64e684810d050e7650984a3073922ce21283d508150dfe06e8a1280df286c45587230a8a01bc1bf400992c6234400448b18a72043a1dbc3b702ed208623c8820915b0f4450a875700a2055a1dcc3b909c90c960a3814d180901260248a1485630c9450b41918562284a0c0c181032104b602f812c8fab1f5450b46498ea2192220cc41914391e9605e87ec881b1d343d24259943a09641f8431386261032300c7550c010cc61988d929153007400c81d0914b008c00f81d084470a4c0ed406f80de088a17dc9cd05f5220e394806e90f7285c2ff86770e6e198243cc125050d1a5e4ce86968c87155408d4085883614fc39b84c10bfe12d4321849280fb021424b807d09a6285a1e7c7af10b5033650c84a3079d0216066808490ef017443b478981521e221bec27d06790cc66ca837d066121de15e811b0aa616ba43ac67513460e5229eca171346151a1bbca170a7e0dda142ca1508520924024c285037a012429e48738a7e124a438c36d068121be03f85ce8b4717fc4d180f28afb28644f286750b460f3a1c4ca1d13ca204c1c48ac10af9)) (q (ReplayFast.packedGroup 6 0x360c03681a507c20f7c151861707aa23ac50b8da51a3e1c8c5ca813502f6051c005852118ca065c2928c61039e286c343869b032609946b88df51c82285470a82951bca284c2cc835b019200e411b8113128e251440740c99a6634fc228826108ca0bdc3c1861b1b3a362c37b8d551a8e35243f5823704c60b0440786670a65002650981ad019601b4064829f03aa069410a800911d6270433f874d02da03dc4b0817904de0b7430285ab0b4e203c34b86a70daa03c41ca813113b6152a0d6c1a513ca06b444c889f00da08540d8896511d62a0c0b641b1914e22bc4f286190012101c20d8a130e5206c428385030f8a055c0f0860907da08ec4a182970976124c145874909420f8a0d8c00911d618e425d8861142d06b6509881d103e279425184b0834b030c03680bf053e28744758a17134607620c8c8eb12ca0fa449e417991d618241f6893682e714dc0b4c4930bf9044e1318a1705821d0a017ca1b03ee044c01785c4826f07dc13d82a08203097450e406d942a01b4214833880df286c50b88b700dd02e650e844d14fe0962050c74d07b101b610b806d017202c40808403058a04dc05083d70162239c0b440a1814205cc28287ad097105ce10b813707e60b040878165142502860508945128e203a0b4c74d01ee17f20b2c729142e1af42ff8539071504de080806d07ae0b1405880a2820301b405e80b50f5e04dc080829113ca226419c81c3103a12e4090864e826f01b41eb80b10f5e085c19c896509721414281813700ba203a09bc11b01461c441f984970582155c32285790e32284a080c21707e60b0405e8101061a133a080c7a51132161438584988143287409088e9035a22e41f8406d80da031c050810100da0abc26b41018146259419c40f7928a0402050c06d018e085c50e831707e2273420c83f305821d3419c82af12ca216c2c788b511ce284c394874d142e1c6433385ff0a720b9c24b839d0d4e1562036c06d042e00946c1874d0a6e0ce44b284250142028c3248a1d063e113418482b714362774455823f01f222842fe88e90dc502863a6853716fe06245ca85211b4a38544b28425014602847208a1d16fe06240bd814718ca31ac63b85130016065c699825904ca22d450b8c550c0a317c2f785251a3e178c639823702b61a6c0f380f68143028450d4101928e0afa07bc63f1a4e0c0c69d852c814723940b6406d804a360c10b80a30186085c07b867f13ca0ce44b2842513820d84472893d0d061afc303806d0b3a285a07bca1d07e611340d882c1061205cc50d841d08a5028e08089e50672259421289c106c2239434185fd0c0e250c051848f046a167c2cd88af114e240c47f8209142603dc387410198d636945bf818902f6051c0058e151a66379450e8e4107e60b0408083f30582285c22985ff1425040650d8d7104b209941848481142e31541b986670e46318c21f84d106ee31dc2f78c8d0a42317c2f1869b0326115c130846505ee1e0c30d8d9d1b161bdc6aa8d3f1a3e166207bc4f10d29028e212896513821a0c30388e50bfa0d844f2867f040e01b43d6874709762272050c3f3058204dc4558a17028201bc2d28809027e018419c86e3097101b64f28207103e20743d684b9113a1e24453806c80b30164281808d0fb501b638f871a804b23040368a1b014202c445587fb0a2e009410b81a50e1a1bf40c887ef038d02860368a1b0ff6145c3a6855d118a15540e289cb0f2e215a036c0a1042e00942bd834700da031c10a85670a0e28543a6855d02f210940ab40a180da085c01280a102ca01b2050ca1d0902096203ec729142501b63018217004a0d1c2bd82150e9a15742de8a1500da028446287d280db19cc2bd8603042e00941a3806d0b7a249c49086090e9a157436788e5157e23a44738517042a1cec4668567014601a4282811b021e16b42ad83f310ae0b0407880f7142e1f8c34683cf121101b63398217004a239412c8a1d157e23a447383470af6145c10a80c7017e1b2449085eb124e28544608339020222bc453806d11d2239c37187ad10fe01f2036c4b90fc601b40b4870d0e0a1bf44f18a7f0d66285c03085e682d3230425c8a1d068e22642f68815070a19c43c48a17058203dc3f487230e361d1c3a7869f104d0406474810111ca23a4473816911221b8c3d6807c82d3278c4ee86fd0e0a1c3419c88c1068e12e43f188a100da205c2ee83850ce2018450b82c10fce1a2a080c1010d9a05a2364c71305be29cc16246b3870a285c160868a80fb01f42ad468b887a198c202815d038517ae2f580a08ce700943398965067119ce10b8025068e19cc3cb893c8ce700944a28517142a0ce44b287970e26181c338ca17085223044b287230bca1b8c25c87e300da029408d464780da1f8a301c57b0c0627944238a1682cb00944f281650f5e135c50a461391ca1db2301c217004a287424282588b5b14142ee82dd1015163639180a48af7199c50b45658eea046a28bc0250672259450a84250c0a1c4a268c4d1070904de3858603026d133e1c284cd8582285c3338546891f1ca450943a1942e19d4173438d8cae284a0bbc42f02ed00960128a1685bb141c4b2815684db244c550890e8203227455d889a804b009433a8a1d0ce619c438486ff0e160f841ef86170c1a231408086e31132177428286e68203) (ReplayFast.packedGroup 6 0x82c3ab87730a52140c04681da80670114029804d0f56072c47987930bfa00cc12e88c88067241450b866d13461dd40b88033106e2a4a149ca190c1a0d82110c9c1008a013402981cb040e23cc3c98447088a285c3368775109e276419c89650bfa25044828943052618f422082210eae232402c87728527285c16087ab05d200cc36b829304b9107650a842507aa0ce220cc39310791036216839311410fb650c80b10a210fae40183e9068d0106020837886b71e8c1ad83e987d634ea1f1c2a902190f6e31e872104390f5e2ff89af12b2196a1e7c4930236195c06b417b82f61bd460d816a8797285c1b986a4878b0b044d182c6877b046c249873c8093012450a4035942a0144126803486d33014048404986da0da402443b9980a06621d6c9a1100e167a0f0ca15049a078210ac215143100f601e86e30ddd0eae1f78a17058217fc2e141b78e5206da1cec82d14250e6e2ff850e842b128c10a4395900205c21c2ca170a8a26cc38c43758f5e0a9c460825c86c7251c329864a8123024437a8c1b0f5107160c781c484370c0418f8197056e086a1b0c8eb07350d6e6ab86f68697355c3d043479aae118a198cd550f4105d631f8174865f18fc6a043258b3205d2190c32518c5002e192800a828f051c631431f828e3192180c14700150bfe2b482fe833315a418041898ad231820bdc189033104d60c4817a812304d40cc407d80fa043a006c00d012105b6029816c80b3015c02c4165807a0592158c6e3079506060c082b08627185c3f6430d9056285a10bc21714290c2e43a8a1c8607093441f42a9855212ba140c30b10dd00b606182b3005904663ab855f023216c200ec28100390bd609d835e82c7347c0b142d794261c8431242bb91ca076211dc2af077107160cb81c484371d9434c41c5838a1a620b1ca13064a002c62a8c63032e08b40ad8c970efe058c10d81630576325a10dc2d7143a12c460d823b0c3e287433f8c2f0a321a24317821a84771d84611814d1809086e50b821b10d214e411d42d7894e2e5409a85208577148409a8b9513ca28742534163992e325450b816305ea1c3415b8a150a4217e409a8b9505761eb416b42bb992a325c33d8a1d03d20aec50d8313053e02e217ac2b7143a07a450a8521026a2e54206861d0c3e17e415d8a1b06260a7c05c4163992e285c4f2816285cb04d40bd41638cce1c843a681631192187430f82070df60c8215dc67d115604fc3718716856f31ac1b98024844f089c50942a18f320a8212dc2f50da108364b28425041905de12d83c502ed0a8613e8626852307dc2e0408b8f26022a145c73107c5037e39a83e281a3034406f86d284eb286c184883a84bb191c3ec425991d60ce2063ca170a861c7200bc6670e9a1252009c3750825003e00b800f0026287414f80c6847f104c37c83eb065d08ee08d85ff134610cc07942379382213a11ac9cb0d75089e30a83aa842f0144119421585762862104c5510b210816189829e83cf27344df825883cb106c509873709bd078650a80510b8d075e50b873705c9075622c84430b8902460f28090838f17240eb41c58efe1d92090c255049a04820e0c2c113460fca0dfc42f077906c600488c8835b21e419841a591ca16720c5c309021a0cd4437417588a211541f58d3e82db23243c986e30fb1031621480c482d706240c5412d8e4615144d9812c82bb286464b843102e905066118760826f1ff408741318eca1a6c2188c948243178c3ce4117943604ec2df4115943a0c3c1634113855a09d2088c965080503ae03f83ae803b008c00e813681a7289c4a48204819723ac472844c818f287424381c0813b13ec1f2407d8f0e1dd41ed406d8b7626bc27d402598ee3232004c0090cf6284a004c0250cfe002403680c70e9a1e3429e82be80db009403689a3142d01b601289e5138219fc4728997103e0024075806d142501be14f84c680831a24020406d93ca0d2a014c0550225009601480090f32085c03680b1018602fc314878d0262002410a8025143a00a403680bf01860a7c10b8629142a165c23e878d05821e6403e88ab143601bc2388a170e46199c1bb811b00060454088811706c607dc0e680d280fb0024014806d0162031c50e80c3017e0a7c10b8a150b2e273431482c10f2604840a081210f1a01f409087930f1a1c2c38286fd11220ce40658429021e05743c6850100c20274299811a82bb076c2628a1702e2057203ec89d0dc601f4065414191421eb43718165142504c63068a1d053e070c313848b143609f40e182c1080a284c394850f0bf61ccc24e811a81a705ac0df40cb810e034a064c5450b2901b6014806d0012085c3c68ab3019623ac06440cb80121e34014821700de203a064c74d101e163c4e684cd058d01be2688667142d00a650e800900520c5c1848a1b061a22ac44f88a10e161c343c687c10f5a032450d8a1d042e02c4061829f0fde01ba064c80f014218142f888e9075901b650a8a1d084a0f5419c400980da002450e83e107be185c06488ab026201b40048a1d07c20f7c15180c91156069438286fd093e044c03688eb034a002450e83d501921bf438289e313ba1c2c386814102e6258406581d30dc6043c3a085050c7204bc2dd85750c9904c63158227028204fa089c0570e0d032e404823e8193002450e8025042e)))) (q (q (q (ReplayFast.packedGroup 6 0xadc3c6811f0a7217940b2815b02a20cdc0d48d83135e0bec0e08457071e07bc130839508ca0f4c3f18c0505ee0dbc3c1861b1b3a362c1ad8131093a05ec0868b7f074a06e204cc089034a0194067874d1382279433388e5013202a4103859c81d3081c4d186788113033c1b98c6b034a002c21f8a1b04ca1d3439186671ae2347c4b2896312c21f443dd87d70f8a21ac12c83391a9234cc1ef8089192a094c1168e4108ae098450985ff042603a427542139ae21eec6a487d71a66347c067837318d60694005843f12c625843e887c501123254116845704c2199c3a6872304a639044b28de51c2a09640328a1b04ca369430e8c5503960c8415b8765048e119c17b87830c3636746c58d83139601f43b840e99bca38544b2874d1b4a347c15986cb180a116c0a6849d1b060c7c23282b705ee1d943c1824709ed02263a6870d113a226445788a71426217404484fb12ca096433387230bfe128c074825f039605442498577121e18bc14541a58a06033c50d8455019e1d34333872307021c6c4ee89e312ca21ac19c8a130a0e1c8c3e880090616047c3a686670e36286c06b8a1b0bfe0f7c3e8896108f60c243338723053212f415981c3066a084c37081a5139a26ec1e281d70e321aac0a185cf1085069647587cd0f761f444b0866714361c8c0bc826f05ba0934282810f0eea06941e982c113520dbc42185c50d4e050c1f2445594261106464874d0cce1c8c38d89e5061211ec2ff83ad13ba278c2298339039610a408d878d088214e41d58151116a0e5435387e31122134a220c74d0cce1c8c1c0871b08f627744f186e30cce1c8c19c81cb0852046c3c687e308820e5403081d7087a070420281ef03e2070a229c72311d61c44052811a875b0c243338723096614cc17d88eb0a0a123a185c1c3053e12f4229802a853317fc475847b0e46256c1b082130dc21152109c0a50235035e1848667096618144a386d9139a035c1c681d703c6084c31a40cf8cce140c391874d053201941d680cf03d2094c5098a1b090a0c242ff861d061623ac24740cf819e286c14c80650932284a24ec0910b4605ea24cc4850612187410383f111d61262067c3ad0e461d3450d829900ca12141848a130bfe187406781e904a60c2c475848f8e461c4403581710f2622c41f240cf943617fc391848506120f1406785ff109621a429c85db094600e401940cf86160e2c4758539019e1e4c25143ad8532286c1d6896504b2019424283090a0e284c2ff861d040e02ec24744998bfe123e39182c7078a06a404f85390926128c074890c875b1f143e8896112c6259424283090a0e226445089dd114e284c05d84fb07590a66281848f0cce121450d83090e9a1c8c1c0871b053207a44f2888b12ca0b1c1f8800910d623ac24485ff1425123e281848f0cce0a662428a1b06121d3439183810e3607a44f282c707e218d414c88c900110a663918a1301b70f844758a1b0612141c2ff81d70352027c0a1829903860a7c01586b501b61aa42bf448f94361d3439187d10f8a22644f286670a060c244b2886b0fa212141c081e90012032c16384890bfe284a244c309090a0f140d48463028612f414c81c2840b02bc10240cf8c3a1c8c16383c50352075c04f8539019e128c37185d888c7027c23144878cea2794423448186e6206a231c4930981116e50985f30cce272c2f284b309aa0d8408d849308ab1dd41364107820e1c9a229c4f308790fd6175811a86fb09b4160837c86b71ecc1fa42478f761f5c12340c187260a9406041a19a3e0682147cd2706b506860d0828f0a320de20d0cd1f1a760a3c20981a106f1114603e811a85071d6c14143619426128c414406980d20d82035c1cb02d1019e035806707450d6e197835a8883125c052816886171c8c42c83ab013e14e4249849706721104159830a888321642608404869b0d340dc44338fae1f3c21488670bf910c61578393090510be36186bf0d05107662a8c5e87ff268c2be867886930f541a440c980d2019c06443f58f8e091e6a48d33048d0eb61e281d6874f1ecc3dc889c86ef287424083d507dd0d86033859286170ab41ff848884a32874472830a833f094470a819e868b1a7c35181710f1a1a0a19fc8a707910c660cc83291a3e0d740d0813c862723941d642bf900e265a0e3cd8b08ce367417b861b038d0a4e3c9825c851b0d142df833f02860e9c391858a846f11e423783f484430ae43e540c98e4603220e5c58d142d0696473890c820b34a4196408b86ee1c3a022ca17134611cc173850d023500ce022804d00a6081c11b8a13142a014c022804d039600cc0d281d3020a286450d830912fa26144bc81e90ada18f413388f30632075c0a182210d52022a11bca170cda08da110c7ab00a601141038001088a0f842b1842d062504164ef89d9130a25e40298045009a072c3ba8033142a069450c81e90ada18f412485d711e6284c20d8a170632075c260832b0a7e041414b811b09e208240f288a7051906960298045040e279450b89c1034900ce0228053040e270401989e5034a285a019c1d3083a014c0228207009a072c3ba8a15143208844e0827d0f56000450b866d109e27644ef803312ca258419c886b08ba116c464829306c2285c3368a1b13820c4c20683450a7a0afc453836f0e9613ec25d883486c3) (ReplayFast.packedGroup 6 0x223c0368001026d02963a6867b013204da020c0410651026e1e0882e812b26cc13b8493093501260248a1d13ca052a024ca1302be0c241328c950092284c3c082951bca38544f28e4116fe04d4180812d063e34cc3918d8306e6199c04a809b0cf6199c18489dd13c61c8c44a888f112e22241c981db098a0e5405281430a8a14e40eb82c1067a12dc04440a58bfe1c8c1f240959b4a02540a185450a7e35c468f8c5518be00640ac83491be9025633383730612099414a85ff1bca39045bf813506020c7c6998723192a360c0d48d1f06ee37d404a8d7118aa02942ef8c5f0bde05620afca1b0a8a048639188ab03a6007e18681b70d79006600c86650bde007c29982c10815032619286c104c2057a04ac67b0cce17fc39188ab0b4a26cc0e98883036e1a7408784ad080218ec0644089821e128c291405f8c0a0d8a027cd8302b20abc6d240499426012450e89e50afa0e1a024cb7f1836284c33d878101363014214886b054e0ffc72086670bfe385406e8a1b061235c409a8301025a0c7c0cb8723192a00e419c8349080e23ac1ef841508221d341c0861f083a073c3b281931a3e0c941308049009e35c450d841902423694044404f80be12140dc40499ae22dfc09a8c1b025a0c7c0e78301032e1d940c98d1f064a098420a83df11d6026c50d8309085206fc02481bf054e0c241df8419042e36940e6813f0b5207d2024c05f090a01241af8095009e07f2044c28f027d013e027829e80bf152450d82651b0635c45bf8135025a0c7c0e78301032e1d940c98d1f064a09842328df505e20a546f28c6b0f62349c1478d8b027e017c6d28413111e0e4c1968029026e0c8c0448c2c83eb1ec414741c7935226bc51441b9848a095c0fd82f48347360c0d141ab876a0a9427241a38856068c6c541a59b0611a42328d8b04ca35bc14741a386620fa41a54191975617545d4408f82ea060c13081c680bf360c6bb842b06f50176047836d06bd008e3d18c7310361b02009cd291a76004a010c02300420b2202bc05500ae17ba00dc05d00be17ba00cc01900360b220c1cd1f051d057e3d1813e829728744e08250827f37946c182650f0904b6602817a824b19f40e9810e822b0dcc635875b18e61e3c62a83788203286c1d285090cca17bc04186d905820b9a074c27504f60742037c1f100dd0116309804481bf19ec07440db8a9e14d442240d784d60f9a067c61b1c82138a056c71102e21d343338017091a05a42ab852e81030a7c1f080ad01021732064c6670e4217fc1c086a10d3902ee3cb8374816f286c13283091ae2390408087830c3614cc04f8d9d0bde1f0a059c0af0fe5011e023840481530ae405940a78692003a04dc349001d02661a4800e80db0e5c05b82b90721019611f8d7680c305c41fa40478322101a007c00f1436151445580c9008e057c404854d025a26cc3974047801e286c45580c90a8a01843a6872303a6284c50d89b30cce17fc25f87c9112a06aa007c5030e9a01840238a1d0cce284c2ff800f00ca02641578393061e25944b189610fa20444365886b04b20f7c23f80f70aae2444246806d04fd0266026809911d6194454888650df6155c449848d05e626bc0b240998e2205c4246855680cb140c0308047143a284c3a686670bfe19ec391809900ca128c24b848f00020abc1c9830f12ca1f44365886b08fe03dc488890f05821dd42b181710286054204cc061008e2874509874d0cce003c39182af0a0e1c6c1c08441058a12f406b8298801f011c50e80610cce284c2ff8723061e003c29c81a909ba098c47581f503f2054435b850305ba1dac0b8400f8a0601840238a1d0e9a199c50985ff0e460abc1878507090a003c03284a3092e1e4c0358965097a02ec04c846307a207a41e2400f8cce1d34391800f0e35026650e830f0c6a118a044c4930982243c160827d0eea060c08d8125071a068c0f284f305a9003e0238061143a0c5c0078485111e1d34391838103d2002422680cb022a10c431a8029142617fc186848901b5011e33a874d0e46094c4f2871b00ca01844e088e50626167450d888d040e0024023823b01ed01860308a1d13ca270412840619192022445580c90a8a1c8c0308065136604b404d81d313661ebc3e287c10132202431b81690236052c3bd839b1425026e4508809027e125c05381b30f9102663e280650dc61e2424b80a70f4d018645580c90a8a1d34391806111561f144508805101211ec087850480c3199c38d838101320024333824903d208944d981d308f608c438a8061021e04fc0af88a10d8e1b143db409988aa26cc096847b0132224437181ab07fa046a04cc8a1027e1412044c5031192284c0dc874d019e0694032808901321c8c33380a907a2278c4ee8a1b061217fc30e821300ca1efc214843304b22514249829702e214fc175848d1202153404d810f082e22042ca879f0c5a037a109c22d0a72091c47583ab139a12cc10985390cce1c8c08d878d0fc60e540a842478cce1c440b8848d0aad08b62ff8667092e123a109c6db0a9a12320dcc74d034a1c8c33380a907a21eac4488a1309461bea054ca1314360c2404c8de5034a1c3470a8e410112033c1b98c6b001610fc03282650e9a1c8c3338d711b4a347c2ff861d075a114c3288d3318aa072c24783210bde124c08d88e7092e)) (q (ReplayFast.packedGroup 6 0x93450d83090cce00141ef83e111d6112c0f883350166070c08e804b0ba60fdc20a848f09e60b4404d81e3039a0a32059c66703e20cd40e1811d097a123a056c3c5139a09bc387860912ca25840ab854b009616cc08685cd0d4e059a054c493119221942ff87210cce24442d0895912ae14cc17382cb0dba0e5427d82190a960cfa053c3d90c7203dc01485ab0032076c2dd808f015902061ef83e1010102861a885c4811f25840e385ff12220b844ac87670ee5021650e830903d212141e2853305ce1ab435486af0b6609bc4a282bc809f287400288eb1426012450d83090e9a17fc39086670016026401c804f0a9202140f48485078a0b9c25a86ad0b6102165bf81350602284c0028c0502f60c7c0cb800b11d6012468f8573009e2e540c481cf02b606c450d81ab1b4a35c470a83731c8231ac639881b064a098409f828f0f1e31540cc404f9426001450e800b007223ac0248a1b0bfe1c84333824d010a013c04782c10dd2005a047c00b049a17ac0d8842914360c24333800507be0f84475804f09260b04137826d139a09f41e281f1066a080c01684f3051a00d40fb408589e2085c32f8226810302bc0c58335143626cc040404f922203cc4a38060809317fc39089b30d0a22ac2a288830f91001600284250671001600288e5001e27944d18675142617fc39089c101be187c38d886907421a7c137849309da05fc21e87fe800b28741a48a13000a286c06e833912ca074c00785ff0e42199c33d83f9062a1b8c251810f010a1f541a284ad0f1a12fc4ac802513c60e52012c7db156e1f7a002ca1300162874184844d0cf60dcc635866718aa003c7208049009e36942ff8721061a072c6b88c05029a051c0128163074a02cc4738e15067210a4699808f023e14e40b281a90bbe05441d589a9135e070447b80830bde1b5c0f784570386098409f87a3000a028405780a903150016602814d000a13c4113807b014d00160028c1b18450016699811b1a3e001436081d10ec204c2059c0490016284c0278a1d0612199c226816318d60dcc62a8c05029a051c0128721061a35c40e58e411b4a17fc05981c105f607bc0f880c51c2a0ce4699896502021c3c22b868904c2306c09f8c230f461d84098846c8167284c33d800f009217fc39082e70716160c29c833912ca10a43718711003205c40878793052617f420787df08c222f4463894100f621744ac822681530d3424540a78cba088a047c4970dc60062024c08f11ca27944d18a130b3e0122047c08f143615140908a12811f28741a4800b14261c8450e83090cce0c346b8844d03960dcc5bf8135060231540a38197056e31ac132804f1c8236942ff8de51b0637d414a867b180a05ec62f8c731036064c05381c105f607bc0f881c310b6385419c84c7011e259469980a911ce0d8429c83710bde347c06440a982f61c3c60d868902d60452053ca13143a19ec33380a70bfe1c84173838b0a7202cc50e866714261c842ff838b0a720b9c36b867b014e1ebc1538a7300320b7c08784970f26123c05483388167216c32d83610eea038c072817109e2131c113811100f61f7a054c4b90bfa1f7c26288c70975017e4f287210f36187c06f404f9426017c33a804f0c42286a027c2af0016017c1c983050906135c088804e814b232409b405f942617fc0058a1d062e113433380a50ed20abc253839911a61d3443280990cf60b14050812f0b4e1f643ee85570f1a1e4c07e80770ee6023425f89bb0ebe195402f82c2814b0abc26b82af10b6199c50985ff0e4202a4005833912ca284c50e83170cf6003c33385ff08620284464874d0032029401488e7091d02a650d89b3115616942a2869d09e212b2051c11d0a0a1024086404f9192028a024c675103e207425f874c8033187c291400b801627943c0400b943a0d243338a1d013201240548a1b0016006410288eb14261d340278185135e278c46485e90aa603e4363858880db347c28d404f94261c842ff800b143a02a450d82e700920064102874d0d5a02642f44019801628740548a1b14261c840248309090a17fc1f8885903d607b417381c3080a143c13e804f0152286c0058a130bfe1c8450e8309090a0fc40f581ed0386216417387990031013e31380af01321d3435685e880331aa435782c50d05002e02480a914360e9450e8309142619ec3a68667002e0a542ff8df50e4232541c081850132187c4f189dd001602cc5ca82e506d20c7c00c8c9501662e541728a1306d20c7c15b87650cce1d340c287210702187c70a8a1d013202a46b88a1b0cf601240b18e4100da369420e87b102ea098409f8d1f051d006646485e901f20f6468f8137025e155c0ed816d11ce03f403b89650cc6006401882b30d96243c174827d0106049a00cc3391a66385450d83a5143a0c241328d7106e63794720829f00fe3154173801918be0b040278563016d049e1e682d4816f1b2c48740b394261c843338e15143a02a450d830904ca35c400b85ff1bca01240b18e41192a360c2538da5012634cc68f8c5506420adc3b283250d820984232813f05ee1e8c08080b701660702049c0af14360c2421482a700a20efc3e58651080e0f7c059829f082a10442e5844b088601fc04981770b8a0dac1b381268153284c33d874d0cce1c841c0861f024901b618480a90442) (ReplayFast.packedGroup 6 0x1e643cb8364810f286c1848a190992048410f405f94360c2450c82a30ede1324090404d943207c40f781c3080a105419c84270842286c01f83a50612379460283491bea385421d8131066a0a8c3b7849d0992142c0ae811702760bf41d882cd0b8a3694073802b816e0d541e140118012286446481f103de17fc0e185090692004447289c1088e117422f89a30672216c20282c50842109c32d841504fa010c28f805e8023002450c88c903e207bc2ff81c3002219f44d9802b11d62afc474849710b60b14484804d007a09f418d812c8057002450c81f103de004428489b30a3e23242ff81c30366021c4ab895b10b625641ef829f05461dbc0188449015e00ac27f84fd0a0e0b8c36e8171020e01dc2d54087919217fc00480950a06076c03d807700e60e8c31e83ed025d010e50c8a1b022e16fc1d282290992073419d80d501b9004608e8009143223240f881ef0bfe070c284810114360c2400888eb11d20fbc19c885b058a00fc16084710842109c32d827d00861e643c68113054603fc26480eb0aae021408a404391ce23242ff8a1904ba1f8c01e80ef092e18cc0b88557047a0f9c173848d024e27c404387390eaa02f44f588988023002450c81f103de070c0088009192e04040888a1918aa051c15b876518d60dcc0528193015a35c41308a1b0612099408e8d1f1a6607c40f782951bca30140e183491bea38541ef8443053e0a8c3b780e9089202bc021849d099208bc2838b9502ba349c0c18467027220e46c180c51b4a306c04e401190b6286c1d28309023a002450c88c903e207bc2ff81c3069204041f78339080a0b1401f82c10842109c485891104fa25044a180fb002200c4224876f05aa04dc34840fb84fa1c442ff8a1903e207bc28483350c4e00043cc863304ba1f8c3ec823d02d202044f8849502521ce43aa80bd020e27ac07d83a68273286c1328d711a3e259425e8c1b08221ea41bc81a1065235dc379818d08ea02640a9808f064e3834372861b0336369421183b706ba045c1668d46826f0be4285411d9a3e002450c88c9192e04040888c55028e0adc3b28c6b06e602940c980ad03e207bc2ff82951bca30140e18509069237d470a89cd089629fc19c885b080a0b142108415026e19f44d9851f00be125c32d811d054200f209bca1903e207bc0e1844b058a10ec23c847d14fe34cc50d8d71074a0984098833505461dbc224849d0992142c283815d05fa0ec441c8da5016d017e29d82cf12160bbc249827d00be01cc03d87990746044c31e876e8263286c13c834d022504b63cc811281ff07bc0f881c3009b07c40f78335023a00c408785d10a0e0132050c0a1058d02a650d82651ae2108c0cd86e51c1a03fc7048df91bd2182c0548da5083e0e641ab8d8281472324051810e824f049c24641298db61254093c4ff0c6104863078143022b286c09d839f068503a650d8309074a020c45488a501d104460a68c0481af30140bd40d181ae0344321410d82520772075c5ff001228642848557010e183c1f3863107da155414440d78db6035a04eca1b04ca35c40048a190ed207a462a81ef03e203ac5ca82e5028e0adc1b98c6b013a325c3b28193015a09842328d33017a0c2410f8c0501221ea40ae818309f2063423a809902a6023c1938e0d0dca066c6c38d7700260ca407a8379114a102a083c74b0eaa28a207fc31101fd040650c81e90a4d03fe04980ce81fb158427383a281f32334282830281ef20541d440ed8016009205bc7f71a4e069469d82f7082611d40d180b681d70aac39f40e38bea0faa005c0730015037e2f2882881bb04e413440b3833602ca067c08f02a503260488c04818b119427c82f7019d02de04c861b02a602ce2f0808e815b347c19240a99b320652053c5c908ed0296180843e813b063c21f409b8602065a04cce410869024e7208438811f390421b408582860e0a015c4bd0d2200aa040c463142d013e167804e807f0c2411b403d807e00f2006c0bf00190136026816c80f30bfc0bd818880bf0974076811a809309842334009809200140a5809911820ccc0048049094e052a024c009111e01240028009094e0e22024c0050712026419940098092284c004800501ba121c0498a1c809f0df44884049800a121c50e88c501320cca004ca13000a121c50e83490011008e28c83188013003c0044017820e05e2005c07b074500262ff8721000a1e5c46085e50cce19ec37180190fc21f6407f85dd12c6228407d8585115e0272002c00500120f5450e89a311d60762004ca1300be28740028a130cf617fc390866700160264475874d0012008c005800507be0f8415185ff0e42026447580dd00720f8c50d8079063a07c414080eb00fe005c2af85b1096a0b0405083c480470204464874d0b560f640ed8077094a03f42f4855710ca17fc39086670b72006409280a5143605b4042808e80131d3450e8005142619ec2ff87210cce002c04c88eb0092286c02788c910ca02140538b7f026a002c50e80051426013c602817b063e23ac0248a1b061210c46d28d33060235c470a83731c8231ac21f8d1f056e056c00480570d12115c60d826102d604fc3ad80228013002c126874d000a287404c88c90956002443288eb1426012450d83090cf617fc390866707be0f8424980a9058226a44d780ad0016))) (q (q (ReplayFast.packedGroup 6 0x19b44e0808a810b360c1328144810707dc176407f84ca1bca02fc9470245016650c860d045501365bf8b950771010e02585d2808316dc235403f82f2055a01dc1470135004e0098d7680630c14218402b80ee164a008cd1f027900261b98040800f284c0048a19000e175c127824100220aa421482a7098e0a7c3658407007623ac05a831d0bfe105410e83db005626cc3bb866f018e0ef40a184b500ce04641d7401180220e12015ca1b074a04ec03f8343068209f441140118012286400385d70eae0404008866d092a14a40ef8241049e093450d8309074a268c015803313820d240188a73055a0acc4b282df10d60a7c151811f029e0d64051403191ca1ebc4e088c90c261c3c281808d03b500ae01d802b07be0f8422282a3043a08bc307813b10a500ae4d188e5143617fc1d2830910b6101443084f5082a25044a1827d0276045c1a1846f0286289c08682ca80230e1469980091432001c2eb824d172a090412783491bea04041b98c6b0222325c50d8d7104ca0c241d28de5052a004401883df07c20a8c62a821d180a051c1178091056e086c62f87650f6202b40c1826108ce00ec09d802b0d96347c0d78c1b036a349c61687a9089206841bc829f1aee0ca403f814f0de60d040c6846f08ea0bf41ae80a88057002450c80110076001c01883df07c20a8c10e822f14360c242ff85d70482093c01582c108de183c32d814304fa0452015c0091432004401d8d71192e044408080070bae09345ca803107be0f846028091043631540a382b70eca02b41308c5f0f620a8c10e822f07b623ac50d8309052a37942ff83a5119234cc120824f0eae0d246fa8e15058e00ac08b8479104219a413e82fd0762347c24a890f1b4a02dc249855d01f900ae11783df07c20a8c50d8309052a3794120824f069237d41638479007e0bf450d83a51a66385428381b503b6101c20882b502760ec417c83411b4a039c68f802a807f112414f807f0142053a01dc411108100c60088a1b000e002450c83090bfe175c120824f07e60ce442d81c1007e11c4210865b04fa04540a187188023286c003800914320c2414a8de5074a09946b88d330bae09345ca8241049e0d246fa81011c2a044464b87af05660abc1568da5002223ac1f0829f0546047c03f8c55043a053c6028147045e157c0508091056e11bc10d8c5f0eca0bf422b87b104c2060c0628d830f2e272c07c835301b20d0c30383b280230abc6d28a730f5e286c003800914320c2414a8de5074a09946b888c91a66175c120824f049a1d5c1a48df5020238540888c9707e60fc419c803f05be11c421081af1836315407082fd027630b40a0814704361dfc62f84570eca1ec41308183018a360c3cb83550fc60be41e181490e75001e0048a1903de07c40e18007055201ba003c009143207c40f785ff0386142408088c9000e1d5c12684950022239422e845f13460ce442d82c5036a13d42b7844904fa189c3cc805880230e146998d1f0012301450c8007049a2e54048815d1a4e34ec64b8101022231540a382b70eca31ac1b980a5032602b436080e30a121d5c24a82951bca0d246fa8e15143635c41328309074a060c2338011088603a404186650826306c6bb87a90de60de40c6832908ea0d7404c84230166054a008ca1b074a0c240048c970202044450c8c55028e0adc3b28c6b06e602940c980ad1a66347c3608c05000e09345ca809102ba038c1088241049e1d5c0f881ef052a37940e183491bea385419c8405007e10840da841501c20bf4224813b07620cd41838da5028602dc2ae80f901ee07ca003c009143223240f881ef0bfe070c284834900221eb401888e51382113c223845d08be268c19c885b080a0b141958421084e218427a8415128209f4021867d0a3a0afc28f8125012a22144ec89df0c0e140c1218161041a1a0c17183c9000e04ba018c3850012286400887ad1a3e325c080811118aa051c15b876518d60dcc0528193015a34cc0f881ef0bfe0a546f28c05038614241a48df51c2a286c6b8826506120e94130803111d623a424b833910b6101401f804d0aae1084213841507de0b0432d827d00be021c08980bd016236945ca809102ba060c0628d83069e177404283428063002450c8a1b074a07c40f781c30062256c42d86cb07be110c210842705461dbc09984c90276075407a40318012325c0808111143231540a382b70eca31ac1b980a5032602b46b8826114360e9418482650022347c4648d3303e207bc2ff82951bca30140e183491bea385404e83df0896110c14f82a30ede03a40418031089202bc24e84c90c7a08bc2838b9502ba349c0c18d3b08ce04e4068827d07ae243c081894100760b346a384131aee1bcc0c684750132054c04783271c1a1b9430d819b1b4a361c44b8d83025e1804295816081a300241ef876f067603d204ec009192e04040888a1918aa051c15b876518d60dcc0528193015a35c41308a1b074a0c241328d1f119234cc0f881ef0bfe0a546f28c05038614241a48df51c2a0ce420282c5007e108421384150e2201341f782c10cb6244413e805f02261e6404380bd016236945ca809102ba060c0628d830aba0d3c0688343081e1502003c0070b8100ee221844b14360c24284840705b21084213813b03aa050c0a886db0dbe0f3406987db0076) (ReplayFast.packedGroup 6 0x1e5c27880290b6e0e8c10480830cb222bc45384bb002e06f2017ca1700061e5c460804311d60f546f28a130bfe00bc2178172805f301450b87371bea000c4608797052a1a24278825d005e0114281872b0b6e009444285af00f61cb460d83dd11fe011c05584e0806300c46d240339a660172013c11f0006230450b89a3090e00cc03180d910261114133810f081a009c2fb833d08e6188a02ec0130eb2015e03f80a301a1011e0108d7100ae34cc5bf817b142e04d462a81470efe05ac1418481000623043cb825d1a3e1b043d18191007602b400e8b950e560604443851b1b4a028c3a9807f01a1011600188c10f2e097403485390dc5010e0f4800311821e5c00e8a1703ce284c39b85ff008a1ebc53982df01761f642838681008602e2022c1e9003a285c50985ff10b60b1420280b9142e1cdc00188c10f2e268c472806301b20204270847304ba2214069404380061e5c50b806301b20112017c06701d900b6033809480430e14509401d94360e145094003942e000c045401b91ca285c33689c10e6e268c2a385ff002a0184249878d0982011a004c8ab015d001600987530042006c0044003942e284c39b8a15000a286406e8309000614240f881ef061a070c00e80430852131c037844b088600b401a802e8087037450b8a15000a286400e80311b4a284c39b80030a120c346b88d8304ca325c5bf813518aa051c602817b038a1dfc3b2815d02ea20c400a81f103de070c18485ff052a37940c180a1069237d4068844708ba27044d188e50cc2216c16284050e1e196c0a18067001609f419d802505a61e640218626803b284c50b8737000614241868d711b0603741328a15000a325c5bf813518aa051c602817b038a1dfc3b2815d02ea20c450c81e906e607c40f781c318d60a546f2809d065202f400e82f10f4602841a484c71bea0f7c22e86b901cd007650b8a15000a286400181e906e6325c6358c0518aa02741948a130e6e14241868d711b0603741328b7f026a051c0bd81c50efe1d940ae8175106207c40f781c30bfe0a546f281830026232405080850082063405383491bea1b9406280c702a6023c22e885b01a9000e50b8a15000a286400e824d017e13a4061829f00060a9c2634003942e28540028a19003a093405f84e901860a7c50980dd070a35c41b980311b4a325c5bf813518aa051c602817b0efe1d9413282951bca1cdc6c180b510620bdc02e8a17142a001450c801d049a02fc27480c3053e070450980dd0e3214fc18484850196025c05c89c10cda075c36f86a906920ce4100857112ca05bc00182911265017663584db0d4a060c050861b014e0d2419c8df512ca1b940688087018a1a240638c1b02a605ac0cf83791c120ca40678514803b285450b80051432325c5bf813518aa051c602817b0efe1d940e280dd04ca284c2ff82951bca1cdc6c18b950ae601e41b983850d4a35c40ba883101520bc415380390692131c3e58df511d60f7c35c8da5013e285c50a8005143202a415384c711d6284c01c80dd061217fc39b8485078a017438c89110a7e252424984b5003a020c142409f98d6027419480bd0f460284068866d134613d4222838b013e09f40a180d3085a0cea054ca17142a001464b8b7f026a31540a38c0502f607143bf8765172a15cc03c83730d4a05d46c180dd04ca284c1c28d71106217fc14a8de50e6e060c46480a1008206341a48df508ea02a450a8a17000a286450980dd06120d246fa88c900820e146b88c9716fe04d462a8147180a05ec3bf8765172a15cc03c83730d4a060c05081c502ea360c1328831052a379424280cb078a1c6429f849301c60abc6d280e081c7285c50a80051432037418480cb090a0f14464804114261c6429f849309820d246fa83851ae2325c5bf813518aa051c602817b0efe1d945ca857300f20dcc3528183014207140ba8d8304ca20c414a8de50e6e038c25e83df07c2021c07440a998d602741948013010a1b9406280c702a6023c33680870a7a268c47280d503ae027c4b189610236256436e84fb072a1b5407888a7015103a61dd80e79b4a0342071c8c9142e28540028a1901ba0c2424283c50196284c2ff87370172216c0198861065603cc15e80e30a7e190443d40e38bfe1cdc2498067025d038606889c10cda09bc35481d68113285c22280891092171206eca13070a286a044c0d9130a26243d68898803f285c39b8a1b011222ac2a2801e81b300cc33b409385ee186c37280a7012501ce02a887680d301a43ed8073005502fe50c81f1017e082a041ca130016019c2788832805f0efc041802e81ab19b44d188190bb5034e2ff8737122212d424984f1041101960828064819f1d14009cd330025024e0628093019d028e13280a281a3186c0ce84750132054c37280c5011d02a608581090151024e7068092818f383409540c59c1a0fea05ecd29065d026670a8098816f200c23340a3868e119a00ac0a3142d003600a800c815b064c05640b58eca071405640b3980a01e2058c5dd11821b8c44c4089943626cc402829a80471b8c04440119a66008c00840af89de132a054c54b117e0f22052c9cb00bd028e29f85808143360c13284f8813b2dfc5ca8573033101362b9804c812b16dc09740918a72164a046c7370bfe1a4a045ca1d13460aea043c8e51346)) (q (ReplayFast.packedGroup 6 0x95450c8a130026000450c8a13001a285412a80030bfe23ac1ef83e107aa003c2f2867b014a1b8c01188110952004408d40138cf6004c28381ff001d004e00185e50dc623043cb84b90671003650c801b14290006000800514310006000800d0a7e000c50d885f11561fec14e4001800a000c0008a13001a005c391853f0026000c2da859309de033402980b08003284c50a8003001a005c00e82a70f960004139800e802f205406d4001801a004c00e801710fa221c01080190001005e0068723098500060668001004900360148a130bfe2854013801d07aa23ac50a805114261c8c00189cb0cce00e4006824d0bd608cc3088016801b285400980030bca272c00e83d511d601442148a130ec608544568757104a1e54119861102f200342484029803a006c50a4027854e131a009c0051432009c0028a190396004a013ca1b06fe2852009c029004e106c00e8a1508520a9c3e58a130bfe001450c89e30e6e000c0098029004e106c50a8a130bfe1cdc12a802b001a085a015ca150926001450c802904aa014421482a71426000c0158403005a055a015c01d142a124c0028a190692009c20d8a130bfe1cdc001856b0055004e4e585e5006213c4009800d05ae100c03a865903761e5401782088063286433380030bca272c20d89e313ba284c24980310e02096425184b30aca09b2018c4931432199c509867b0006179420d801d0bfe1cdc1ce856b01be0e0424b85dd00021d1c260826d004a26a43ba80e5023619540e48a29114e2282017c4bb02f100b64e585e502f21e54251402b9396179433d866701be125c1c087950d7e24da014ca15000a286400e801b800623141a4801a804f285421482a7080d009618780c08043000c02d8072803b000c50e89bf003a2794128401d800a286200ac7a30ea6028c03f8092802713c40f24007942a001c0454005942e022c50b8003000a0a9c00988eb07aa0f7c1f089cb002a183400e8a130e6e17fc50a8429049a014401c85eb0c22078401a821702aa00340be8171030e101c20a8021006e08e2010c779041e14240f8845903960544101849302860b4c027401d80260f7c1f080150c1a000c4e583d511d6001450b81e9049617ac3088a1509d214c40e58a130bfe00e410b8017801a0f3a00ac003142e0dcc00983d51bea001417882951bca00846b8801d16fe04d462a803b028e2e542b988c501921dfc50a80b31036064c00d8c970d4a05d400b8c6b009a0ca405e87a314261cdc2ff8039005a035400a8013003a00141f083df0d7100566d28d1f0029005e50b801311d6007450985ff0e6e285400280390006231401680d5054e10a4203801705821ba200dc003001e0cca00bca170e3221cc260401580ca041402b4013800a0a9c2638a14801b284c27884d8800b285c00187971396179450987370bfe001447583d507be0f8402f8a15001a183412680110026072c33d800f0051004e50a83e107be0f544758003139621b4274804b0a1200540b4849312ca00fa008c003142a272c02f8a170e6e179446080550022258c4b0801310da19ec333800f0dc600640ed800b05620b8c4ac89070ff1004e27882b3009612f40f1865f03c9004600188c10f2e1c4c335825c801b0034509801d142e00145bf813518aa00ec0a382b706e631ac00183d51836035c26d881b015a28546fa89cb11d6017c46082951bca00846b88b95009a15cc3c7804103060a1c0248025192e0ca4009807f031a11d46028011000623040208a170bfe1cdc00b801a802302640a9808f018a1b940cd801108450096001800f0acd005e1f082b3034e0abc00188c10f2e204c044836f0469001619c8017142e284c39b8003001a17941b98b7f026a31540a382b718d623043cb8d33004235c400e803b12ca00141a48a14800b37d43898a151836181c30280d7078e1b8c26d800f04ba206c64b8087050e02b43528183009200bc602816b00da001200bca1714261cdc00185e511821e5c50a804106920ce44b2803d0e26125c3c581690d620052006c0031182007450b804311d60f541ef83e114261cdc00b87af0566070c0d3811f004a01640068143142a003c0ed8019004e272c02f81cb0cf61142013c4f10055009602183d50006285c50a8025001e159a012cc05002e000c60d8b7f026a31540a38b950ae603243bf8a150166010c1f0801d0566069c1578da503861ebc50b8a130e6e0f546fa8d33052a37940108d71192e02d43b283cb03061fdc012800311820102012c0270066096c45488a50a3206b4138804901a21bcc3a98d1f0a35005e50b8a130bfe010c1f083df07aa23ac0018a15002e0164007802512ca1b2c00589cb0bca017c0e5867b005100be14a8de500fe00c4068402982361b8c00c807c80171cdc00188c10f2e13c4038800b074618743f0807501221b8a012ca1700860f540078a13000617fc4758797004a01ac39b84f1008a01ec30e83dc802f285450b804307aa000c00b800f0acd005e50b8a130e6e00742ff802f12ca1b2c0218a150492258c4b080170052306c5bf8b95180a31542b98079026a051c0bd877f07aa37d41f083df000634cc14a8de5004235c464b83bb016a1d941e58da503061fdc019825b1152229428c81ad04e202dc06886f30ea6347c28d4029942e000c03180d90d1d005e39b80031182) (ReplayFast.packedGroup 3 0x142e001c000800514310006509801f000a284c50c80110002151400489b303a61af404640019ae2325450c8b7f026a30140bd831f0136000c6f2800d18d60adc4e586670eca02b400084d50e99000662a80011a66286468f86c106e62dfc6028a15192a05ec26d86a50a36002c1a4800e8023000c2438a1c801f000c2f28a130cf61b8c4608797001e12e419c400b8002000c2f28a130cf61b8c24382950bfe1cdc46088eb07aa02946fa800f0bde008c0ed8015102212a425b8da502360abc00580770fea256c16d400d9432284c39b800d0a7e161a006ca15001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800900000804000a400000004000810008020000010140000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800900000804000a400000004000810008020000010140000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
  let p : Wedge.Path := Wedge.restore27 z
  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z
  have hord : Wedge.Good p := by
    refine ⟨?_, ?_⟩
    · intro i j eq
      apply inj
      apply Prod.ext
      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq
      · apply Fin.ext
        rw [← hcol i, ← hcol j]
        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq
    · intro i j
      rw [← adj i j]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, ?_⟩
        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2
        rw [hcol i, hcol j] at ha; exact ha
      · right; refine ⟨h1, Fin.ext ?_⟩
        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2
      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩
        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true
        rw [hcol i, hcol j]; exact h2
      · right; refine ⟨h1, Wedge.pack_injective ?_⟩
        change Wedge.col p i = Wedge.col p j
        rw [hcol i, hcol j]; exact congrArg Fin.val h2
  obtain ⟨t, d, sh⟩ := Wedge.projection p hord
  have htl : ∀ x, x ∈ t ↔ x ∈ l := by
    intro x
    rw [sh.seen, seen]
    constructor <;> rintro ⟨i, hi⟩
    · exact ⟨i, by rw [← hcol i]; exact hi⟩
    · exact ⟨i, by rw [hcol i]; exact hi⟩
  have hemp : (Wedge.emptyCols t).length = 19 := by
    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by
      unfold Wedge.emptyCols Wedge.cube
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ l
      · have ht : x ∈ t := (htl x).mpr hx
        simp [List.contains_iff_mem, hx, ht]
      · have ht : x ∉ t := fun h => hx ((htl x).mp h)
        simp [List.contains_iff_mem, hx, ht]
    rw [heq]
    exact holes
  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by
    have hc := sh.capacity.1
    omega
  rw [hk] at sh
  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by
    intro x hx
    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx
    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩
  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800900000804000a400000004000810008020000010140000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 44, 52, 77, 87, 100, 107, 122, 154, 157, 159, 174, 183, 204, 207, 219, 229, 231, 234] 0x4a00800900000804000a400000004000810008020000010140000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
