import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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

def near (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.union (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (near s) ≤ 2*s.length := by
  induction s with
  | nil => simp [near]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (near (y::s)) ≤ l.countP (adjacent y) + l.countP (near s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show near (y::s) x = (adjacent y x || near s x) by simp [near]]
        cases adjacent y x <;> cases near s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d)
    (b : Bool) (mono : ∀ y ∈ s, odd6 y = b) :
    cube.countP (near s) ≤ 2*s.length + cap k := by
  have a := h.split (near s)
  have c := (h.capacity.2 (!b)).2
  have u := h.union s sub
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP (shade (!b)) := by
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
    exact List.mem_filter.mpr ⟨hx,by cases b <;> cases z : odd6 x <;> simp [shade,z] at *⟩
  omega

end Wedge

namespace Wedge

set_option maxHeartbeats 1000000 in
theorem six (a : Nat) (ha : a < 64) : cube.countP (adjacent a) = 6 := by
  have uniform : ∀ x : Fin 64, cube.countP (adjacent x.val) = 6 := by decide
  exact uniform ⟨a,ha⟩

-- Translate by a. Only the nonzero displacement of the two centers matters.
theorem two (a b : Nat) (ha : a < 64) (hb : b < 64) (ab : a ≠ b) :
    cube.countP (fun x => adjacent a x && adjacent b x) ≤ 2 := by
  let axes : List Nat := [1,2,4,8,16,32]
  have small : ∀ d : Fin 64, d.val ≠ 0 → (axes.filter (adjacent d.val)).length ≤ 2 := by
    decide
  have nz : b ^^^ a ≠ 0 := by
    intro h
    apply ab
    have t := congrArg (fun z => b ^^^ z) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] using t
  have lt : b ^^^ a < 64 := Nat.xor_lt_two_pow (n := 6) hb ha
  rw [List.countP_eq_length_filter]
  let candidates := (axes.filter (adjacent (b ^^^ a))).map (fun i => a ^^^ i)
  have bound : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    exact small ⟨_,lt⟩ nz
  refine Nat.le_trans ((List.nodup_range.sublist List.filter_sublist).length_le_of_subset ?_) bound
  intro x h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  refine List.mem_map.mpr ⟨a ^^^ x,List.mem_filter.mpr ⟨List.contains_iff_mem.mp h₁,?_⟩,?_⟩
  · rw [adjacent,Nat.xor_assoc,← Nat.xor_assoc a,Nat.xor_self,Nat.zero_xor]
    exact h₂
  · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem triple (d : List Nat) (nd : d.Nodup) (sz : 5 ≤ d.length) (c : Nat → Bool) :
    ∃ a b z, a ∈ d ∧ b ∈ d ∧ z ∈ d ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = c b ∧ c a = c z := by
  have split (xs : List Nat) :
      (xs.filter c).length + (xs.filter (fun x => !c x)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : c x <;> simp [h] <;> omega
  have large : ∃ t : Bool, 3 ≤ (d.filter (fun x => c x == t)).length := by
    by_cases h : 3 ≤ (d.filter c).length
    · exact ⟨true, by simpa using h⟩
    · have h' : 3 ≤ (d.filter (fun x => !c x)).length := by
        have := split d
        omega
      exact ⟨false, by simpa using h'⟩
  obtain ⟨t,ht⟩ := large
  have hn : (d.filter (fun x => c x == t)).Nodup := nd.filter (fun x => c x == t)
  have hm (a : Nat) (h : a ∈ d.filter (fun x => c x == t)) : a ∈ d ∧ c a = t :=
    ⟨(List.mem_filter.mp h).1, eq_of_beq (List.mem_filter.mp h).2⟩
  generalize d.filter (fun x => c x == t) = xs at ht hn hm
  revert ht hn hm
  match xs with
  | a :: b :: z :: _ =>
    intro _ hn hm
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hz := hm z (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨a, b, z, ha.1, hb.1, hz.1, hn.1.1, hn.1.2.1, hn.2.1.1,
      ha.2.trans hb.2.symm, ha.2.trans hz.2.symm⟩
  | [] | [_] | [_, _] => simp


def overlap (a b : Nat) := cube.countP (fun x => adjacent a x && adjacent b x)

-- The first two terms of inclusion-exclusion suffice, even if a column
-- neighbors all three ports.
theorem coverBound (a b c : Nat) :
    cube.countP (adjacent a) + cube.countP (adjacent b) + cube.countP (adjacent c) ≤
    cube.countP (near [a,b,c]) + overlap a b + overlap a c + overlap b c := by
  unfold overlap
  generalize cube = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq : near [a,b,c] x = (adjacent a x || adjacent b x || adjacent c x) := by
      simp [near,Bool.or_assoc]
    simp only [List.countP_cons,eq]
    cases adjacent a x <;> cases adjacent b x <;> cases adjacent c x <;> simp <;> omega

theorem recover (x : Nat) (hx : x < 64) : ∃ u : Word 6, pack u = x := by
  have all : ∀ y : Fin 64, pack (fun i : Fin 6 => y.val.testBit i.val) = y.val := by decide
  exact ⟨_,all ⟨x,hx⟩⟩

def Port (p : Path) (u : Word 6) : Prop :=
  ∃ i j, (p i).1 ≠ (p j).1 ∧ (p i).2 = u ∧ (p j).2 = u
def Near (u v : Word 6) : Prop := u ≠ v ∧ ∃ x, wordAdj u x ∧ wordAdj v x
def Fork (p : Path) : Prop :=
  ∃ u v w, Port p u ∧ Port p v ∧ Port p w ∧ Near u v ∧ Near u w ∧ v ≠ w

theorem liftNear (u v : Word 6) (a b : Nat) (hu : pack u = a) (hv : pack v = b)
    (ab : a ≠ b) (pos : 0 < overlap a b) : Near u v := by
  refine ⟨fun e => ab (hu.symm.trans ((congrArg pack e).trans hv)), ?_⟩
  rw [overlap,List.countP_eq_length_filter] at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨mem,ex⟩ := List.mem_filter.mp hx
  obtain ⟨z,ez⟩ := recover x (List.mem_range.mp mem)
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ex
  exact ⟨z,(adj_pack _ _).mp (by rw [hu,ez]; exact ha),
           (adj_pack _ _).mp (by rw [hv,ez]; exact hb)⟩

variable {p : Path} {k : Nat} {w d : List Nat}
theorem Sheet.port (h : Sheet p k w d) (a : Nat) (ha : a ∈ d) :
    ∃ u, Port p u ∧ pack u = a := by
  obtain ⟨i,j,_,u,v,neq⟩ := (h.ports a).mp ha
  exact ⟨(p i).2,⟨i,j,neq,rfl,pack_injective (v.trans u.symm)⟩,u⟩

theorem Near.symm {u v} (h : Near u v) : Near v u := by
  obtain ⟨ne,x,hx,hy⟩ := h
  exact ⟨ne.symm,x,hy,hx⟩


end Wedge
namespace Wedge

def jumps : List Bool → Nat
  | [] => 0
  | x :: xs => changes x xs

theorem skipRun (b : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate n b ++ xs) = changes b xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,changes,ih]

theorem stepRun (b t : Bool) (n : Nat) (xs : List Bool) :
    changes b (List.replicate (n+1) t ++ xs) =
    (if b = t then 0 else 1) + changes t xs := by
  rw [List.replicate_succ,List.cons_append,changes,skipRun]

theorem lastRun (b t : Bool) (n : Nat) :
    changes b (List.replicate (n+1) t) = (if b = t then 0 else 1) := by
  simpa only [List.append_nil,changes,Nat.add_zero] using stepRun b t n []

theorem jumpsRun (b : Bool) (n : Nat) (xs : List Bool) :
    jumps (List.replicate (n+1) b ++ xs) = changes b xs := by
  rw [List.replicate_succ,List.cons_append,jumps,skipRun]


end Wedge
namespace Wedge

def Carries (s : Fin 52 → Bool) (q : Fin 52 → Word 6) (n : Nat) :=
  ∃ i j, s i ≠ s j ∧ q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)

theorem Carries.port {s : Fin 52 → Bool} {q : Fin 52 → Word 6} {k n : Nat}
    {w d : List Nat} (h : Carries s q n) (lt : n < 64)
    (sh : Sheet (fun i => (s i,q i)) k w d) : n ∈ d := by
  obtain ⟨i,j,ne,u,v⟩ := h
  have tab : ∀ x : Fin 64, pack (fun h : Fin 6 => x.val.testBit h.val) = x.val := by decide
  have eq := tab ⟨n,lt⟩
  have a : pack (q i) = n := (congrArg pack u).trans eq
  have b : pack (q j) = n := (congrArg pack v).trans eq
  apply (sh.ports n).mpr
  rcases (sh.good.2 i j).mp (Or.inr ⟨ne,u.trans v.symm⟩) with e|e
  · exact ⟨i,j,e,a,b,ne⟩
  · exact ⟨j,i,e,b,a,Ne.symm ne⟩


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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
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
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay
namespace Replay.Compact
def word (i c : Nat) : Nat :=
  if c%4 = 0 then i-1 + 32768*((c/4)%32768)
  else if c%4 = 1 then (c/4)%32768 + 32768*(i-1)
  else (c/4)%1073741824
def tailCode (c : Nat) := if c%4 < 2 then c/131072 else c/4294967296
def unpack : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | n+1,i,c => word i c + 1073741824 * unpack n (i+1) (tailCode c)
theorem sound {s : Store} {f : Nat → Bool} (h : Good f s) (n i c : Nat) :
    Good f (run n s i (unpack n i c)) := safe n h i _
def pack (i a b t : Nat) : Nat :=
  if a=i-1 then 4*b+131072*t else if b=i-1 then 1+4*a+131072*t
  else 2+4*(a+32768*b)+4294967296*t
theorem round (i a b t : Nat) (ha : a < 32768) (hb : b < 32768) :
    word i (pack i a b t) = a+32768*b ∧ tailCode (pack i a b t) = t := by
  unfold pack
  split
  · unfold word tailCode
    constructor <;> (repeat' split) <;> omega
  · split <;> unfold word tailCode <;> constructor <;> (repeat' split) <;> omega
end Replay.Compact
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace CertH5
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 10939850883) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 37935634358277) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 79791760605869320014209030))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 14844279480323) (leaf 23641312026627)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 1155085)) (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407))) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (leaf 113811198828687)) (.fork (leaf 97316511015053) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 29139004465157)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 47830836387863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 30238650327047) (leaf 47830836371463))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 119307280507029) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 12550643867)) (.fork (leaf 12550660251) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628540203047) (leaf 56628540137479))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 26940786663433) (leaf 31338833174537)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 1400875) (leaf 90068884532266470469812234))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 130303739125925)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 64325524299827) (.fork (leaf 64324987412517) (leaf 33538661720085)))))) (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477))) (.fork (leaf 134702322573461) (.fork (leaf 134702859460757) (leaf 134702322458773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 65425170161715))) (.fork (leaf 65424633258023) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 100617327796375)))) (.fork (.fork (leaf 135801968418967) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 17248559281) (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 56630687883271) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 118211393151111) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57729796874309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535120437257) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928820162629))) (.fork (leaf 59928820162573) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 130305886871749)))) (.fork (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 121509793800333))) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 131405532717199) (.fork (leaf 122609439662223) (leaf 131405532684431))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 53331750412365) (leaf 53331750412361)) (.fork (leaf 53331750395977) (.fork (leaf 101553901283135817486237712) (leaf 114912858317001))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089))) (.fork (leaf 132505178546321) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327135158341) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1761367) (leaf 52232641470535)))) (.fork (.fork (leaf 65427317907539) (.fork (leaf 52232641470487) (leaf 65427317907527))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511405016791359471638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 142662397308512430458568904) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699514015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 1843297)) (.fork (leaf 53332689952801) (.fork (leaf 70925010280529) (leaf 53332287299617)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 15504007331) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805726941411) (leaf 131407143526599)))))) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 68726792429613)))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 110016824881924623630434348) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 110621361578709332567638062) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 140203773452495)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 141303419363565) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))))) (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393817) (leaf 66528440295513)) (.fork (leaf 66528306077785) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833403)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816699)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084797) (leaf 68727732019261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768221)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 141304358985967) (leaf 141304358985951))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023611969)) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4276485))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4227409))) (.fork (leaf 4260177) (.fork (leaf 4292945) (leaf 4211027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4292959) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4292991) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461)))))) (.fork (.fork (.fork (.fork (leaf 4489613) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4522389) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4506053) (.fork (leaf 4407751) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4473305) (leaf 4522457)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1335307)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11543085067) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 548875)) (.fork (leaf 13422362635) (.fork (leaf 13690830859) (leaf 14227767307)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 745483) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 16107044875) (leaf 942091))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 1335315)) (.fork (leaf 11274616851) (.fork (leaf 11543085075) (leaf 11677319187)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 548883) (leaf 13422362643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 14227767315)) (.fork (leaf 14362001427) (.fork (leaf 745491) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 16107044883) (leaf 942099))) (.fork (leaf 16643981331) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13423108168)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1335387) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 11274772520) (leaf 12550733864))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 109962437656616)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664)))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 112161863598126) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080341044)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12214296630))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 548923))))) (.fork (.fork (.fork (leaf 1531971) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1531995) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (.fork (leaf 1532019) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 745539)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 16107044931)))) (.fork (.fork (leaf 942147) (.fork (leaf 16643981379) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 13422649416)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 136352864600136) (leaf 116561923440716)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 136353133035596))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 14362042454))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 16107044955) (leaf 942171)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16107069552) (leaf 136355548954736)) (.fork (leaf 16643981427) (.fork (leaf 37716295688) (leaf 38387613732)))) (.fork (.fork (leaf 38790381618) (.fork (leaf 39058980934) (leaf 39193231434))) (.fork (leaf 39327498320) (.fork (leaf 39595999320) (leaf 39730249820))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39864483934) (leaf 39998783592)) (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 4964915)))) (.fork (.fork (leaf 5046879) (.fork (leaf 5128809) (leaf 5210739))) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 44162933309))))) (.fork (.fork (.fork (leaf 5456529) (leaf 5472915)) (.fork (leaf 5538459) (.fork (leaf 5554845) (leaf 46176444995)))) (.fork (.fork (leaf 46310679107) (.fork (leaf 5718705) (leaf 5735091))) (.fork (leaf 5800635) (.fork (leaf 47787254343) (leaf 5882565)))))) (.fork (.fork (.fork (.fork (leaf 48324190793) (leaf 48592659017)) (.fork (leaf 48995361355) (.fork (leaf 49129595467) (leaf 6013653)))) (.fork (.fork (leaf 6062811) (.fork (leaf 6079197) (leaf 6095583))) (.fork (leaf 6144741) (.fork (leaf 6161127) (leaf 6103631))))) (.fork (.fork (.fork (leaf 51143107153) (leaf 51277341265)) (.fork (leaf 51948511827) (.fork (leaf 6341373) (leaf 6423303)))) (.fork (.fork (leaf 6349397) (.fork (leaf 6505233) (leaf 6587163))) (.fork (leaf 6669093) (.fork (leaf 6595163) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x16b50b67e5b606e72216a016944d402e7e81f601d5c0eca077b83d9c1eee0fa607cba1f051f3cdb60464383398b9c88b460a020fc1e80bd72d0b9f0875e03d403daae77573c868568e9703ac81dc01df5739e0eac076407bb01f5ae73d6d81b9c885a82e74a3b7ee11d739d1d2f3112b9ca8eeeb90b5cabb90b4d402a8f16b50b67e5b60464383398b96a07d8075703b281dee0f6707d303ea81f560f976e42173250a64050e280bb73280f828b5f02a45c45855d5c35adb02321c19cc5c6048bca349919f606e22e5d0e7c8a02edcbc63f5d13483e0a2d7e1dd56cfcb6c08ce623251186c7cf572c917ee077974755cae477d03da80facd0aeb9548eee07af01f49a15d6cfcb6c0dc8143a801d781dbe07b207ad372790a1c0eff4274da0dadb023398b8c08a6708bca347d0d228d264275033bc19ec0cfb0697034dc1ad4067a06cd81b88b838db5a23f5918f81dfe87ae654807a0addf5beeadb02246c143d7182b6c08ce62e33214c80a1c5a0e2e3a971dd0eac55201d4d5bee43b23b868200a1721b67e5b6046730124409240926049383a5c0eb2077a020601dd1b7bb6762b8c0dc62474b81d66ddf5311898896efaafe85c5743a801d581d5cdb3f2db02339809d549d6b8a88edf2df70ef7ad9f96d81190e0ce62e1803d9c1f560f976e2181f0516be501742a402c68251215aa25120b0f0ad55b3f2db02321c19cc0aba2e1b01e19a4badb60467301384139c50920f1d04b81cf916cfcb6c08c870673525d864fb70b50cb96fbab84484b82e123705cb78484e104e382718a0916f2eb7dcdbf20f555c1b1d1b213a4b67e5bee47ad36d8c3d542ae8b8300effb7dd04e9b8295b60467302b6a944d6fb911bc8c9f4513814501456552d4583816181eaedc002e0294c000f22dbf5b805530003c8a13880f14843a699b0e5f43982373c0dd20e1a070f940cc6064078a43c8a1388b67e5b60467351d9ad9f81ec81eb484eab6c7040142e436cfcb6c08ce62de5a124409240926049381de8081807746dee83b999d7604eaa5115b606de981dc50b505bd6427490bf0767d6cfcb6c08ce6a4eb5b3f2db02339809d4527245a503badb6d2d33a193edb6046438339868568659065b0e22ca57549e2b6c08ce602d4148ba9454246c14b405320533845e51a3e86904348a1a491a4c8cef033c833d80cf80cfb0697034dc1ad40d760352019e81b3606a0035d01b88b67e5ba107cb01dd1a15c1721b71e8baf1c4596d8119cc493a03e0216a08fd607ce42d6104cc886e340a0a020e35828711762b6c08ce62dbcb6d6868568771427502d7c0b1c5b8423254ad9ad9f96d81190e0ce605a502e1c1dd6db7b250b0ee682a40155a9524e7c8080285c86db02339867ce8491024903b3da2aa0eeb45a511fac0ee28b5f02c74ac0871fa1c891b9e0dd7037e037da54cc162816be4cff08035b3f2dab83bdc1f2e87d942d81390855d0fc99170f6d1eb6a40faf03db013a8b67f48e2b67e06762da623b7c0ef45b480ee95b4a6d9fa030ad9f8ee5da15c16c26fa41001171eba241f90078207e3c04c05abe04c182c916cb5168c0b4e05a381698169e5b33077b83d9c1f5645fa1f3d5b2f2c8b2b4f90b1c1f021dbe077a9d8f040142e436b550ce00ce6052d814c014cc053405351359caad44c192d762124409240759076f81dc01ddc077903bd03bdd1df4077e49e7848f91b7c86e04677833d81ad406c906cd813a8a454dafe6013a26191c1c870846e7837581d0e0e761f94816c43b8d48a982b6402744c3238390e108dcf06eb03a1c1cec05b102d701dc51dd69da0281083b9914fd2daab5ac5ae965a00faaa6ed81f601d940f6707bb83e980fb2c2eb42d890301819e078642d70e7c8b5b2cb7f724939f225bf968b43e350c6c7d5d6b49143e0ede985d5ace477703d780fa513a20802d9ca4298814c814ae052e2d0e01f601d5c0eca077b03bdc1ece0f7707d503eacb41c07c66d1201f65b460078642860285814360f3b43d333765afb40aba1fe203e797cdebfe342c482af80ac0097704bd0e89110ae042a0677219e10cf48cfa4677819e419ec0cfb03440349c0d8406c906e30345c0d8a06d2034881b801b3c5a33429d029b80a7009ca04e70f59d1e54878e6d2016940b4d08dcf03828397c1d0e074a2b96b5cb1179c096b040da22b8b4e0064c43a023a190dd20dda0713837dc09f48a0711ad046e464fa18b8b47e8cba445f22418199d47e2171e8c9e464fa1be01cfe064c4623818b818be5a51065d23338195e86604597a301c113408a645d3a235911ee0bce02322d36a8178b2f86e721ba10dd486ec46e781ba41bac0dda037c039fc1d2c0dfb03a2839980c98d02cb47f0c7eaf0d05c8464fa325c0c5c0c5f065d21761199c0619066fa2f380b70b4ca21922a9017ccaa9f825c15f680b1239f2183c843244260526628fb0aa405a8e2f99ab89050e050d0285c0f0c8f3b43d32e7c80b13542ab3d05a042d0c22fddd1d56838b4280faf03db390682870e7c8b41a33e747c5a2c6d019c2b6a76b42379193e8a27028a028a80f640eff679ca54527cac10050b90849102490249c1dbe077903bf367610a1c0a170767a3b6909d208de458d813091c1c870846e7837580df80e2a06f301121248e08f6424538318200a1721190e067626b3955a878e48491024901d641dbe077003bc81de81df459d79bf54ed61dcd0aba0275148a909848e0e43842373c1bac0e87073b0fca4aad28b1b6989046e45c7a3279afea848c048d0246c14b40a5f0533966b10c420c46075783b2c1df40f6a03eb01f6108f08d1f467781b081b6e15d303ed219d86e9607c24fde21048200a11b90b90d8d52c7516609091c0491024903a5c0eb20edf03b801de81deeb8e8023c213a81a3e869266fd233bc0cf80aba1fb40341c1aec06c20364837180d740ecf4261238390e108dcf06eb03a1c1cec3f292c7b14084773411b9b2420eae076503bd81ece0f7707d581f6508f08d1f434821a450d248cef033c833d80cf80d07069b8353c1ad40d76036101b241b8c0d56033d0366c0d74595e458396580162c1f06157458f6724959540864965215f325945455d01618b22407c66c940786829d0272873e489ce079521e397e4007c142d88f41c11b4845a7a6110c917cc964b40f8285b11a0b8f41c1f3c88da446da116811343c2e4e8707c6c3a1e3d8b062383ced1936b5f503c3227a90c6807a64503212e4e7642ae87e4c07866c7b01f1955202d47109810edca4cc307921fd55c4ac8e964650edc0778685707a807bb03de90cec4742162e2d3e1d4459119a15a1ed90f54867673133fde08dd04ea1d1f011b911bc8c9f423c2d0ad144e051403db219d814ec8719471b238dd1b9e0dd606eb8397c0e100e770310230fd7312521e03d52fdd077fcfdd00800cb20453f017110b722c5f456b93bb463f00adf68190b2f85fb83aac1d8e077903d883ea91f5cbf784275019d81a3e8cef06bb1635d160e0b1b02c703e299dae3dfe6e963fdd1eff0c872a9d811b9b1540eae076503bd81dee0f6707bb83eac08f0cae21cf90347d0d208691469321e1919de0679067b033ec1b6e0d5603530366c0dc450176c072c2900f828b1a293314ae0098a8f9e6a9a025380f4ccd3c431c0d3084eb4100508dc8b8f42e423279b0dc848e0248812481d2e0759076f81dc00ef404786571013a81a3e86904348a34991d9e8cef033c833d819f604c24350836dc1b8c0dcb06cd81b881c1c87086c072373c1bac30a40743837981cec077148070163895b290260224a1881187e87694218818080c22099f4a598177058be0caf607e8cd7820022e3d988e5838458381708b0bc8a77053d81d44080a2e3e468fa33bc0d1006c26a0b585b43a801d599a3411b908f08d1f434821a451a4c8cef033c833d819f60d7b06db837181b960d9b03710327db090865c92d10af61d0182e3d193cd80e585202c3915b44b3f633eb23080c4c0c4a05d3a32bd179e335e08dc88de464fb603d144e0a2a03a801db80f5007b2023c22c5c95c404ea068fa1a451a4c8eff4677833d819f606c906db837181b3606e22bfb960391eaeb0a4277a9477c098c87aa696681250a772064943d7218e067a138b6b01ad0aea52a2e3e08dc8c9f43ab01de01eec0659065b0e22c08f08b17068fa1a451a4c8cef067b033ec0d920db706e30366c0dc450ce456d11a0a59fd5fc10eb2075e03b20d0ac76555fb51df40f6a968d4d402a9e955a8ab0a0ef707b383ddc1f540fab03ecb5f5d160e57dd6bed03e797fc7562673e457d825abc0c082d712c3df7b4162691dd562d15b456f24270814e814dc05381f7b2e7c9097056f74467016c40b5c07c147cf2f9bd10ae0560055f015847ee83a2444e50273819dc8678433d233dd19f48f2a43c7233bc0cf20cf6033e033ec0d100d27069b8353c0d5c06c203648367c1a2e0d5606ad01b140da406e006a703678ae4e573e2ba981e99aeb80f3b6bc315d61af2e8dcf0382d72c82e421be01c4c0e7f03262311c18be05d8439821cc90dd20dd70597a1c180e24089a2a9c04b6823722e3d0b908c9e464fa18d0192e0c7b2bb3017610bb20ba74254817b9184c0caf465d8146819748b8b4743a1d15a05e0b7606e78375808f086f1071301ba811f6ab2d50cf0c9e464fa397d0e628dcf06eb01be01bf6074528163ae485c7b59cc12545666174f57540326239fd1b9f5cb6188f5d2e171e894f0290012f976aa049604eb15ca45d3c172109f809d71dc783ced18be05d8439821ba41c560509423215c213c642e3d193c8bce05d3a1258097c894e04a781e9918fc572d46e7839fc0c988c4702f0a301cb5dd5c5423741005096c884a78f50520031d050085c7a1250097c894e02548253c174e87a642ec959981e76846e42e435c180bb08c7e2b872373c2b8e97d5422d023dc08f08b7605232d33873f81931188e39df43170b55111ee4619165f0401472fa1cc11b9e06e90703838981cfe0e2b04a52e77c0834064c51c0a141027d4d16c0b6205ae03e0af8807cf556740f82ad4716a288b785520213021db843245f323ef642d703e79ab90d2662b3081318171e85c843c32ff107448bfe34677219e10cf48cf7467d21580157c0561119e093cc49e08cef033c833d80cf80cfb0378a1bc91a6e0d4f035701b080d920d9f036a036bc1b8c0d5606ad01b480dac06910370035381b3c0dcf037481c141c2c0e1e038881cf80e940700071d0399c1cf6568345e701750174ed68e2b4c81e39099204962b33012f91e76894e154f81e99129e0f2a4222018684df4265808745693451b829d93dfc269a1e76a3964315024bc19768bf2138c09c7079521e390c34043a1aaea14d82c5009ab460f239685c7a17210bb085d905d3b59c9ace6078e4607956510874054c1f3a093a90c988634abe309c7acdb0f3b44eb0aa7c4bf80c5f290f092a1daaa12f9a52c249204ab012a4d85c271c097c862a1daaa525ddc7c1250ab9207865fe20e8917fc68cee433c233e9157c0561119e093cc49e0b0a50677819e419f606f14379234dc0da406d606cf0373c0dd20dee0382838581c3c0726072d81cf80e940700071d039281cb40e7b1da7023790b90d5e62b0121750ac5604be44e30271c1e54878e4222018680875584e080288de6b0d82529094884c9040b81068553e08d643d321199129e08870244026ec795423790874560b03d32253c1e548444030d026f909c084d10268058a0149e057a586ba396864faaa7c18fc344951cb2193114963b4d03313c4d85c7a17210bb085d905e502e9d0c9886342af8812f912ac04a903d323ca9149604441a2495a284bb02718138e05ee479521e390c220c2a5aaea33381496321a080285c844a7012f9138c09c7079521e390888043a2ae88176117940bc704a3019310af4881b51c6012d0861a321a0b9085c105f3017c06aba8b0642940293c2e04c1e6ae1cf9bc0f0cb079293301319098a8401446f2172149e0b0a5298001bc50de4bf051a5a0768c1b9e06e906f701c140e4c073e06f5956940bb0896f45e501280084c064c446b2321908b288fe861b040142e42175017cc096702f8012997ce6c21eab362f99ab0d0e8743a2a3a391b9e0dd606ed01bc681343279193e85d903070303c0bcc8c47062d102e9cc341f19a51240c065aba14e80b62fbda080285c86aba2124409240edf03b801de40ef4040c05d58e3a0aade0ee6694481dc50b15553e96803c7226b413af0aadc8588aabf0f8f6944903010b15557e1d2f028aaac8877003bc81dc598683b9a96803c7226b41030198683e3eaa7c840142e42124409240e9703b801de40ef4040c05d58e3a0aa9ed54b42749408c4c343b99a51207716aa5013aa915413a4130c8e0f438421c290dd20dd606ed038e81bcc0e7607234d0da18db42b8643954d517ee077903d8cb41846b213e108c8276a119d54aa0b90d266183c8e704a4c804c55ce38acf876f81ec8a0923d9e0800d51f420403a5c0ea0075607572eea0a0408b1b6a0350140e99551a43b801ea01eec342b1eef53ca077b83d9c1f5649a103e334f740f0cd4cd277b04608aa0815730324a313caa123ceea4cd21ce73e40589184788cf0614ad2d2a9f255014a764edd85c722e3d0d928d964677833d80d980dba6bb70b8f42e481898a9be8b8e4365236590cf20cf606c30371c1b740c9642fb017689dc407c14a59a51ec0f4c851a079da1e3909cc4873458d5266864f3536d171c8c6b274f0f9e6a6a01f0516b614041a0502c3c95d54a940bec0541064b345651b6e8cef1acf0b0729f822ae8a54a39f2119e10edca4cc10c912798c29449e086f146f32373c1bac0dee0388838a80e4c072803950396c1cde0e5602c8150cc1f3cbe656a3e218d0a9428cef06bf81b3024c230a4276e832590db8867906c3150d0a928c5260d5c04c5426334c007e0a34b40ed183ca90f1c8f3b43d32148009c49d02171e8c9f465d831281974d48103d3231bc174e86cc4367233bc0cf806c206db81b04192c9261055f8b2a84658293811ac8a0f695784ec820022e3d193cd41646dba1b711b748cef033c833d819dc068006bf836380d980dbe06c30365824c254574328031280b2c8b2a45c5a22680ac00abb02a08150816f688d645d3a205945ae88cb04ad87a6846f22e3d193c8caf466714a58a86a0ba745e714a341e548c3706130d5ada87a96ce447b8313c0b7008f6479da231c110e08d6458321686957c2379184c356b447b8165911ec889a046388d6831301504595432790b820b3602d90236911b6b604022d022680f4c8638231f1504ca82c8db746dd233bc19ec06c406df03658195ed3e14667016e80c2210d402d021539f39c1925189e34b41e77040045c7a31280c928db7436e236e919de0679067b033b80d000686035501b300da20d8606e38365861480b2f605d22e2d0ac00bbb055d8150816ec0ba7440b2256c108e8a0642f72136443fc10050b9087c15cf90e7047dea52660262b4990159e854a02a48176112ce30a510370c9e4657a16e8a52c5b3a69da508802c494f540f82d2a51d120c1c05c742ae8171c8af618a282c391af68d7e4677833d80d980dbea10304ea298f14c9ca73253a029e183d5da15c162011bc8c9f59f3a145014540eff695c81ea9a75d41160802d02745ad844d41c7e872146e7837581b9c0de6153d881b857b14a50628a0b0e43d7235ed16b64ae5231f833bc0f4086cc06df0783da7ec1721193e8bfe05ff819701f168b1ba4ef0c9f69c9a19700cb20cb6295d0f8b846f2327da0268b0719f3a289c14540a2b032d03d5d0b90d34003d534a942aa85300277a81e45098c84c544a714db80bb0860a05e594dd11b9e0dce0ed181e810a414d1a0de20724039601ce40890cfad2d9505c845e7025980be007a0429014d191b9c8dcf03788381c1c3407390224a1121a066061e443d01e29a44284e204ed94a690a345349431b14ad519de0db70324b4b351b3486ce433c819f01aac0d4e77530c9e4657a4c1a8fc476b024ce0f2f43c5228b809c54a6a171e85c8455d0555015ec4ef505872c514098a8d7b435f233bc0cf20d7f036603618a59a0c964324a17a0174e85d927710176112cc1e82080285c84248812481dbe0ee6696122c6ca3cc130a080285c8456d140c5a5120584259fa2c1c8de452c3296234c0909220492076f81de808180bab03b8a13091c1c8e0f438421c291b9e06e906eb0376a689d4b3ca5f92006a51a844403842cc042244100108dc88de45c7a3279193e8a27051505550a59a46f74677833b81a3e06b806df02b5c8e2086dc46dd219e419ec069406c30371c1b2c0b8b45bb016e808f08caf451b0d0cc24c4926419d932308102c8adb05d3a11441654ce2d459d0256e021c327d0cb925b6171e85c8462381898189e0ba74797a2f38a3c01762a585310a95c52d32080285c8424881248124c0927076f81dea9124162188fc2aea830ce70416b6443569a50c9e46a581aa81b7c09d61dcb05008200a2379115c08ab02350206d11ec8ab62195a24582d14161677442b392cd408de456721c850e448dd606eb837981becf11e14d6d1e30357245c689e46f4864f5409064b500cc628a0b0e669ba35f917d40cf6805733f04222054b86e7541f682ec161a62041721193ed27545d782ff817fe075603bc03ead86368c87293ca2c1c16364d331f17527724d08f8b92228c4a061f549c91d2e342b1d5d5239077b03bdc1f2ea6484643949751574525f293021520738349861c1ca12e0e11308f18528491026342d7c2b552d343e342c1c1635406e0f82d25a42c4d017a92721438819805f8292903e79119c05ac967d3fe36922948087448c1c20f0cd017456d0c1e4a4828a1a050b83ceda3da1e9a0b0a1f6c1a950d16e9184c23c614a3f041f8283ca9a3f21e3a0f8c858697ed52331a15a1df90ee8b8e802d840278643948b1091cd0ae9e08b0a4a3e305850ae23fafa9118d0ad080285c8424881248124c09270206504ba90182c5e90ec10050b908418279311bf0b9130ad4200a17210922049203ba23b99a094858603b8a261d1c1c870843852373c1bac0dda0743837981cec0e46080701121187e8aff05af8569a82e4eec8677219e919f48cef067b033ec1b6e06e006cf47e2827151d9835201b5907741be981ac8dd604438379822441001a3d88a9e020f5060a8f3487382c28eb400b720a9e0a6d22c7a82fc23791c1cb14d0e110a6b685b245c4357424fda55c397d1ccc8dcf06ed01bc40dd8ed4208dc88de45c7a3279193ed17346df236fd0dc086e24677819e419ec0cfb035081ab80d920db706c78366c1a4c0b8e45c5ac290160e05850325232590c6806680623946190c700c6e05bb10490174e92d0023c22ee8177e0a6b44cfa266d11ee0a3f021882638a3428a27051503d691e5e8458027d25fb0224d4648193ed19c47d5a1966867c237967ce07c647cba3ced0f4cc3b7022c0235949e64136080285c8424881248124e077a077ba1030a0968eda42612507850742ded148c0a6b428b028b8a2fe5165a2f108de464fa28a81eb487ae4797a16b253ad45d11f168f9668b507ce99f3d135a899945a0a2ca516947d5a3e2d1f2c87ce458b816b1b915454e89bc3b7c0f6451531ecf040142e42124409240926049381de81dee840c2825a1dd1a2aa3bae08008acb42b1220fc555c16b09380130a08dc8c9e59f3a3bfd1eb487ae6809a1614952007a0631f01480a2788519028d011e1195ea3b8031b02de861480b8b61d8064a987b029ad0d5c8cef03664635877b83d9c1f2ecba21f3d046e446f23279166c509c23f594329147e0a56052381480148c50bc4657a11e10b720cbb047b9434ca2240ef707b383eac0f8c87a642c4893cc49e088f64378a221c118c0dcf470d0400464f22c5ca1a28edf03d903bfd1eae87a06809b3bd4a20450f846371428c90e63cbe6148c873026321b310d9c8f2f424a033bc0cf80c4b85e7064a46dba1b711b768cef033c819f01a2c0d7f036201a500d4406b206e3835b8163c50cd1445a1008086408be047da2cfd0828055104cfa1978171e8c9646dba1b7119de067903660371c174e8c070cc13b1d186435ce864fb42fd196c311f1f173b1d055f135c459fc3279a16c8519028d032bd58be0c6b05c5b41fd1b2c947c8f1b0a46285e216e285cc2e2d620250b30d93046e423c223de858c29ad614206ae467781b323f1cc2b5080285c8424881248124c0927020602068175c504b54582373c1c1c130a171ec124064b236dd61be8cef060393f185c7a33b919f48cef067d836dc1b3c30a418a007120325412e00a1c3f20467b036580dc038e35d12257110b0b41f60d928d964677833d80d980dbe06dd100ad3c1f2bd2171ead02193d046e45c7a327919dc8678433d233e969da0cef033c833d819f606ae0364836bc1b6e0d8f0370036783c1e3140064b21929174eb5d41ae1031a844fa18b20a1d0ec67dd8158a19ec06c6167d3a2485ff0401446f217210922049204930249c0818504b4261238390e108dcf06eb01bf01bcc0588622d415d1d9f4d331dcd50131dff078a43c8a186182f42ae8a06c94da467b104c9805686340637031bc0f5c87a06813a232c141e941d1c7f0f5a59a2a21bd988c3068af44104843542b689a8134ce113408a6447bb778846f211689ae288d64241104185adbba78375037f8edc52bd1a6ec383927b6d3120b10c3b20800846e4407823b89a663a9a1dec0fa607d5134283e343bd81f5449a10f8d04e99dd908de464facf9d144e05140515028ac0edc07a803d883da808f2047a032d032dc9d788c87067313ff81eaecebb9a674ff545a3016a016940b4e03d521eb91eb4858c93770c8702c413df11b9c86e843762373c0dd20dda037881be01c1c0e26038e038fc0e580739073d037bc0e0c0e1f072701cb81ccc4f9527c881ea9098c84c5424a13ee59f9885c86439824fc08b049a842ec223590b58350808cd0c9e4797b0e7c0f4093a904af81e290f228a2e027102e393c0486c946cb2291c19de0cf606df056019e8417041eb48b6f1da713bd8089084495819011089f584efe4575015f830f417210b824873049f81e8112de8c6605f3017c02bd484fa4575022680b0085b802e021719166c14eb4930815040c4c4eef22cb0a1a050b83cbd90e61e820b90cf8342a4817610b9085c10262a2f980be00569430f22d6c15ce05c00b0105c84567b3d50098c84c54797a2f9899453ca40f54cf390aaa13dd99e00d2d208028f2f67ac0206d9ec28e0f438421c250e1486e906eb0375c1bb40deb06f3037d81c8c04485a670109008b2235a080285c84263213156a10084a02ec211216604769e0a94086f27aa2cc08224c2e3d193cb4ce02b523d6916b60c4f03d72ee1d171ccedc467b01b250d948d9b06dd033bc0cf2064946df0371c18d60c6e0657a2e9d0a3005da0cc10401450d0285c1e5e87a04aa08d2d11c1c8e0f46e781ba41c540e27270c212c808c8141a2aa84f141da821bc51bcc8dcf06eb038780e1030321a5a01319098a926703c8a3cbd3b46078a427101e81145d3c0a08028a1a050b83cbd0f40b4b45a5501c211bac0de602242112510de081b44250109028347db061493bae0a4030a19dcd070846eb4ef08200a381c0e480aee4577a30680c140418094d14ec1aff0e0e43842373c1bac0dce06f33b5085c7245bd1a3cd75464f4d3dd9f347db068b6352a6a4b1f6c21d9c4a197cc2c214614894eb400b4ee0431c126185c7a1898176e2caa0c4d2bc629b48cf606dd019298248325a14fc5026119c4e7f45a313b19091c0e9703ac83b781dbe0770077701de81dee8efa275d813aa0afd3ae5143e075003af01db80f500f5e07b3a3da89d763c720f6d0c8705a54a53a75381f601d5c0eca077b03d981eee0fa607d593aa00fb2ceaa428612cd50b49376696408b4796d30c879c1f4e9946438143814340a1702d402d389b38482543ab01d900ef007b003e94e10a5a59359c983240a2218d92d0878e4076607bd13a19166c0b4702d2136f51f0cce85618ea14e86e6a4ada9d052c821f0cce81617d92cf43e8536ed168f2c820800846e6735a1024081408ea047581d640ebc0764076523b2c9ce23c720ecd0c870287134cd0eb48b070274b0ada72ba3aa80eec0eee07af01ee40fa40fa665a5a321c0a1c0a1a050b83c1d1e6e87a44274920d41efc8586976d040142e4337cd160e058627042321c0a1c0a1a050b8e7c89c1ece2e424881248124e0edf03bd01dc51d9e8eda476ba13091c1c8e0f438432b011b9e06e906eb02d7c0df8070107438389c1cf60e7621e38403809f294f30c414e164200a2379193e8a27051501ec81dfe8f2f43d0321cd1c1c8e0f43842373c0dd20dd606e70389c1bcc044842210206d127c74fe9c2887b06857312119a321d581eec07d6934307d8075703bd81dee0f6607b383dde4d0d359c98324dfb03ec03ab81dee0f6707bb83eac0fb2cdd942860e7ca5a9d37711dbe077a03bf21dc571d005b1027540278200a17219ade4dad26b3930649b9c850c050b137659bb8849102490249c1dbe077a040d01df90ee2b8e8076ba3b690b62e55a86363c7203db342b83ec03ab81dee0f6707bb83eac0fb287c1479da16c472770bae9b8807d8075703bdc1ece0f7707d581f650f82b9f296af4dba218d9030178e44afe03db10c01cfa536ec1def2da69b648edf03bd01df90ee28ecf5c74016c409d3009e86363c72206021ed890f63e6a190e050e050d0285c9a804d7a26c9936709a668efa07b501f580fb08f0e43e121f319b281e7a0ee007a807bb03ddd1edc878043cc21ee109d321ea0800846e45c7a2e390d948d96433c833d80d120d7706c3136009a668a77053d029ec080a0adf4cbc8b2b85c7a32790c42062202e502e68938c287c1dbc07b007b323bf91e5c8f3f43d4a13a641ac1001083c22fa15744d6c42874d64a6b3931010ee00f775e390f7a824703bd978e43bee190e0a1a050b935349aac4c40424701db80ef00ef6476723b9d1daccd4e0ed9077003d403dd81eee87b843c021e850f3084e9917f040045c7a5fa114fc0d96467b01ad89a804c40429e029ec0ac48c8e4201048e03b701de068563bda193c86380324a14011894ee5a193c8c96432523129a80410050b90cc4026852124409240e9703ac83b7c0ef40ef7420602eac0ee2cc430767a13a49a3c077445af81639fe141648130c8e0e4707a1c210e148dcf0374837581bb4058e0743838e81bcc0e76072304038153604484edc8c3fa68383ab81d9526f6989484b80274931b0193eccfa432e01d5a4d0ccd156660104902242cd311b742379193ecc88451501d4008f4065a065b81ea92ae614ed1a2d8d71095f88b8e635a124e4770e8b360364a1b2919ec0cef033c81a980d8c0da703430347c0d700d7a0342035dc1b8e4cd207ad22d7c0b1c33454824b31182e081648991446d2429702868142e48c204eb03cbd0f40bc2703ee321cd0b1c0fb647072383d0e1087de47e3a373c0dd20dd603f22391c1cb6073e072d039ec1cec0fca42b60170016dc0fcb47dfa1f991f9c87e843f523f5d1fb487ee47efa1fc90fe887f643fc332641fec07fa03fc81f811fdc05b907f53c5382e423fdd0ff80ffa43f0a3fed191c07fe47ff03ffc0fc48fc64a798190917bc187a143c4c863c0935f203a949a1a620b31ed0b72351b4625119f563f00a56051b0efd0776cf0b20800846e456b8f09877a60816441f81078119e844e023c221a816ec0adf45938b3e8200211b908940896022601d780ec80ebf662fa2868142e075c641a8ebaa62e8d3043b1455cc29da4c59243d876185c7ad479171c86c94365233bc0cf206c406df036180b2cc83e1aea02e9d0bd22cfe9884cc452621a1d780ec8d0ae0ea007566857493795f90785746d15736a3d046e455d130d108ec08ee074b81d400eac0eae47579033077061d329836cc262613a143898588a1f03d80d0ac7b3530a92ae6574e815a8ec625c21f30a60fcc23876f03bb81df502520fb00eca07b303e9a052d2d2c96843c7207b5c0cca5e3130591dbc0f665e390f6ba5fb21d641dbe0eee03bd03bdd1df4077e4767ae3a0964094ed1a2d91ad0770e8b8e42748537019ec06c943653009d1b0e06c60677819e40d70068406bb836a897be05b00ee94bca03ec03b281f4c4b204a768d16c8d683b8745c72537019ec06c943652361c0d8c0cef033c81ae00d080d7706d512da508008b8f464f229f876a43c67456b853f191f8bbd325b4220590c0a0604021a010780aa42c5f0657a2e9d0c72168278e4431b257f01ed99f3c321c9780875903af01d90770c3b2a97768ede077703be897512bf2976c07d807b303d9c1f4d2686974ecbb343d84bafa5d812ea10facee160fa52eaa770a4baa25d42287c77063bfa1ebc3b831e0f4a92926d4ba147b501f581f3ecb4a4467461a864fb2e710cb807b003e949a19cf9011b9193ccb88257e22d9c1ebc047207cda7cc168a288ce22fd21b290b58067903e4a1a241b0c0a7e970f0a1f67cf0b2b45952313e30cc1b2519de0cee03660e890a90c1f601f560f9e43eca48f9279e42eb46df22d180b6005b125a9833bc3ed840cc07cbb03011ad406c9053f0768075c4f19e4c903e5e0800846e45c7a327914fc3b521e33b23f129f8bbd104352205908f805520597a1589176c46d20b6242eb57cca2c58864c2c1c0b0c10c920602be640b630bae190f26868de1259e78e41f52171e8c9e43108311a5a241f5868561f620f84a1000f993c720fb5342b1f553c721f5d0ce695f90fab8bf508ce22fd22d1816b60f866066216180a651f7e1f3ccb10448d92c8885d6853a17cca3a1d0e8a8e8e46e7837581bb406f10375037f8964639878181042c67af0b4605ad40cc846712c551dbe077a077ba3bad0efcb8e80767a13a40b5d009e961c0f6707d581f651f3c85ae8bf543f95f3308de464fae7c896048a27028a01ec80f6c87ae477fa19d80b5cea1667ce87ce47d7a16ba2e24f1c809d23c3e190e4a53257c03bde4dec1721193e84ea2516caf38ab50c9ea55fa163a578431298a4d2b64934287ae45ad84af11c7e872146e7837581b9c0de62a670df646eb81c8895e432790d228d26467b033ec8264b3896015a1b88ab4410050b908491024902498124e0edf020603bad16b64ac00767a143882ba91794348a349919ec0cfb06cd904c9671286e2031a102be06fc12e1fe1410050b90ca8e4248812481dbe0eeb43b8a16188c80ca8f0767a13091c1c87084384a373c1bac0dd7037e037981bec4a98254c81dd192fe8a7e22f9845e51a3e8692458b833bc0cf8044946bb01ae80862781e0b58f1aa0a640a1a24bf83b5d0ee885ac93510586252ac64082d64a72828747dfa5381268511bc8c9f4513828a80f5487ae42c311901789e14ed0ab9925fc1dfeb0a407ad216b094e407a0450b90e80192c8f2f46238116093509b3b09f5463f49e2133b846f2327d0a641179468fa1a4519de0cf606db8366c93428514051501ea90f5c858623ef918f861480eff43d02c3580c9488cb0797a18d06954283e1236345b763b0b4602d4016a8169c4a30458382e1c94900ef707b383eae47d413a8948887ce619007c0a52081ea80ee2d0ae080285c86518a124409240926049383b7c08180eeb43ba2c53c9414876a42870271a4e6d27f24d0c1721193eca2b45d7819724d0d278114b405320533845e51a3e86904348a1a4919de0679067b019f01a6e0d760352019e81b3606a0035d12849941e07aa03b8917803df43bdc1ece45e01f3d04ea02c7127fc940648fa4200a1721092204920775a1dd193843b3e1dbe0eff47ad326ec3d74783c93f48edf07ad326b83d752685080285c8424881248124c0927020601dd193da49c6076bad5858a8527181dae8400457b0c53c15ae076a5de9820591076083e026d30aa825f410050b90c9be424881248124c0927076f83bdd08180eeb43ba21dc593840ecf42870162809d441a524e303b5d845a0eda4465903790c690b6608b0328c64d4228dd8f6413a4130cb539422b123ba4de03d9e4d0c13aa4d9c4d4025c08e3f43912373c1bae0dce06fb3b949d042d0ad1eb487ae42c71269c6bf612e0471fa373c1b9cee5208b0236e0df08df646e78375c1cbe07226bcf05c8464fa233891f48bfe05ff818041f56c96d03e7325e093248b4e07cb2e22e4be4e22c92f6c64064be03e5992fe848c0299045e50d22c63e067b03d2d6ae406c004658235924c2089a898b14ed1a2d8c29245ec16b24bcc1f0116b644378b690b0702c30e22c0f80a33c05ad8432471ac308f0a02110de2ec42d28926c07c0649ea2c1c711680ce0800846e45c7a32798cacb4ed2019903e48080c667201e832596712c6f74e2a81b7119ec0cef033c834a81b2c0dae037201b441a5e0d8605c5b02e963f00b76065f82b6c180c0478646102ca9174eb433022882cdc102c849c8e37493703c2a13a40b1c80ce0d0491801a0d050e8f110586232031ad0921849301a2dc924852f814c822f28d1f4348a33bc19ec0db706e30366c918430a40c9514da45c7253b42ae647e5467b01b250d94b0a402970285c0d1806c00363033bc0cf20b1e035c035dc1b8e48a9056b9230891a6323e08008a7e1d6c923f4171c94ed1a2d81b250d94b0a40677819e40ac486b806bbc8ab829946ab9d8a2eeadd71410019002853202970143814340a172453216180b5046404a768d16c2ae639f218520cf9c9182c6b40a6d22e3929b80cf60364a1b290d1806c00363033bc0cf206b806bb8371c91720ad724610323d91a6c8bc163d0400423722e3d918a841e045f21210102c859e440f010440aa2057045dd0ba7820022cfd107f17868f382e3e1f3cc8bd8c37489b42d64866a45b0400853f0ef4c74f8158a153c48a95e388562853f05fa175b205624364a20fc19de081646bf8207c24c2ea3a153c083f8bc50b8f5a1811e6d04f5209490bc8b36243cae7c8913c078142c73b469cc281e650f448401446f217042a824612499d838391c1e87084384a373c0dd20dd606eb837380df8071107438389c1c6c0e571add0d8110b648458046b2231808c808f6440da1470127cd70216be508a16bee7c20f828786479da1e9973e4486d0200a1315098cc85f4259024f8801438390e108dcf06eb037380df80de6730f3735242fa38390e128dcf06eb837d9ea3ce7102e4521481f3c87c143c323ced0f4c88cb05ad850e0681413fd027434b49cf9120a1907007be43cca1e899090c8494583b0ad9a2dc845a2fe83ded6814d4f6171c86c94365233bc0cf20d7f06c3483d831340b88aa09184926760e0e4a361560a41583cd91e8e95412309238390e108dcf06eb037381d0e0e761add121885ad850e0681512aa1e0c878145adc5dd85a302d28169c4803640c0d0ac1f3c8f9743c323ced2870340a0a1f34b48200a29b80a7004ea07cf23e5d1e7687a64a02050f880c48458046581be16b640dcf02b4238a82a6c8a971ad9881b83e0aee0c3c0d19088fe88b4602d402d2826168f9e43df30b6809d411e109448432897ad1f791574058623ef8e7c88fc0c6b423f2a45e51a3e86914677833d81b6e0d9b8fc714ed0ab98c2900c94b5d4192d33e71f3d4591789f47dc216d8f9e8200232798f044786235a11e208f6614ed0ab985369171c8cf60364a1b291acc06c003630369c19de0679058f01ae01aee47bb0325219258f1a0bf65aed2d0c00cbc0ad7092b117585c7a31b86ba80ba7464b21768176e20e015bd0b8f448d0297c22f28d1f434821a450d248cef033c833d80cf806b106bb036981b6e0dc6036281b001b3606ba058f11e6918dc478c174f040045c7a32790c94864963c682fd90bd2343002cf22b5c58be865e2a8935e1171f0c9e46358d7506bc632be8c9411798c990b071a1581f0539903e5e171ec6d24583816108ece8dbe437021b8980660cef067b033ec73e40d9b0693045e48dee8c4f031302e9d179c342b02e423ced0f0cb08f0aaa132985c7a32798ea28a5a052f845e50b840d1f434821a4519de0679067b036dc1b8c0dcb06cd919f50c4c0c4a1aea11a005d3c100108dc8b8f42e4232798de4471a237ba33bc19dc0d1f035c01b441b560ad7238821b711b748dbb433c833d80cf8069406978371c1b2c0d3b05c5a2dd80b7404784657a28d8686633b258fc04990102c8451024e02e9d0aa80bce06370d0ac0f1c8f3b5f7f827380bb0b08f025111c6c098c1e1a3c1f1c52193c8c4a2377232bd1b7485ba62010957025f217b9138c30aa08008b8f464f21925192c8c6b0637032bd174e85da05db91bf10d9486790344835dc1b0c0dc702b931a38597c2e2d8174859c037224335a90c2e3d0d8406c906db919dc5c5c366d201f199e8c9446673c1f0b8f464f303e40c4c0c4a1cf9103f4195e864a42dd02e2d0d928cef068f81b100d980dca05d3a2f3c0bd20cd763390291c6856078643c723ca9611e402e171e8c9e62d411ad08d5614ed0ab985369171cb51e467b01b250d9486c606d3833bc0cf20686068f81ae01af40daa235bad750176c0c4a23460ba78324a31ac18dd1aba1b7c86e24677833ec0d920d2622f90c9e4657b1a8112340a5f08bca347d0d228cef067b01b241b6e0dc606cdc682820022e3d29da15730a6d22e396a3c8ba7467b01b290bb40bb703450361c0cf20b2f46bb8371daa0c51ec24c4d4fa195e8bcf02f4816e821b6c67205930303822eab51d15af467d5a7c85c48657a335d179e192a171e8c9e4324a32590bd00c6b740f0649464b217a00b383521174f046e45c5a16790d9286ca42ca033bc0cf216ce434a06d01e18c11b9193c86cc46cda33bc19ec06c906db81b8017168b7602dd011e1195e8a36062510ba8324c11b981f2404059c4a33d81a540d96037202e2d676441ca29da1e0f80a306914693233d819f60d9b19c4b04c90dc4d752166c45e08c6505868c1f08cb11b50d1f4348a349919de0cf6067d836dc1b3606e2185203259815e192a8c028aba02c31183d8c30848c048d0299c22f28d1f4348afdd019de0cf6034401b001b36126118520c35873e446192262c61587cba16b22fd4ec542004f13c894a39f222fd216b067ce3e5e0b9091b55ce104c6a305845e46a4494ed61490b8f468fa1a4519de0cf606b5019e81b3615021852346fa2fe317e916b604ea0f830b5b6a0f45f445ad850e02808340a1c6b110dc87f3152667ce1f06171e891a08bca347d0d228cef067b01b080d920db703600366c88721261064b219256a42724215ae3bd3102d0b460a1c050122ee4162a180ce358886e340a21fc81721193ec54945fb82ff817fe060103ab01d900ef007b007bb01f481f5687d61c45913301f16c5c4467345b487d7ab4f978e4867602c7045e50f808d1f4348a33bc19ec06c20360049847e48138b1f2d45af45a703e59287c12dc6959459703e0216380890b57202210221e178c327986689179468fa1a451a4c8cef067b033ec0d9233896099300ad0dc405c44625019a0913c2ae80b0c454b22c801e1581988a677eeb040062bd233bc0d100d6a0364901cc1f2c97e842460246822f28691467b019e80d800d9b09308c290692cc4c5586b3b158237233b81a3e06cc06df045e461481f486252855cc6a4494dc032521b291b2e8f96464b219e419f640625a32902bc0d280d77036c01ac00df086f9479d23d2d1b9e06e9070f0386c6870347a03ca23c6d09c4346e5a300146814d68a46023c2d0a908f84c92143444ab1e75046e464f3140511de0510028903a7c1d760edb07a783d7c1ecc87b4023a0329c09d4436e0807113300f52b41707ab23dad0b0c0ce602d4101cc0f588a7e2293a143814340a1722550efea29003bf9894804c6479721250189ed10e171e85f82289a33bc1ad40db70565a1589192cba24442b854440c4cd082171e8cee06bf836380d983a24093087e0076ca8acb42e225fa10c4c229505bda299c174e8a9f3bdb0b8f464f313a50c420c46065503abc1d9607d8427510db8201c44cc03e12d05c1f1c87da4673016a089d840730f991fbc5080312b03615139d68563e9a171e8c9e6266a17f017f60eab076383ea909d4436e0807113301efeb41707c523eb90b0c0ce602d4101cc0f948a7e08baa50257ef094191aed342b89410401458d81125886a43b704378ee4046d432790b0c0a7e10e222cad0a6406c246c3233bc0cf20d8e036601b681b7c0d6b036501b70614834fd02e2219290ac4866805bda2a7c63bc50648bccd5ca1e651290098c84c543cb2232e1b7c161a251d0f04ed647db02ae630a46a3d0eae076503bd81eee443b4270814e814dc05381cf9213a0139409ce079521e39891e34170fb30ce602871115d13b60a2e0495112110b500b4e03e0b0e847cbc11b9193cc42c223683e5d189e3389467b01a441abe06e01daaa4c9c148e0a4603d3232bd08f088cb065d823dc11b490c66b3b4062437c2373c0e220e2a027611174613a445b43d3236ed11961436433e025381a7612fa0bf043a10f832f98032521e990c68d002171e8f3b61e101f050bf005a81f902fdd019ec117906cb01b8071c6ba244215033e969da1f4858a0033ec1f2e858511468367808b00ba74b74012a425f51059878510ba189435df0b8906f14903372086e724ff51b9e08ca046381bc40df10bc60f82be6587ef048c0535029680a641179468fa1a410d228d264677819e419ec0cfb06db837181aac0d9b03711105c73e444140f0d34c003ecabe65a0bc1005171e85c8425c10fe80fb2b0d6585205781098a87c144a710dd5876a07c6605b828190c92bc69422d03138107413fd05d3a206d179c4cbe5f32d0761d0e92da22b30ce602d410ed00f8cc3ea61e090fbc789f0fae0a640a6708bcafdd069681e1a1e768a1a21f1245e50d22b0d6467b0366d85247db02ae6437b61d7b0e8061484062496e044380f4c864a437c21be51196063406e781ba40e220e2a0380013b08616283e11b688da4455822b81194e39211bc8c9f429b028e80a38b52e162c49a21b9c93fd46e782328118e06f808b508db858d01520738215aa0df0a12e0df50b1a257505896e450db75a940dba82fc42fe8a3e0d96a1d522c1c0b0c33e7196a87c1a1a490e4d873a43a01a1581f051f2e940408f082c58961416a03ed830a4866b0b4e062787db02ae6064945c721b250d948cef033cc31aa1b6850e068140b8f61ba90ded86fa8b4e062787db02ae60649464b22e39614805e806cb23c5d174e8cf60517012659e841e092a8e3d1a0f828f9742d40313c3ed815736879436e03c321e99119615e04262a4ff4ed1c1638ab350d9527c2078643d3247842bc095234a1f1da399f381f050f0c878e43d3216a0145c08cb0fb6055cc2684b0a4037c232590c948dcf031a0d1950e220e2a1f81a33bc09d8095f03570283d1e548a3f6245433421a290c9468561f066856078e458b03e5d138e0a2e049510ccd8630433807952111066601122129e052009cc84be8ab9af9885a7404b83d32232c27fa08da437c21be91b9e0dd6611508c7044382df8089089174f9606f18673017e00b5040bf586b117982c5054f57e2a39da0a1c050c1e7d3c721f5f0dbe06e3c0b7864f2783d3de486cc46cda148819de0cf606e301b8068c632be193e866c68f708de464fa14d814de0a4e02930d668197488f645b5b4349b03c04182c742f59daba2cf9a768e891db0c16a217a42d1c1f34858a08f084a246c0e4bd654d2d83e09d505761a9e0d4e27690401446f2236d0892882f023f32e789c83ef6820022e3d0d6206c2036483718171c8b8b43302167016548596441502eec15b6151a668c858e0f7d425f21472312c189c42d0451f814191c54c1d81c570b8f615ea36f90dc08cef067b034dc0d5c0d9b0535a2e9d0a2c04f0025f212a40ed4931305258fc6c53b43279195ec2b803b521862134c2e3d85520a6b49cc81ab919de0d3e06a381b30174e84a90613012f9136c892a131f0b8f4517813c0853e04be469ba33bc0d98356b46130ba7823722e3d095204a805d3a36691b368679067b0345c0d2c0dcb03488118008f08b7a0d9d0cd782372327982c48648467b036dd0db88dbb4348835281abe06e00373033bc0cf2067c06770352c0d9806890354034ec13ae42650535a1460145e0caf423c2546019ae8611213481da96ac2b3c14a0e08a785258141909bc94160e2d0a3f052b0141913ce8e2a444d14ef8f07a19180d988d9b4367233bc19ec067c06a781ab81b8c069103700353813ae3b8f03b4b09040ed48a4b0283238a91c568dcf037481ce40e88100e1f85a18303104327984668a3f052b0291c0a0ca39f4657a38a924c48dcf030101ce4626e188208dc8a6b4517811e109040556666341d420fc2783d0c8c06cc46cd2366d19de0679067b01ab81b8c06a406ab0372c0d220d3f03701077108dc8c9e6105032bd197605180f79228fc0a4235f1423c2373c24c48739030104c4c310411b9193e8cce02910ed5414d68769428b028bc08f08b7a066ba184462640c3f5afb21ce50c18579683d2b15042900253c83da0a6b49cc81ab9097c8cef04ef41908277013c00a00a33e097d41624324233d81b6e8691069f835281abe06e0067781aa80b1c314f03b5214806ad2bb55131f0dcf037481be01bf4f1aa08dc8c9e4322818d818de064420d8032bd1976051820d8a33d80d220d2a06af81b9014d69327051f814840ed4c1865af8a11e11b9e08f7093121be01c340e2e0301028f909a884311e2b08fba0c08b8f85c7a36f90dc08cef067b01a081a6e0d4f033d0366c8319063e193e89c704e301da50ed4858e081b244381bac06fa1e3521bf11bf48dcf0374838681c3e4191065d218309f2414a0e1041aa8280434e81b361e0f399f0ba74497812f9095404fe0a0e085a85c7a32ec0a30417a467b034e80d520d9b05d3a24bc6bc484fe097d046e45c7a1a441a7e0d5f0372029ad264e052104fd81da9099004785af8a49891b9e0602070d0269c0ed2b1f80603824a827e4eb5e1b360dba0f07864883bf2e3a2013d056c162f05520ce00ce60533014d00efcc0cf20948771a098a29bc0a7238e84807214381d0e874446e781ba40df00e26070f904e462aab41f056d102fd0ed4b3af4623813e41dae8c4f03ba22d7c7efe236e138e09c603b4a1da9626e861c626505ac221d0d9b806b40d803b8ac55515b4314f03b522718825085b1804f077e42870cebd188f048a189c0c4b81fb0c9e607c303e40ee88b5f206d8f1541dae8c4e0625903f4820e8cef0357036dc0c949e0f461fa18811b368c2e067b0fe0c0dc007694657a291ddaac2e3d193c86cc06df0d75d174e8caf45eb8291c0b745b3a171e8c9e4637031acdf04312a02043bad0aac0b5b207401dd1189e0ed75c048c3f8193e92bc49f581c81197486e9051d15559e2a830fd2578bf9643912373c1bae06fc06fb3c6a876d2232c0a10942911b5328c5dcaa1161f8e42ae88198c55611bc86f8437d2373c1bac06fc06f33108852d814c07e3ad64e817e86700673103190ee28586812940a2206021618789e87641dbb8ecaa02a07c1a056a16180f82877103d5376582372498927042a1c59542e3d193cb5c20637818d8174e8caf428c35e385c7b014c64f50284814640a6604a0f13d814ac0981d5d40610f83409420513c4fa04f0ecaa0140eae83a801d78789e1eaa80c2c094204c0f1c880500766789f050e02fc0537009d5024a1d2e0759789f04004237301f110bc04301d8a03a9d811240730ea90b8f4a76855cc192c864a46370d751174e8dbe453f82ee819de0d760ae1040042372f13d0894044c1d4701d8580e407625ab9406285c7a53b480c68c6e05d3a29fc0ac48b3b02e321b251b2c8cef067b036f86ba8ce262ae6192a0b5901560ee214ed202a214383c1e405103df213a880960f7b5a838d5c8287cee5278e43e1a18de06366ba1157319a1a2e390c9486c948b8b5d485c721b251b2c8cef067b01b301b741e0f6a3d0d4b03553c288e871d9d864f300cc195e8c6b02dd02e2d0d928d964677833d80d980dba0f07864a86df21b8119de0cf606db8366c80569e0f610d0b8f46cd8d3759c4cf1c83ac42c5c7f5c040142e4300353de6840c05d582379193ebf7e1fcf8f1107e6a8dd60378037981cdc0e760813011250c408610421e2198808fce9e27fbe840142e42327d26f2848e0248812481d2e0759076f01dc01ddc0779077d02eb80ee2bf79459b0ffa41d9e8986470721c210e128dcf06eb0375c0e7c0e87073b01d086bfc0c3f464da19b86434fda07fcc85347fc53fe25ff1a16198a9cedb1d0d4ff8068b6f8820b0cff167facd0ae7ee811e20f94bf784f928347d1f148cef02c33a908200a1721091c0491024903a5c0eb20ede03b803bb80ef20efa03b8a1dd17f84bf681fd88f1107734161468b6febe11bc8ecf44c32d4e51c1c87084384a373c1bac0dd7037e037981bec04484224a236908fc41da76b4858676d93a243ebb3fa90f798fea8683afdae7e42fdb2080285c8420602eac7efa07715fbf03bad168e07745e2a830fd0c408c2e1fc18fe591b9e0e8718763f938378838fc6d261122193e872807438164419748c5b0665019900c9c87405a0c21ba4702207291c03a11582ccc327d0c1833c4465d2115987f4fc4dfb1416900b4c0eeb5f8987749f908eeb864f21958195c45e622f28d1f4348a33bc19ec0d3706b5019e81b36fc9a3c0c376242d2016983e4414c822f2bf634348a5b0dd124299d7b1c327d0b1c3f4602b52fd481536bc5a1f990188119368c1702bb031e808928cba489b06f1846f21c711c74871e46e781ba41bae0e87037901be40e8006f67e7108de471fa1c810e42872246e781ba41bac0dd70743837ac1bcc0df603a10503c0892bd0e11b70e3b039082a6c2b541d050e848dd606eb837981cec07220224adea831042c1c0b0c30ec1dcd3a241db3a00282d307ef114fce9ee16aefc4e0cf43a2451053a24679d13cf74491b3b11b70719471b2373c1bac06fc037d3c6a86eb01c8495e4443869488e7f47432373c1bb406fc06fbbc6a864fa32e96be28c2f385905480587b4ff82733f00827233f08388838a809d8142224cc13161cbe873147332373c1bac0dda0378837ec0dd8d7fe7dd63e5e1cbe873147332373c1bac0dda0378837ec0dd8d80e0822205a7ace3e671a0e83e797cc485340296029780a623ea303c32fb6c11b4bdcd1ead0fb483d341be11bec8df746e78375c1bb40e5f038483a19e184100111b688da444d011687b9a3dcf46e7837381bdc06fc070f01cf81d0e3dd60e7f8326d0c9c94b5088403ced0c680c471e182383d0e1086e906eb037ac1c360de61b018d16c770e8cf6034c034d80d520d571ee3a27a9140c84e2024a012b00f1c93157cf109c704e301e391e54be8003e0af9bd744889760677219e168b68cef033c82c1c0b0c0560036101b241aac103643e323758614a24f3037d0236d11b4b604044d011680f4c8a0645c5a1670595c2c58206c8dd6039081cc40e820c9b4e89064e846f2116511fc047e13573a860b9108de423321224121e2c1a76b43b5703e32162460e0345b1d0d214d1f1042d1c682e3e7a160e05861b9107c69a0e83e79168e3e41437c21be91bec8df75bab0373c1bac0dd706ed03ced1b9c06fc072f83a1c1bcc070907430d7d40f4c850a1eb7a12e07c8c8b167a0f07c15dac0e89078e03b626d6b08db446d2226808b43d841a2d8ee1d19ec0cff034c034d81a7406a603548355c1b363e2b5ee681e197c4007c1458b1d0e9f0fa373c1c7e0e7f1ee78326d0c9c87865f1001f05162c744a7448f83e1b9c0dee037e038581c3c0718039f03a1c7a8e07a65efd01e197c16be0e1f0601f05411ce86a744807c1458b1d0f864da19396ec80f3b5f00ae8900f828b160e892d69c390ccfc4785207c143c722c583a24b3026bff040045c7a12e07bac0c9b43272dd90221014b5031a0311c1e76850a1ee3a13580a403da41ea281328140c878e44a7012b012b404c5440b22e9d1c1e8545049b01ba413d4882e470d81458086226aa080287425a3f2375c083407091ee4081b8707039fde18410051cbe91cc46e781099a3841098262c100511bc8c9f47952cfc11c1e87084374837581cf60e361ed70206d08cc840e09e8a293c121e05160663856cd13d48c6744cb0176449bc100510740424021301381147e0528050323219179c12ba0800840145c7a172109ac052005032253812b404ac0262a2e9d102c870842ec8103808200dd602ec2206d274a8e36031e011880a2c45b63a1e3c2e464da74491c8c8dda03853c3085838100521923d1a03e0a16140b0c07c6519e0c23c49e6213018528d8100c9c9cff03d32311c1e76850a1eb70f0c03c3412e05366ba2442b0033b919de06c2165f04e105370d0741f3c8b471e928d16c75b23b87467b0355c1b363d3a73e53d53437c237dd1b9e0dda074383a19afac172111b4bd4746e7838381cfe0c9b4327231f80a0a05d845e504c486e701bf1b024326d0c9c8634062381405140c89d644ad012b0145c3107274b3d3603e0ae8903c10d25a162c3d07046d2116813940f2a4f8d8743c2c2c1d0e1afa8326d0f4cb3f4031a01480129e281a160e3d201cf92f0a4139c1e3a798a07c15e838236d11b484015e7ea205c08480462046f2f4351b9e06f106f5073ed111cb735023f0459846f21bf011ec847e08c3acc0444741be11bec8df746e78375c1bb40e5f039103a18738af0ba080288de5e732373c0de206f8046da236939f687304398a39990dd20dd606ed037bc1bf606ec040dad810105e04664487888e8200a23791b9c0dee072381c981cbe0e87040daf0b96ca810490a5a844206bea0c9b4e8921c810e4486e906eb839281cb40df6046da2369106c08aa023325a180912090f02bd1faa8200a11b911bc858603e32e7c9139c09ca1d1221e391e548cee433c219e919ee8cef033c833d80cf806a106a781ab80d920d560348834fc0dc00d4e091f0f234793686f8437d2373c1bac0dce037e037981036886f04472221de3ac236d11b4889a022d0f2490a183ba20517024a8ac343ced13ac116a44630f1ec3d341005102e04421e3d2373c0de20dea037c0223911b688da421c8116508b4046404ed81e9913ac0a162625046e446f21bf00e023c73047b223dd27041189597c19d9e21c29f858f41b251b2c8cef067b01b301a74cfc62882237a1a2e0d5623e334965a8522b19247c855106df21b8576320cef033e035d80d9206ba78a10e765887a3758118ee8161134236e0e78b12a21e90ad707f301fc07ddc29f9a17cd16c7448cf56193e8e1703a2013281974851e6b4d04484923841d846d4c4b188a4daac774a85b10275016383b241d0f0eb6a397d1b9e0401437c038fc11b6856942b522abc106c206e685411e2098cba43098b05b11b2a064e8237211e1116eae92132ce62213ac140a686c10020800846e5ded02e3929b486c943652f01819ec0cef033c81b181a3e0d3e034a01a881b8e04c81deb8ef0408f0881645bb022dc1076083f15d222cf914ae1b404467a16518fc4100108dc86c94365233bc0cf20d1f035c01a501aee0ad71deb8ef4c08f0881645bb022dc1076ef5a0800846e4a6d22e3919ec06c943652361c19de0679068f834f81a8e0d7706d50263c77a20816441d81078107c3bdc0467a1139decc14c414ae136a14ccef3608f08b7677ad043469b9046e423c229195d241001103ceeaa08008b8f464f22079dd8410010ce206720298048f91b7c8cef036482e2958bead28422734618200211b9103c081f02080d37008f088b70467a14c40a5c266a0800883b021f22059116e081f119f081f020882b99165e8bba236914f415af041115bf09d60a010b07668d12bb4800b4d29dab0ee29168cee62193c8a2e1daaa24a8264e09ea429101320195e865e3f773b8e50190f5a82910caf851b95ec8200a236d11b488af0465081b828636059a0e216903c0c34170f913b7b02750ee099f3c1b81098cee0c3ad43da81e1c84e967cf08de464fa289c0a280f5a477fa16c1d42c7cc43c143b774f030ee79db5847410ea0075e03d403d781ed407aa5db60cf54162eb67268b6e892160e11b643d5216196ce42c1c0b0cd3fa14fc1fbc48b60acb829a35939dab8ed68162e30701a2d8eb6429dad25a0b0c0a7e7637360368b705853ebb04ea76a9050c4e813ace45a33b4f854f0ec7056348d80200ced21d044bffc200c1721193e8658066f0e86c3264ed15160eeaae1dfec2b611bc8c9f5a15a287c144e051403a801d780edc07a807af01ec41ed4345b1d9aaecc5d1bc16b80f5cbb20077fa29d90e32871a471b238dd1b9e06e906eb0375c1b9c0e5f038201c201cee12671a5a02c5dd54c12e0433485347435347308010a7e76173ad90fb61e0b85c7a1768174e94a10bf5081f114d0a7e056fa35d91aee8cef033c836f80d94123e2fd1040045c7a32793b4285b9054f01b250d94b48502b1233bc0cf20d7a0362036ac0db40dbe034a035dc1b0c06d806e3848f8746a0816420f020ec0b408af74667817a00c288caf45d3a31d90c5005da0290049895d2432e9405e168208008d27036482e391714867202980e99574fab17e1ad493d623050c9e43508353c0da8149f44f321978303435fd68b21b0208dc8c9e5d5922d981d540ec603bb03d780f7207d107d383df90b4c3ab405c521b251b2c8cef067b033b80d9806b61d5b0e944783c7cac7448d25a0b0c33e60f893aa845838eaac0f541d9a0864854e4aa4416185b38c2b6678e1882171e8c9e5d44a17440ba406210623032ac1d5e0ecb07b501f090b4c3a5107872ea5043b4ba244677283d5d49c14d108cc3e3919de06c23f790a7e06bb1409853f087111656923e48b886c29d43a1d79a15cea09d214179054d44d4014ec930d74d313501d34a37581bcc0e7674ed3433041f88168595a311c1134064e5acf88db8200a1721162e1cc60224230fd0c408442030b0206d0bb084a002f13497838401d04236aba43098d0b8f4339048f91b7c86e14677819f01ad40d76036481b500d74056245c52d0bd15ae2c5f42ed0303908682b7e6a6c11b542632100526a03a43473fa3a191b9e0dda06e7037dc11b6b9c611b533ea0b913a1f5d118e8f87430e8f60ea0d0ae741a3a085d1ca1ec5a15cd16c74063a24077fb42b8200211b9171e8c9e440f82078165e8ae6432f02ed842828caf45d3ad8180c2406390d1b847898aa040082d302d1c0f5434170f7d3a1c42d301ea99f3ce861d0bc2f28633c53694730d28a0f5047420800846e5d072203c10bc043003a803aac67c81d4a74188a1f68573a0443d883dfd41ead2320f54d0ae195eb432174f06fa11b53a0243b7342b9a15a2379193e8a27028a028ac1dfe8a765c9121c65138c0dcf03c8a387981942ae8162ce7be09d404e80f0d11e16a7b39e803bf03c3d0fb287b607d7813a5af9ce6fc1dee0f6707d581e1973c0af9942d89616827439dd864b827ac507410050b9085b10f8d874386ca8064e464da74490e408722472321ba41bae0dda0382037d80e1408db4263210681794129a0a92d236084c470a3a24326e098c84c5449fb48d871fa84b8390c10050b9086761cd22124409240edf03bd02eac1d9e84e904c32383d0e1087094374837581bae0736073b01d080c40b4c4064fa18410cc405b10c9d05c8464fae62d17fc0bff05d501e15187484e9039ca1ce91cec8dcf0374837581b9c0704038401c84098c85b10200a15a50ad49d35611104ea0f79a16c5c8ec12e1cc242c58ee04b4d065d416399a3410050b90b7261ca92124409240927076f81de81dee881a076ba1df971d0395f03b8ae5ad168c05b002d70c9780ee88eeb477322c6dc854e40914cc0a16076d2e56872ae0eeb43ba22d1c696ab25e0583b903855d016c470c28a161cab0eda9bb3a14d814dc780208b0ced609d437a91c0e8e0e5c28ce35d72460f6707d583ced7274853a17cca3a1d0e8a8e8e46e7837581bb406f80375037f8727607c14864ae495683c05a41f3d05b16e853938455d374a83e0ae4c87262325e1c8188239a5cce495168c05a602d20e4091f2e8f9e450b011600c6007a6463f8d68046dcc9780b121f1a0cece4620f54a03207ad21698162ee42211bc8c9f4513814500f64dda2162e08de464fae42d144e051403d90e4300f54a0321c84216987ad416c5b844b4f9a15ce40c411cd2d64252b25e72070f8f427502c6d17ec16156d2cd64c51048cf60348834fc1a8c0d5f06cb01b800dc838d95c740e3c01ece0fab03ecae380271a3e5e0cec07b607d78e36c71cc8f9a42d204c4c3e843bdd0cec1dfa64bc0b1771b908c765cf325e0fa422c1dc59c169864bc07c642c48e2cc5c7416986c042e3a71a0077e1bbd07d987132389d1b9e06e906e701bf0c0cce19071960f3b479d03b5da15c11b9193cb8b2451f814d814dc0a6b5c54814640a3404784657a2de8080285c85c52a249c1dee92d703ba2169864bc0b1702e3216154c8c11b9711a388942410e07408f085190535ae2990b908c9f45d7b87e9c520cf9db5ac10050b908c9e424902498124e0ef75c1c83b6967fe0522026401da9195eb5f14e150373c1dcc8739073f82c6c0c9cb5e60c41388b1a5d388a82750fab827536b58200a172171028491049381de81034381d70a305c8464fae1dd17fc0bff07d5adc31187685a61ba70e769c34829d90a3808de447b21bf11bf68dfe46e7837581bb40e7f039883a38e7fc1c651c6c8dcf06eb01d05bb243b7c1ece932d6e1d040142e42dd296ef68491024902498124e0edf03bd010301dae877e43b8a19d80b62e062193eb83c437e237e91bfc8dcf0374837680df00719073f837bc1d1c0a76464da1939281e0cba44f7031ec08cc11b211bc88f6428e383084630e0c51c548dcf037c01c641cfe381a08d908c60a0d08de464fa23d9115604f847132389d1b9e06e906f703a1c0df207400a07811b11936864e4233218b89d5c28e80c5c34180c9d0a7644f7064e8275016386fa438091c05ae0446face01e11bc848a02440112111b493441bcd37ff1c0038078455814718f6c237911ec86fc46e7837780de2043c089337e56fad04821bf383b696fec852003b5222180890958f137737e3428c84e6414d69c2943572357919de0679069f0352c0d5406cc035102759bcc423182854236a248e851c2b5b046e464fa11e11a3e8cef0357029ad0a2c12d05a0c0c380199c2d700c9d08de5887823d96f5e188208dc8672052d814c0247c939906df236fd0dc086e14371233bc0cf20cf6033e033ec1a4e06a1035881b080da80daf06ab01a981b361c3143500349813ac3798076d2de8008f084821bd4b7a6837e2373c0de20e3f0224a15d82b5414d85afa88ab63db08de56ae8b58514ec88ab0e4c0719847b8b5f46f360ee65bc6b42a856d0de306f281dd23c0a1c970b7b21320ef2cde2d392e0eda5bb383bad168e3760444d2d61822c160f823722e3d0990146b0ef281dd1174e86060a53a7814133c8eda423e0dd9c6eb68b471dd7377103db03ebda15c23791d0e8e8e46e7837680df00dfe209d0676046f2327d6ecc8a27028a01ec80f5485b102c73708863fb66a9bac01f01a15c397c1d0e73fe1ef68b470f7d0b8f5bad8529d176e0bb6165f0496049581518ee3416c46e9edd2e0df08df746e7837681cbe0e8707431cff82c5360e86eb03e590e82d7920b1cd94e1dee0f6707d583ced0fb287c142d88dcd9080288de57cca3a1d0e8a8e8e46e7837581bb406f80375037f9b9542c58f8dc100511bc8e5f4398a39991b9e0dd606ed01be01bf606ec046d2236d115608ae23a509db0286028b81254dc6e49e624f04378a37991b9e0dd606e7342c846f2327d6e068a27028a03b7c0f640f6743db219d86e16b593101903d690b4c3602445b07aa42d88162809d41d0f053b275b527ba1c666d5c0ef707d581f656d9407c15a6d8d9100b6236dd1b72058583a1e1d0e064da19396bea1cfb4e8921e991b9e072149cf0d8c81b9c06fc06eb03ca90f8c8de604e51db88583878181f2eb41d1b2923e79168e84da5f328e8743a2a3a392c2c8dcf06eb03768160e06f80375037f827f6139007cf23e5d168e365249d514da9ac98a20919ec0d961b5aa14e85f328e8743a2a3a3921928dcf06eb03768160e06f80375037f8683c0f9e42d20b8e8f0303e5d0b4c17e81a5ca2c1c0b0aa2960b90b6aa45d782c5d69f4d0ad0efc86761b3c0d36c6c88077142d88162809d436921b3f2311c0c9c874143a1237581bae0de6073b01c8808908c3f457f8569823723279273c36320773251ac0ee8b652469ba1a7127328cef033c814840a440d1f06df01aa008f0a4a7195f33d049dd033d82b2e04c15b2416f6855d0d64c51048cf60348834fc1a8c0d5f06cb01b8009d43659430102c5db34cd7f1a00c18810e748e7743748375c1c5e0e371b2e22d180b4805a60775a44843ba4c978517c35fd0b8d1fbb481c2132109ac33c847d305b13a1f04ea3de7040044bda565c098296f643150d92119ec06a90e6eb3d0869f835181abe354514d70a5b091f24e641b7c86e04370a565c09828cef067b019f02dec86a106a781a980d4014964e6d09d7864f24e786c488d37434e24e6519de06790291034f81b7c06a202640d174657c1001171eb42544bda565c095416f6440b2176810ce099f4350a1a891a8c8cef033c833d81a960d5e035485268535c4324af8c1721193e8bfe05ff83ebd0cec161218751616201d089f2b2b0a2e2447156211bd0b073b810b0702c28161924242739af744eb864fc16157ba4536464dc397d1ccc8dcf06ed01bb0e594578c3104326d39e0193a1f0c858e615b0c9f470f03a1d9f94112508908401446f221b8087010631037058e25c10c47030106608318064e86030660862709e68324a2ed8325411b9193c85bc05bb92058e480c9685c7a1b3068e20d7f058f10db832f0ade85c7a327918d60c6e0657a18905d3cd55d0d988d9b46cf233bc19ec0cfb068d01a4419f4d58a1a34a1341a370b8f58648c9e853b2327d13ee84f8431885ae44ed440391d0e874546e7837581c1c07313b5906415a5f143e08f08236d3676040142e4215600ab205d8440da18c898643759844c10050e080e1b04d52269d0830252e19348df746ed0e86864fa3a1c27c68f1211bc8456047b2149814ec8e3646eb15e4820022e3d14b60530091f24e64279e0dbe437021b8519de0cf6033e034b81ad40d9b14410cf383c1004c142602a515170c35784415812603ffa2b1e08008b8f440b21271108c05e0158f06f8437d2373c1bac0dce037e03799a564546062925b6608dc85200817a253c14d68a2f0aea942885a5b43a85c7a13050980892f5bbd08de453b228ec11ec844517f384e085c7a327961620c964325231b818d60ba74312032bd1b7c86e04371233bc19ec0cfb068d019e9a1dc2e3d0bb81de55a16897b8a3d8498815cc8412114d04581a9c876b1383e373a0e128dd706fb08db870721c210e128dcf06eb0375c1cbe0e87073b01d08221014b518770d6a435b233bc19ec0d966a051585056521541a5fc7db19e8c2e3d150e0bb61655157232f10c6b03252100108dc8b8f464f232bd18d60649431302fd9154e0bcf02d022bdd2d9c842004830291c21f446086964d25a12ce46d61ef685ac0f7d0b2b45952313c45341614ffe413a9a7c431ac657c2d5893d4161583843279192c864a4625142486252c5f99f2a29bc0a72100e4ad681d151d1c8dd606ed01ba81bfcd23a171e8c9e4677219e919f48cef067b033ec1b6e06e006cf0783c192c864a431303129853c18985d3c11391bbc33b919ee93cf4677819f01a6e0d4f0a53a3538a4d410050ad2856a42ac925a85af92ae860d026a91c348e1b46e781ba41b9c0e5f0707926787072d1e03844313c324c2d6c9f0c783d86b41001171e881645d3ac290fa2c13a877bc78181f2eb4b51a0e8f9e88c12039826327274262c2e3d3ed80a7e0a7e22b190bb4d1c6162e77022bbe13e61c548e2b46e781ba41c1c06e824590c9f45ab9101820022e3d29b814da4565a2b2919ec055102a9019e81b367cd268fc193a08008b8f4565a2b290a840541040b22a985d3c2c6cedc425982ec42e3d193c85fc05fd8d1d11f14853431bb0d1f4693233bc19f606c90371048f82e341d091bae0709098d0cde14ed0a37049d09a786e7837581d0e0e7661d9219a0f0908560214881682f48ba7870704c58ad78ba798a4a18100800b149453f81589107e0816440f0ae686270312d8a4c181418961982083c233e0c08060518a4b4568302814684cdc33b90cf48cef067b01b25001c2e3d0c9486494ae982ed831643b180eec07d107d381f513e608f7e4ac487c4846f229d914760a37047b22318a1b427991a9e86a84677819e40d9806dc18520c968693011a1685211a612be0a4b09bd042e4201085b821c0481843313ec8603018a0330431b8aa1c2d1c3b4252fe135c13220df44fee162ecd1a08688dde0800846e4e508715823c42e3d098284c04e67a24bd9fc4cfd867d4186026f416b89fdc16b9a0bcd05c0f7c8b470f030f7b8a2d87419a07a1be11bee8dcf06ed0397c1d0e0e8622b712be046d22328228a115922b70e5f4398a39991b9e0dd606ed01be01bf606ec27f70c7f04658a0f829008e01129e1399091f2130147301b8219f48956067d836785d3c28580a181e5a384032ea0a18cf3a080285c84262a1319096204b02481064e464da17c893642c5d856c2c6c60f2c3ae0e98b3d842d30a51914fc0adf46bb235dd19de06790366035acf05c80c8753c16a40b0c325e4fb6014d03c101f80171d06a6035493b4820022e3d3c1014b60260a69a0260410d11d2c1721098c91f02793058e046da4d1081341001171e8c9e428c013d1195e892f049702e9d102c84a90613209c83180193925a627da146c126242b708fb99a1a2c1c0b0c058419958ce1867128cf606cb01b800dc8040142e42ce690922049204930249c1dbe077a19300ef799c821ec81ece87aa47ad213a86622b34544370cd003c54ce3109d43346583f153d87d581f05670e3e5e1b360dba6683335366c90400464f298cd3c1e8bea05f701b311b348d9b4367236792e900cef033c833d80cf80cfb069701ab80d8406c906db837180d4806d606db01a441a7e06e00360833e81716864959a0333b8200acd6816be333019a60206d3b808aaf037e24f5c2b4c2a5c16be333002b5238fd1b9e0dce52b709ce03c72c4d119ec0d96037001b919a0437390dd88dcf06ed038fc1ccc4ac609d4c2b616be3330089315730a768783c64b43279651e31f805c5acab4324c263c0cd031ba0613820593f1404a8063ba25ed0b3867a2289415a60de28de646e7837581b9c728e0800b2d3420101040082232e519802783d17d404bc0366236691b368cef033c833d80d920d0e035201b581a7e098f1989a7fec5c5c136964d626de080287b207b3a1ea91eb484ea05af8cbad1c7e872146e7837581b9c0de60830881b8390a37586f343279192c8db7436e236e919de0679067b01a181a7c0d470366036f80da00d9604c78c99d0bc28c0605c5ac9a8657c10050ad292b2455790028200a444846f4cb783c1e3267464b218100db894c30bc306cc46cda33bc19ec06c906db837180dc0328f0c9305560a020569820022e3d193cb2ac0f07832591b6e86dc46dd236ed19de0679067b019f019dc0d3e06a38352c1afe06c406d5836f81a5e06a806e3836581a760816441f010781076083f025f2c9c417168ba7593fac7e02d846de208008c9e4366236691b368d9e4677819e419ec0cfb0364836dc1b8c06a4036b034fc0dc00cfa064b21925102c8bea025e020ec1716b28f03340263c184e26de193c8b8b58fc11ea85af8116011b686f9437d21ba41bac0ddf07138379809f08449428e043c85c7a263c0938931754d5a40bc14ac0bd604eb8c25d13ceb0f6422882c7859fc2e3d0b92049604c784c5d53568a47184f066a0ffd8291c26e42e3d3c1e0ba7464b212a41b7695eb097d3166192ea1618ff441dc5633e9e0f45f502fb80d988d9a46cda1b391b3c97480677819e419ec067c067d819f81a4e0d2e035701ac41aec06c2036481b501b5e0db706e301a900d6806d60348834fc0d7206e006a701b0419f40ad702750c53c0ed4840047db23f1d0fc88fca47e5a1f9963d684ba19092c88d1256082b04130c6b4181c15ca193cb2194625032f81896065e0a5508e7d093884340ae50c9e4657a291c14d684f0024e214651dc432790c92863418fb0c81c195e8a470667829ad136c8997131f0c9e4328032ec184e31f804c7852013f1409b6428c03b69147e239f4507223dd6aa414680c0a19821256092e18dd01da51dae8774451b8116016be08db4d9d84f88200211b9193c8fb744bda3f3d0950094f03f4a205915540eda44eb83f590fb887ec47edac6d80c92863418dd01dd163900eeb4635832bd19760b8b45bb011e111ee0a360535a28fc5aa8283a0aac0b56095e23ee91f7c8e3f47ef23fbc1b9e0feb072383f9c0ad807f11f770544059522e2d0b382c7e193cb1a518d6818b1195e854411dc2219808a020ba08008c9e465f01978473e8866047da20a82b94327918960caf4523829ad145e8ee23830077458c3213a8629e076a45af8c640192c8c47062703b5d08b008db4d9d89f68200236dd1b768cef033e033b81a7604c1426021260ee2c6f40451a04c142602c5fc0ed489cb629f040045c7a3279095204a805d3a1b311b368d9e4677833d819f60d7606d7836dc0d720cfa064b22b5c102c892e0415820980c58865e0ae50b8f48bca347d0d2284ea0677833d81a6e0db706cd8c53c29209e0f03b52325909808bbf5bbd31381dcd042a2bf104e104e382719829c1da90888230f2d790dcf06eb01bf01bccc45a171e8c9e4366036f9853c36e919ec0d7e06cb02c385c74327919dc867a4677833d80d920db7037022b38275312f829c840392bce269e1b361e0f38630a6f0807251c426f4c44c6258100e61d9073c5887a3768110e425e622624f0480721bd11bb4073c2a7b04e214d7048e03bc30ad864fac470622632ea0b908c9f45d782ff817fe307e0c3d0448492395b0987623a1d61fc8dcf03789247846f21ce50e788dcf06ed01bf00de8124711ed040045c7a19e81b360816424d0ba786dd233d81b2c2e2e11bc8e8747472373c1bb406f106ff056c0224436dd1b74b0a14677833d8148e0a4606c70365816f62e2e3b38327e3b6430e446e781bc40e721db84a26124c837e03a1c3b7095f3249914fe1d0f0c9e46dba1b7119de067906df0371c28f632be0b6c23da171e8c9e468fa1a451a4c8cef067b033ec1b6e0d9b037101929192c8c4b615130a44366236691b368d9e4677819e419ec0cfb068d01ab80d920d8f034881b8019f404684234ac2d0491c29ae193c851a028ca48f836f2c2b919f6347a3942718a4678307e0aa423a1d2b1cc212189c0caf46350ba792790dce85c7a17d80be82e9e1b74b097467b0246893dc14805f30af9006dd245e419ec49ee08dc8db746dd233bc19ec0d1f06af845e488dc38390e108dcf06eb037380df80de63b810837094d041a11ad0c6e0c9505f65f3107454747237581bb406ea06ff1dc0839ca1cf11b9e0dda06e71dcf872fa1cc51ccc8dcf06eb037680de20dfb03761db8825c0bdd109c2053402988271c138c2f8118298c18960c6b06003c5304387b3b04383ca01e45818c1860608688de464fa289c0a280a2b07aba10e808880c1a04dfac1104d5410050b9084910249024981dee8ee643b4a1da908740444060d0186009a889be4a118e1a82e42327d60628bff030083ead1f168794478da10e8088829734447a29bc0de28dcf070f09bf822216af8200a2379193eaf8903ec03bd81ecc0f7707d301f190f1c8f2a421d01110111e86f143792379d1b9e06e906eb837380df807010382838780e4c0e5f074381d280e000e1b071d039280e900e3717e68bff90a6c0a4f0294023d9197485b6060f019990af4848144d5a1660106e7e66080288de42e42327d5fd08c36030d032e90bb0851e060f026ad128c0bca05e58206d0ccc857842db02be811ec8462122f2fdc09c10401446f2327d1476051e047b232e9470c8b7f11c901098a5cc29d911bc85c8464fa28ec0a3c08f6465d28e1916fe2b7002310337d160c85f112dd05c8464fa29bc0a722f9903eca17e05f5404e044a70be800f4cafb704bfa125013568c1e0307032e90bb08cdb05f30b06864f234dd1a768cef033e036f81b760c964325218d818de0caf4312174882e42327d19b4061a065d21761183c066104d5a2f2c2bd410050b9084b404b50206d0bb0860e2cd126aa193f0b8f464f232590c948c4e0625818d818de6f82171e8d1f4348a33bc19ec0db706cdae0297c38be143c44a9441e4c9539086481860201c30fe17ee077903d883ea91f148f1a4793a10e8534484440537814e42b5a223e5b4a891a05350296814be053217b18bdad0f62bd665ed287505eb32f59450f81d780edc0f5e17632d9c820022e3d091c0e9703ac83b780ee00eee03bc83be96db4bd1917ee075603b201de00f600f7603e901f585a7c917942fc0347d0d228cef067b034dc1b362ec029212f2c579ca13a8139c07d8075703b281dec0f6607bb83e981f542db80f1d040045c7abcb85a7e07d8075703b281dec0f6607bb83e996db43ea947f63e2a5d9a84ea1768217e05e322f2257688b8245e20aa511f152f1d578d854e42192100e5d7f2f1057732e0987c52bba56fac3a994678153908648aa40201c2e0b54d10aa7d75fc2e3d193caef2469ba1a711a768cef033c819f01a3e06a206d5036ec5dac0c9657730b9dd5df22edf08bca19442d828bba0c0d07c4519e054e421922a9008070aa7d705c13050980ae3c176b0bb985ceeaedf43e22502d21922a9008072a9f83b02b7f92a7210c9154804038553eba965cee917947ab21e2521922a90049504038553e3cba5da22ed208bcaa9447ab4a9443e24a9443b043e3d43ee29a25b830eae076503bd81ecc0fa607d501f6522f285f8068fa33bc1a6e04c1571e04c0820022e3d193cadc142fc0b8ac5d4a8b9f02e8017f00bfc0656065703b1c1e348f4a48bca347d0d228cef067b034dc0d42067a026027bf4a544100108dc8b8f573ba102408140896044b823a811d60eca47658201c1d6c8eba5741813050980849604a7825581d6e8ba7430c01b311b368c3e4677833d80c040d070350834fc10d64b221a6e869c4677819e41a7c06aa0342014052624086b031b01320e23c1001171eae091725234dd0d388d3b434f233bc0cf2067c067d8347c1ace06840351036ec1ade2e3e064b219295ca8117943d221e3118de06380ba42125845600bba02b22267d1556840210d7046e45c7a3279144c0789479fa31bc2e90849605dd099b8260a13015c782e3e1720845e50f6807894e148f3f87d381e9138521e321e9e07b922f3040045c7a347d0d228cef067b035a81b6e0d9b0ae9832590c948bbf05ed02e9d14ee053c0ac90400423722e3d101e0408042f0217c08ec08ee075583ab91d5e0e9a474f2b83c098284c0424b0253c12ac0ba7474da1b310c300cef061f21a840c04723e1a769c47433e018d91394b7742444b7c208008b8f448f83b6c0eec14774a4e1179864b21929189c0c6f174f0400423721128112e0eb643ae224a80982939209e50b8f464f217f00bfc29a61e3507d8075703b281dec0f6607bb83e981f5407d9479da1e9922f285f80a692347d125c0cef069b84c182548ba785c7a8cf02a7210c915480aa7c244407d8075703b281dec0f6607bb83e981f5407d9479da45e50bf00d1f4348a33bc19ec0d3706db8366c098094b6451d0f1f43ed03bec0fa8075807bd03dac1f5c076614412403c8bcc45e51a3e86914349233bc19ec067c069b835a80cf40d9b0f04013050980a93f05d3a8d18b91ca9a114cc0a570297028580a1c0a1b02860b65d1dbe0f6743db219d809d48db6080285c856a4212440924092703bd03bdd1dcc877e476ba3b690cec04ea16b7a22ac5afa2d5d053b21c650e348dcf03748b4b91c4e062e09f308de464fa14d80a4c0a4e047b21bf11bfc8dcf06ed038981d1c04f943170cba846f2327d5ac2853602930293809f08e26438a2373c1bac06fc074381d2545fcb57414ec84f84969071a846f2327d1474051c16aa028390a0c8c7b04631488846f2327d1c5687164374837581bf407440703023d91974888756e12d3e5a870e07516e0704871328b70713cb4e81f1e87c64275019d8862c3ead1f5e86760275234d9553a14e814dc05385a2f05c853c605d886670caf847babf28362836d818ec168212d6142611bc8c9f437e03a1c5a4ca38211ed040056908c9e864fa3a1c0e940cba463d9860962fab475195e84502d8b0400464f2a9e90b7404320b628caf864fa13a8139409ce03ec03ab81d940ef607b303ddc1f4c0faa03eca3ced0f4c8f2a43c72b06d0cb00cbb03172cfa85c5a1b2519de06cc06df05b39174e8c26195f04015639a10c410de043902230b2dd598888c6166d823590df086f946e781ba41b9c070103820389c1036891744fba20e80b70094a42ec82e2d0d94aab2433c836a8303432791134045807cba23ed1a4e86944695233bc0cf20cf606bf836f80d940d87036c832bd171685ba0aed02cad0b2c854118af2c67163d2226822d48464046d223ed0b5c069447cf219e454f406ca171708de42e08b21908b00f97564c845a958ce08f64232023690df88dfa42d70373c0dd20e8f072701cb80e7005c0164ea15d00b028582455b8c3783332a18515d40ab70b03046e42410231808f08d1f467781b2459168dcf037c023690b5c0f9e562f8b8b8200a37380ddc081b441d2c2c82372b1e9090408c6023c223591a3e86f846778373c0d920701565f0401446f2b19c11ec88d646fda11908904b14910f404420443845a858ba2c67046b2116811960f9e562faba7846f21be10df28dcf037481bf00e002a9a11ed046e55360c9e846f223dc11ec86fc46e781be01c4c0e7f046b213e90a08193208008401446f222390de286f246f32373c0dd20dd606e701bb80df80701038001be8553408f6424102318122e88d642dc02268115c0458040da3e5d10742c2c45c5a1b250d948cef033c833b80d282738102d046e423c240611a3e869144958150819de0cf6069b835a81b361e0802b2225f90a9c094e08510401446f21721193eaba346e7837380df8070103930397c0e680e8703a5032e9199c0c7b15f40adc011ec88f7021c822ac111c86f246f321ba41bac0e27037d0235908b40464040da103857e485b8066fa18640bb08c5f26190400423722e2d0d928cef06770347c57488816443d84788200a23790b90887a02210221c088c2abb08b50206d11ec840e047b8af3d08b42bb84379237990dd20dd60713839280e6c074115552ac38200211b90b9095c74ac922f98179c0619066fa4f880b700f9e45c5a1b2519de0cee03400347c1a5606c4036d020593f8611e20b90aba8437ca37dd0dd20dda072501cd81d0c2aaa02bc215300bb08619066fa16e15d3cabb457488cef03648b8b9537846e8237223790de206f806ff838980e3807240396039ac1cfe2add15a2233bc19dc0d16068f834ac0d8806cc15c1a21e80884088708b5023d911ac88f7022d0232c08f09cc71f3d2b814437888e846f2327d56c22b284365219e419fc2b6f437421ba90dd20dd6038101d141974ab70142508f6846323878200210051036888e441d0119008620816446b224ac113404580417215087cbc1005171e85c8464fa18d018f60c7e063f832e91f3c874443a2aa1610dd20dd60241023180e0406ea03988245d103685d842dc020e80bb208be05d3a15442d041721193e86c91594231ec18fc0cba43a221d150dd20dd6038101ba80e6205d8462f8acb4111c886f142c22318122e85b81717040142210221c1036916a26190401446f2327d55542b0f065d21d110e8a86e906eb038ac0dd42b1342210221c088c081b447b245a811ee2aed1717088e44378a161118caad611bcab01421c8111811ec88c605bf8245d0e048e064374837580dd00716557308de557f09dd447b423dc1156048145b502e2d55da2af00b652223908028442155da206d2a263a5a3f320a9a462f89f7823721038111c88d6443d0116811960f9e45bb011e1203086904254015480cf20681108f040142e42327d1bf48dfb46ff21ba41bac0dda0715839a81d2c06ea039883a3819748c7b15550aae4111c844204438206d22d408d6555d815e10a981d4142ec2281c0c320be7457f0cdf82bf02bec66fc100510de081b42320283d11ac84f60c9904004364a1b2919de0679067701a882598205a0b908c1f42f1064c864faa9a80fb28f3b43d324324552026aa1545a28e814ec852612792a98821c822acb10423790df82370447b21bc9087208ab02db124a838ca38dd1b9e0dd706f3a370846f2327d19748a4e1278a373c0df8237046f3a375c1c6e0a76428e023d9110e08c6470d086f0893046e464f216e816ec0caf46df21b8919de0cfb069383498f96c347c1a56090e08f105ba05bb1205907aa19d90fbc1001171ea9b3453b814f014f60ba603a883af80ee00f4f03d401ee40f740f7607bba1ef0080a0b9607b7a13a854162a50486529a2878b2a74454042a4842fc03de90cec12213b81056446b5235ad0d6c8d6f4677819e419ec0cfb068f8351c1b7c0689034a01a881b0c0d5f034f048f8098284c04495025382194046e446f232795432088f4218810e411ec8482023c2146414d68a3f0ad381e49148e09ae0657a26790cbc08fb45950233822a411b911bc887a02220221c0f2488f6447b811e1148c0a6b44cb813710c228d220c040c1a078b2a75110f40444044381e4953f686fc46ff2373c1bb40739074704038ecfc237911ec88f714e88a7d10bf023fb1ef5046e464f215911ad486b646b7235bd19de0cf6033e033ec1a3e0d4706df0357c1b76069e023c248f809828a460535a1468132e0caf426e23338199e23f7432503de90ceca582536829cd0447a1bc51b9e0e870807235a846f210c4087208f64241011b9119c23fb07bd233980bf01bcd02b2235a91ad68cef033c8347c0d1206940351011e120700519022a08fb8a9706fc94c8a2fdc0ef207b107d523e2909d410ca52fd040046770351c102c84a8136f079c49e987eed309e13061834043a0fce21110110e1d9f446f21ce50e748dcf037481bf01c2c0e1b047b21328147626aa08dc8c9e54bda23bc143e05100288828981d3e0ebb076d83b780f600f6643da011c408e806510f8c8f5691ad0488446ae770252e0875903af01d901d94876042750432907ac3068087415f4187d293a43380296c0a602966477703d780fa40fa6507a87c48ecb8a5691df40f6a03eb084103ec41858187e9221039ca373c0df87702247c939909e7836f90dc086e14677833d80cf80d2e06b50366c3c1004c142602a5151d2e075003ab03ab941ea3a9a171e9c31149e8a4fc174ea346093904004cff8b8f820025309125c5c8e080288de42e42a295091c0491024902498124e0e97076f83bb80ef40ef7477d02068175c0ee642750a2c50cec290e03b4a3068087404d4470d2386d0e1c8dcf0374837680df80e87037901ce81c96157e4447a30f9110e057e047b216d82bcc265851048cf60348834a81abe06c806cb01b800dc828fe05c5aa3411b9e0e2e038ca8be823722379193ca8d146e781bc41c4c073905c5a16e051880478447b8146414d68a3f066b032bd197628e0047b2221c111e8431047da226813ec8c470931218083104327d1bf48dfe4374837681c3e0e960747032e9185c1c20066fa1da918f623801db50b8b4237232790b7028c4023c223dc0a320a6b466b032bd16f68cbb51810c9e524902de82e7829ae166ca2c2472223da08dc8c9e476ba28b814d68a3f066b0121814ec8caf423c232ec11ee28fa459e1dfa11bc8c9f437e038f80e4c0e87047b215701974888706170b06924201f601d5c0ef607b383e981f5607c653ba214e814dc09ca04e703ca90f1ca3e9079daa20919ec0691144183e5d4c921c3a532428af5156c1001171e881642a901591151e8bbb05df12629440284786cd87820e18ca19838749c314e43034dd0d38869e467b033bc0cf20cfb06cb035fc1b0c0d6f1424a15040ac88b8b543529c782bb48d1e193c8caf45bd23568218888e85f7878210d988cef0364a849846f217211d1e0666460d8176138368731445594848200a23791d0e874547472373c1bac0dda037881ba81bfc081b447b211080872223a171685b8508b07d942fc26a8820021005171e85c846438a0244fa28e8743a2a3a391b9e0dd606ed0376c0de206ea0398837f8503c1c3a469ba1a7919de0cfb067701b301ade081645d3a20e8154c0bce040da15910bb0886f0457014f8128e1072080084014237223790abc1e0846cd236790cf20cfb0340833e8102c883a02540206d45ae086f023c2223911ee56c20800840202a1024ac4fe49e08436621b3919de067c069381a840d840daf036089cfc2bb40b2a4595a850418ae8412028d099f820022e3d38749c31469ba1a710d3c8cf60677819e419f60d0f0695035181a940d7f0366036180db00d6f0ffd89cfc174e85644aed012a417ae0b2a4595a26e942820412052b099f8200211b9171e85c8464fa9ed438748d374677833b80d0006cc040b22e9d107404a805e702a9845ae047851ab223dc0a320cbb11c0032e90f4c8c7b4f290400423721721193e8abf02af078210d988d9a46cf233bc0cf20cfb0361036bc0d020cfa040b220e8095022d7023c223dc49bc238011f9a1e9919760cba463d89e0419be861913c60176118be064c473fa373c0e0a04b62fab08de439821cc50dd20dd60383038ac1bf604b6047b22318284c100511bc874a474b2373c0dd206f10374037e8103688f644378221c44743279193ea6ba45e709b094e6e8bef02fc078210fb286cc46cda33bc19ec06ae036481b501b8c06910370084c0467810c9135387e401f3c8b8b53a6216e00c0c8cbf065d829ad19748a3f030c818f019be874a516a0e96823723279193e8b8b45bb016e808f08caf465d8498919748c4747270a2e14d7046e45c5a2dd80b740478496801140086423ee4d50a6f342a089aec426022de086489c551a6e869c469d21a7919de0679067b033ec1ace0d7f06c3036581ade0564538e02aad45f68b8b459ba34782a903e792bb405ae031f02ca9188e326a08008c9f426021305296c094e024a01260092c0f3b43c7228dc087409ab460f032e90c3226f9040b212a8095007a647952293808880a7642702508c38cc100119dc8cef06b501591108c8bd2171e8c9f45d3a1b311b348d9e4677819e419f610c90697034dc0d5c0d6a036101b241ab406b4067d013010982894e136da9aa9365c10010f1c843a13652276c399e092e03d32205918fc04a80795211101496088f4ac7159a84cb25d68200212710804041404158159115569f9717170f97532489af8455a99224c90840051650b8f93520c9f864fa9a854d5c26a602e42327d467810c902ec21764455a26aa0fb30c9f5353843244d508cea06738cba931987d9864fa17e00fb28cea06738432465d417214c8e86021329a992d0b908c9e464fa26584cfc85f80f0421f651b368cf60370084c0467805d84864817881836064c465d219b819bc0cce063d832bd0f4c851a11c003ca9088815b449e3046e446f21721193c8c9f4e18a33d80d220d3f06a30357c1b2c06e00372099641e76a130119e043240bb08c1b065d23338195e851a0330229ad18940a3f124901f6508f0a4f1447b8373c0df825e411ed0b8f52b8a7eed0b92062a11d804c882e423e5d467805d842ec878184c9222ad0fb3078e4307233d82fc078183ecc17214c5c07d942fc098cc455a85d9115e891700bb084c14a5b01e391cbe8494079da10e8146e0dcf070d09ab8d7225d004ae21af74b9b996c846f21721190e2504109804324467805d842ec8956d4b7a0f3b462f88b784b7e078e4e18a33d81ab60d5f06cb0975949e28dcf06e701bf00e22237043792379d0dd20dd70713838dc4bc68d37434f233bc19f60cee06a581aa81ade09d612f7097f014ec89f7427ca22acafcc23790a6c051c051d023d9110e2386422d02318118e07a647cf225580c74140a0800840144a387e4010368f9e441d01544102c85420ac90887494b0c9f4e1d070a41e5487a64525829d90a2c0a3a0535a32e949240cce14950b8f464f22e9d0d988cef069b8130138741c2904a703ca90f4c8444052582e2d2b448dcf038c829d90a2c0a6b524903358525410e8146e941608008b8f44ed895c40f1c843a12ca82e9d298406cc46cda367919de0cf6067d834dc0d5c06c9036a037180d220cfa026021305181e049404970205909500f2a42220223d0de286f246e781ba40df80e1b126d214584d5c5f5c11bc86fc11b821bc90dd20e1b12c0813010982894e02548255809280f2a43d3226ad14961436451d904d869ba1a711a748cef033c833d81a3e0dbe06d50371c1abe0d96060789369145e05182dd3046e45c7a28b83862892a067b013050d220d5f06cb01b801a6e869c49cca924819de0679023c21b300d500ba751870b8b87cba16c018bc0c9a431a094781e76a54603c7270c54a26a51b467b033bc0d900dae0370035fc0d8806d1058f2537821d09505115e04494ac7251c8200a94e11b9e0dce037e08dc110368de649a211e58378a376864fa28b83862892a0acba33d80d38939946af819e40db02522465d832e918f60c7a03d323e7912ac05511183859e864f232bd18ac0522277504580e0f854e11b842e3d1a6e06b106b50130109828bdb0495958385c7a2e9d0d988d9a4677819e41a6e06b106b501a6809809c3a0e14888f84af412884d5c2fbc157e1e0843662366d19de0cf606a781ab80d8406c9036a036bc1b8c06910370093b90df88dcf03788112510de8dda4982078e4607810e808dca1300f03092701f2e90c90fc803e7949b4a4de023c22dd85c5c11b911f40a3605179dc6823722379193c8a6b451f8924808f088f7047b22e2d110e0cd60447a32bd0de28de7465d819811b9e0dd7031488e191c6e0f3b451b93d1846f21721193c8c9f44cb084c03c0c0f9748648925d11ee0519047b229ad17168887051f83358195e8cbb065d292700bb0a4a5079da24a808a2062913d50c9f462f819310cdc0c7b03d328e001e54952e2b670e5f47332373c1bb406f14669046e464f211e14924249014d7046e42430b8b828d08ee0657c100108dc8c9e4483811e111360b8b440b2335808b82dee0800846e52092203c10bc085f047701d400eac0eaf040303a9909d423fb03ac217e038300ea7486502e3d48b28602060d018281d34a45b45e709170174e974803662130519de092a0350836bc1b6e099e464b2146831648af4e3b417213b54176248960e9b430c01110187c8739439e2373c1bb406f40447a21bc087404392b8304d6122001d3948588616061f21ce50e788dcf06ed01bd11b8490f9457a52da171e8c9e4de808a34098084c1425482e9d298406cc46cd233bc0cf20db7064b213c018961c8b195f0b8f464f2276c482c238d42ec86f40451a04c04260a12a4174e86cc4677834b81b5e0db7024e232590c588650028d1c75851d057851d1ea2dc0e91046e45c7a327947f48b6603bb03d780fa40fa703e222e2d0d928d964677833d80d980d3a06dd078200982a3fb03ea27830b95c19d907ac8ccd0cec04ea46f305c8464fa1828182e51be193ca3564f0421b311b368cef067b01ab80dc016c214d7046e464f224a8145c139e11d2a237c47aa8bef0f0421b310d9c8cef033e0353c0da823be46a7018190cbc4ed208dc8c9e4e18a70e946ac8cf6069ba1a7127748d460677819e40cbc099f46a581aa008f8561a11bc86fc0388838a811ec84ec2bcd0d37035081ab812f69fbb44d70a6b823721b311b368cef067b01b240d221f5e17170b8f4e1d234dd0d388cef033c81b300da00ba7424b015042f0c11b9473e1e080e18a70e919ec8d7208dc86cc46cda33bc19ec06ae0348911b867b0366cf044327d19748c67031e064c85bf92f6865d2305c0c5c05b60ccd160d2dd508de464fa170409000ccb16df0b7f122f0c9f438083a1c122e8b7f197506f811ad052004a7829ad273204c043572561cf0448d3446da43160a3223ee080288de4923811210884088722250dce037e1db88221081b8200a2379193e8a27028a03d5d14ec8719471ba373c1bae0dce06f381121089284420437881b8348844689ccc1bd11bb4073c3b3f1da90df9046e464f270c5390c0cf60657a1a441abe0a4736d705c8464fa2ff817fe065c0a9c8c3e83140b2a820022e3d1a760d6e02602130517b6082b0ac91d941a6f05d8472fa1cc51ccc8dcf06eb037680de20dfb03761dc0820022e3d462a891f020201018172e05ce0a3ba3bed1a6e869c469d234ed0d3c85f80e0c033bc0cf20cf6033e033ec1ace06b206cb036ec1ade0a8f0325263082b248978459e0f8f43db03ebc09d48bf62a5c387a193c8a2f0228829ad13d48cd603149227864f219400a300a6b42908148016f68c2a02a8818e82f7487dcf92c18202f0c32790a820564517a013051a6ea2e522e5040045c7a2efc093008164677219e119de0679036101b240d680b2a45c5a2cdc555c34dd1a748cef067b0359c1b2c16ba15570e1a470da373c0dd20dce037e01bc8edc411b9090a0484108f0dcf037481bc40dd00dfa3b71040045c7a17e0383022ad515808af4098284c045df81260192c8db746dda33bc0cf80cee06b719fd864f234dd1a748d3b4677833d80cf80dbe06cb036ec192c864a4312178585c7a1780177c5cfa171e9bd0114681301452a22a344ab888f9174e95870d63040045c7a89e4102c8cee467d233bc19f606b106db83678151e064a4b8e0ba785c7a35a91adc8cef033e01b301b76170b174f046e464f234dd1a748d3b4ba4233bc19ec067c0caea36381abe0dbb03280325938aa0cbe0535a2e2d090c2dee171ea2710260a34ed2e90867c05ed036ec32541001171e892e04158159117b60ba743662366919de067906d7836dc0d680c96432522aad0c588b3b38c90b8f464f23da80fac05ca05cd019480fb48f8e4ba4017e02ba69c1802750130509808db7436e236ed09280cef033c819f019dc0d3e06a3836ac0d640d6e0613888f8219488ee08008402042315838200220592db0892b04970263c0f3c8a370c2fa570d147e087a022201370795c2e3d193ca1da4338019d80a74221d42e8817480c420654076581728173407da4287211c910d22fdc0f6287ca43e221f5110921ea01eec0f6f480722c6c864c88391d8c07760ffc9f30909c8809c4414a1b10ecd1ff9058b887dd0bf021a2020022e3d0bf01c181015886b9102c8d6a46b7a33bc19f606cc034f050605d3c1ed81f5e432a0a1c07b607d782c5c865487ad0a1c07d407bd01d981df67e2608008b8f50f2a29dc0a7814dc158d21e2476301dd8ff44877842721f8950d9876685c7a2e5c2a0007663f1304004237286690812040a02250113011d6075e076381d901d96208e10d9287100ec2a1c610e0a54003c0c1d9a0a1c219e0ecd17e8453f04358365486cc0ecca1ba4f0421b3119de06c92fd121b6435b233d81b2c5fa215968a7e0f03076182fc21af907a876082fc0868837a02e3a171e8acb456522a3d0d6286b24677819e40d98069c05d3a2f6c2604536c171e8d3a035b1e20850b014301d74a1790eb9040045c7a863d14ee053c03dc81ee80f780ac646b5284d035b41001171ea129448f012400edc0776077781de00ef8040405cb884e5190e21374533014b8142c0a1b028601db142bc3b5a080288de42d8018c008b012170327239fd0e808e8646e781ba41bb406fc03940389c0e520df702362231811960464047b216441036851c0a09059a8237213a841ea1e0603b923b9d14fc11820bf422b190d9286ca4677819e40d700d7f034481a881aee0d86036c084fd428221004597a2c7d114c8a9e023e1e07864f2197862bc53f113360a9e03b423ba9146e78021df6850e0a41a34dd1a748cef067b036f81b2c7d221cfe874146e7837581b9c06fc06f31db885c7a32794136862106230195019540f6a03eb01728173406521079a11b907f2112908c21439083484010824841c4208a10003e6284483c0c1f6a080085f8064b25d201b6e8dbb4677819f019dc0d6e0fc78816907f01f69420620f51f1d210003e6216c09a1c5fa122de7ef2080085f8064b25d2009808dbb4423019f01adc2b2a09d40b1b3e4b0ce60298029980fb484ea41db0c27137520a0420028349080405401070a2198415c9fbc42280361d264a23ee41be82ba15ec2b5e08dc9fbc43612361919de0679068f8359c1ad606ca023c22b192bae2e2a0800a0b70f0301f3114fc1fbc4361236191b0e8cef033c833d819dc06b8034e035ac0d0a06bc040b22b190aa00846056b825ed15be8ade4266086a8200211b911be20a34677833b81b1c08165056878183e6429f816548d86433c835ac0d940ac645c5215480aa02dee0d841e060fde07cc87c721620f92c2a780b72167a10f626ea11bc8c9f458b87f8c3eba1fe80ff588159144e051403d9013a8411a8a6640c10400503901ed90a1c05f80e0c07fe4404e1606101581e29102ca07946b5235bd19de0cfb036601a78385a524208008aca4565a2118403284c04abf86cc9019029d91eb48719471b238dd2304203906e7837581bae07ae472f81d041cee05ae03272764c64dc296c0a60123e49cc836f90dc08cef067b035a81b36800a4040a01c4533013a840629182101c881150800840202a102b2d158c8beb0f0422aad29c0366a08008b8f4ae20205929c28cef03660782015948acb4553015045d3c2e3d3bdc14ed0f0402e9d0a822b2e2a7254f60b604de6405a9e061f2d05ba065d8caf8f92878187c3c7ff119de0d3706b51f8f8677233e919de0cfb069b835a81b3c800a4038850e07c7a3ebcf2e47fe440108cef3ff9040045c7a804015948aa6042302e9d09808bbe2bed0b8f46b5a35bd0cf20cfb035901a78293a2a3e1a6e0d6a10012366d19ec06e03e910b8f4f040788c09808aca45ed8ba786df1f4882372121443f410010d928d964677833d819dc06cc069d01ad83c100acb4fca813051056205a1ebc07d20f2e07c48fc4a7cac3e6086c94ac39f8085c7a327917ee05fc05fd02fec0bfc07b10fcea2b6809d404004fd387f210d9286ca46cb233bc0cf20cf60677035dc102c9fa807d7214380bf07e563f8c887a3f451fba07d723398bf44154816ec08bb02d022439108e89fe18ed0a7e1655092a293f0b8a45c7216e014b61fa946778351c09b80f27430c01110187e873946e78391c0e4c056c0b050d760f990ade8200a10382442081b4221011212a7210c90378a4f7483047e587c543068087415f40c4105c845e58a9a859b8b2b82751f258200234e80d6c04c044230aca82d7115b8200214380bf00acb441584c182901c998fb6078203f001f484fbb236f90a800cef06b50acb85c7a1b251b2c8cef067b033b80d6c15af0565a29fc5d3c10013e908dbe4370233bc19ec0d3706b5019e83ed2205a1b3694ed467b13ed820022e3d15968aca4553021180980897e45330178029da2e9e16f411e23e841f300fa787d2108008dbe4370233bc19ec0d6a033d0366c102c9e0832731f4846df21b8119de0cf606b50366cfa3c48f85c7478203e888a8615970b8f4f041e09820022e3d0d928d964677833d819dc06cc035b0782015968aca4ac281540174e8a86102d0a7e0f0307ca82372327916cc2e2a11f611e21b9e1c0608dc8c9e45b301f44171497023c111ed70864854e424988e5f4398a373c1bac06f106fd9db882d887438e85c7bb93de40f6b433b013a83dea9e0845f781b311b3c8cef067d8341c0d4206d4067d018180b1004014f6b87bf1081c081b4f7e81e251834109c0c4116280995092b13370400440b220e837a20789460d0425031041ea50b1805b13a610ce60f07a29ad27641b32171e9e1e0f4b83dad0cec1e8d03d4a16303d7c1ed54677233e919de0cfb069b81ab81b3c04c04535a2e9d0952079044e59ea483762404ced9413a83d5004c1426027b350d988cef03571ea5820022e3d0b908ba74e0e82f3812ae0789440b230682bb8892e0ef0a1ce50a92536209d41eaa4677219e119de0679069b81a840d5c06c9068701a903bca0a6b43c4a73502a581d8645ad077807adc7a8809828d3a467b0357c14d69cd402d89d868200224bc093004960797220590f128a37041d030682d28577219cc0a6b43572357d19de0cf60366034e81b741e0e2921040045c7a3dad0cec1e0a4f24079683cba04ea0f3ca34dd0d3c8cef067d81b301ade0ba7456522b2d154c797a08008b8f4260a13013cc48d6a467781b30174e9c1d02548255c12ac078943c8220591e7e892e052583cb9146e0b1b021d17d2820022b291596884602a108168583813a82a72767e171e8cee467d233bc19f60d3706b50367809808ba7425482f6c0f208aca44e582c1c0c301539187f05d902a0878f10d3c8cfb06b782b2d160e04ea09108774c3b32188208008b8f4260a1301296c0496024c02efc1e5c8789451b8273c183408ce0f13233bc19dc0816441d012a02d2814730f210688036102298597c2e3d1a6e0d6a0260a1780565c2d183c3285a802d3077bc7b5c1ea50b181e1307b5a19d809d474c219cc1c8703c4a273cb0c44c405c7c2e3d2e368bbf192d1e0815971e060f591585174f1deb171f0ad715bf05b027171cd1171f06c94ef48d968535a51e45c74237918fe08cb02d70326d1cfe874147432373c1bac0dda037e038d81bee046c453b222acafbc4e2c3d642faca89413012b042b2a17de0beb174f0cef067b033b81a367712171e84960260a17684cdc5ab8797477513b420f564c27076e10de286f446e7837681cbe0e87039e124c8ee6a1ce50e788dcf06ed01bf00de87702187e93d4030881e41136c84dc4254087e862b8b2f825408168200211a508d0889e249d0401446f211250890844204438480440dc2bfc567c100511bc92470224a1121320c23da1b9c86ea46e7837580e720745249911b54e4e84c6872fa373c0e72767e080285490250074c4567c1005266217220b0805b917150c3f4e4f86208a0212e8861fa40e8310474b864fc305c2c1a30fe1dde077c09cc9483867786aa8eb305c882e4237390dd897a546e7837680e720e7f0733030fd0c9c9d64193708de42e42327d3a608a1f0513814501454075003af01db80f620f6a032d032dc247c93cf06dfa1b810cf20cf606ab01a983ac61d1d02e42193919369d124390a37581cec0c3f431022f78a55c10050b908e5f4398239991b9e06e906ed038381c4c0e3f073d039fc1c560e7e0376015a90ad2864e464da17900be206340633a276c13ac1d35077fa74f80f409d41040da213c109c141a08028837045704f882002100509f805004643212a80ab208164207081b8200a46d5098c893e0427881b864fa74891cbe873146e7837580e720e7f03a2830fd0c40864e464da1988875c172139f68dcf07438745d0e82874246eb0375c1cec07222361064e464da44203a2493c8187f05c842b5273d02b4c7418200c10051cbe91b3234504014e7da373c1d0e1cff43a123a1923228dd706ed01c881bee46120b908c9f4327273c864dc17211c7e0e7f02b5215a50c9c8c9b42f2017c42ec4317c0c5c448a0b908c9f463d831f8895c1001171e9ccf4e7102e9d294e895604970281908bc205a08008b8f42e48177029ae89ea42550114840b42e3d1254139e0a53a13200bb4527e399407d945af139082f4017a828041001098084c14255024b840b473040f6c0b5f28430b76121d0dce43762373c1bb40e66239f0b5e0e55030fd396c8dcf037c038fc1cfe056a43272166046dc37381cbe111f493e9ca08200a1bc41c7e044842b5215a5152e084b1037073946e7837380e728e7646e7837581cbe0721394108b708d1125908030c170305160d8200a1721127c093f245d094f136d120611ed0b8f44a784e7812f689d602ee014010bd02e9e0800846e442f0217c4cf432791abc06dc0dd70a6b8e3d0efe85c7a36f90dc08cef067b034dc1b361c314260213051d3684a925870e9f0963a70c519ec357e092c13060800846e45c7a327910bc085f074da711c098084c1425481258174e86cc467781a841b6e70f2171e86242e0904004237236dd0dbc8cef067d833b81a3e0d1e023c211a508d0889b249d0b8f464f234dd1a768cef033e01b301b7c0dbb0657a32590c94862406370ba7864f234dd0d388d3b4677819e40cf80dbe0351036ec195e899e432f0c968260a125808008b8f4260a1301125604a902541c21833d034e81b3604c1424b1c1d86e781ce461fc10d0a0a41001171e84c14260224ac092c0956025505ce85d3c30bc26f4373c0df0236e171e973b174f0e070713025284fbc327935d089960ba006bc834c40400423722e3d379a840a03ac81d780ec808e60de806fb037da8cef036602e9d32cc04c044a702f6812ac04a9032523ae91d6e8dba44e58292c19ec0d5f0535a14580c3017b246e782c5c0e3210ca14ed1a93171f0b8f464f26f7119de0d3706db813010c948c9645ed019a418940ba74657a366d19ec1b82171e8c9e435601b30174e996602602255809520a4a466b0b8b8435899e85c7a1b252e2a365a08008b8f464f26cd514ee0a7b03a881dc00f500f7602028203817361b39462383128189e07984db506e05147e0a560dd682e2d0d928d964677833d81b7c0dba0657a19a4325411b9193c8cd60657a36f91b7e86e24677819e419f60d37035081b080d920db7034d03498098284c04595a2e390c948478424a0253813fc089a023e02c1c0c6808f703d0a25792faa89ae06e7826791c4c07390301027dd09d410c9051d157e864f26dc817169b780325219a0195e92d009d98dbe86dba36e919de0cf60a8c2357c965411b90d928d974677833ec1a3e06b00965047882372327911be1b400da3233bc0d320d4706df05460195e8b8b4365236591b2e8679067b033ec0d120d86068d834e81b7406b00595a13050980864a4535a2299199e063604cb811a112bc890609b90688036101b2416568b8b493c88a6823723279090c052409d38b8b89878e27826c090e864b21b710cf20d861655046e45c7a6bdd32cc15970260a130132c2849404958253817b4095602548255c1d2e075003ab011c011ce0e9e43a7219291d368db746dd21b7913960a4b0677833d819f60d160356036f81abe0d96068f06c1436168b8b42dd1b07864f232bd1494051a14d70461023416b8864f2311c18940caf45c5a2e3919ac0b070535a14580c3017b246e785faca7ec2e3d174e86cc4677836dccbc42e3d0ba205d2075783b2c173417480b808130512545e6234c81ae4475783b2cd2ac100108dc9ad4422501130100e1a99436e236ed0cf2067c0697836181a7604c14d4d05968200211b9352e84080403011c011ce1a9946dba1b711b748dbb436f233bc0cf20cf6033e033ec0d580d7f0366036f80d120d2f06c30357c1b2c0d3b068f0130509809a9a05c7a2e2d35520ba7449781780165e8b2a445322c7d167411a2171e8c9e42e4825580952049c4d4ea33580b740a6b49308277c2cb43279195e8a4a275f062629590c9643131a2485c7a68d8351c8cef069b836dc0980864a45ed1978864f233b81afe06cc06df06a18192c9a662acf040045c7a1b711b748dbb433c833d80cf80d8606cb034ec1adc0b8b4260a130134e0081644ab82118174e85e002b219c78200232790828082b0595a2cbd163e8c4a21af092e0b918ba78325231a8cbc432790ef81483469ba34e91a768cef067b019f01b7c0d9606dd81929192c8c4a2f0b040045c7a68d8341e8b9a0cb30130509808bda04ab819291b6e86dc46dd233bc0cf20cf60677035fc1b7c0d8606cb020590828082b05c5a2cad165e8b1f462516bd829216ce820022e3d14ee0a7b03de01014172c1a24436e236ed0cf2067c0697836181a7604c1424e2313c595432790c948c9646250313c342c049c0260a34dd1a748cef067b036f81b2c5e16193c8d2e4697a33bc0cf20dbe03651785820022e3d33cc99fb0cbc236dd1b768cef033e033b80d980d3b06b702e9d098284c042f0012600ac88846102d0b8f464f21884188c05ca0ae9a5d201b6e86dc46dd2130519de0679067b0347c1a5e0d8606af83658080099d008dd0400423722e3d193c99c74310831180b9415d34ba4036dd0db88dba4260a33bc0cf20cf6068f834bc1b0c0d5f06cb02e2d0b2c8b2a44150127108a209df023c21218535c666832f08dba46dda33d80cf80d96069d8130509808b8e420022e3d193c8db7436e236e919de0679067b033b80d700d7a06bf81b100d980dab06c3035f815ac0ba74587218980bc00498059522059163e8421025402118084405b902be254642d0411b9171e997846dba1b711b7686de4ab9a33bc0cf2067c067d8161019dc0d1f035c01b300d120d7706c3034ec1a3c14b2056b82e9d0982892f0313017800bbc04980597a15c908f8229a171e8c9e4325232590c4c0c4a05d3a1b311b368cef067b01b24bc342e3d132c195442e602e6832c28d3b4caea19f018940dbb192d0b8f426025ced17b45432193c8d37469da33bc0cf80dbe06dd832bd18d4192a171e8c9e4bcc22e7817ee05fc05fd02fec0bfc077903d883ea9194c079c4c23233bc19dc0d1f06a38352c0d540d6706c70275809d419344583993882a80aca82c702c6c1efe98dd1f15040048648403831c00f7f4a9c86410322a0f8a4c92013050980892b040b212a027a83c9e08dc869c469d219e419ec06a206af83658303c8b8b428b0267914d68434024304788200a2379309c18184926214701cbe8e66447b2373c1bb406f10376011250890886f0220081b846f228fc31f00f8a4c27049311cbe8dcf037881121248e048a11ed04004c79820591256086730a318d80260226d81a748d3b4793a33d80cf80a4b06cb036ec1e948b8e45c5a192913fe8638045d016105bdc63701f148586053f11758c51228fc318098d44254012a81e4e8a4b1e950400440b224ac0a8404c1469d234ed0d3c8cf6033e033ec1b2c0dbb06b7819290ac88acb42c282aad16762e2e0800846e4260226d81a748d3b434f23c9d19ec067c067d8292c1abe0d9606dd835bc1e948a6b4325227fd0a320638023c222e80908081642e3215080b0a0aab0ac90401423722379193e985f428b0147014740cba4c3c2373c0de21887023c2120811ec8dfb46eb01ba8089284484437821e8103684410793a291826e4100130fa08164c3d813010d388679035102679086211261256043230a304a80793a11102244100108028dce03a5061a8098284c0449582059107404a8040da3c9d10de56e21a748d3b467b019f01b2c0dbb05c5a19290b70063406170cdf8200a23792fa495ad053b210e410de071946e7837380df8081b447b2110022441305099c92c90d3906fc48c9037ed1bfc8dd606ed01cc41d1c493208008d37035081ab81ad406c906db813050980864a464b212501256094e031a0311c2f880816433c219e90cf20cf6034d01a900d22180607bfa163809d417eb0a9c86040303c8516028e029ad133c89fe021885f607a5453fc14ec871946e783a1c91141be49fdc53fc14ec8719471ba373c1bae0e87073b924c8237228fc14d68519023c2601c09b80f274a9c93d48bfc046e8237213a82fd00f8a458d85fac2fce8a3f029b029ad0a320478424105fdd090a2e2e11bc84dc0793a18600888148e047b222ac087209f74447a5628713c40392f6090c71d0f0586171d046e4be583c9d129e0f4a4be88137114ac0a4604cf211e1086208f705c722c1c2faa8dcf03788449846f21bf0209a571e2b5a112610f409af0535a14580b1015ad089104d604af227f814d68516030c053f8bd941001107408460254012a81e4e8f4a44e58292c2f6017b642b2229f82f443e2a1efe8b8e4583841789ea438581c3c513e08028539080723a1d0e8a8dcf06eb038980dd409f74457081b86e72373c0e72188211bc8aca4583811100c3015a00adc252380a128439209b0b8f464f25d20098284c04495825382f068cef0364836dc2ba6064a464b22e9d18940d9b467b01b80195e8668171704004200a2e3d193c8cee0362036380d98081645d3a20e8108c04220254012a80c420622062303be81ed407d6032901f612ba68f2b47a722cfc0db88dba46dda272c14960679067b019f00d640d8606cb035b81654974e07c72151915948b07030c0111009c095b8470fa21bc0dd206e81037046e45c722e2d2d708584046f8b7b85c7a34dd1a768cef033e01b301b7615d3174f0626024b032592bea13060a3432be2e4c10021b3c8816467d8cfa85c7a5c3919de0cee068f852c90d1c8d1e433e033ec1a7606de2e1f046e45c7a327916cc17220fa904c14260224ac12ae205a2e148b8b46cb233d81a740dba2e1f05ec0ac90b8f47af81ed0258e86ae46afa33bc19ec06cc069d036e8174e970b09810b8f46db855f117b4192a08dc8b8f464f22d980fa20fa705c5a2e9d2b0e1b26171e96f34677834681b6e15d305d3a366d1b3c8cf6067d96f58a518b8f8348833e8a5942e3d19dc0d1f0366052c9174e8d1e4ae9a33ec36f4573c2e4454605c5c1001171e8494024b024ac13ee88164623833b919f48cef067d836dc1b3c12d1192d16d008dd040045c7a17441d5e0f1e4ae9a24ac276236de1a3e111a064f236f81b940cd7195f08de42e082bb90af088ff16df06e0440b233d833d4291c657c11b9193c8a2604cd878982dd1227830c09be8657a16e85c5c293865d436dd0db88cef033c835fc0d120d860aed022982cb418604dfc10050b9089cf051b85a950922092603bd059cc4d3c59d02d06168c0200a5a502bb8900e4743a1d150e8c8dcf06eb0375c1c3406ea03860599cb34c10050e72873a46e781ba41b9c0e1b0ae3081b8b3685771201c8e8746e7838fc8664327d0b820cc616df05c8464fa17040c000601032c854f50e7486e9070d839281cb409aa4577221dc5b7c1648b33438691c368dcf037483a1c0e7458661cec8dd6039090cc89eb86fc8af689aa84a309ab843b081b8b31a3e5916be51662c3e161845af81e692ca4900e4743a1d150e8c8dcf06eb0375c1c340739039881c302c12187a080288de42e42327d2bb8952c039ca1ce91cec8e7746e781ba41bac0dd7037e038581cbe0e8703800386c0e900721071b829d92c5004ca04d52269d10ec087702510206d11ec85d84231014a40ab408d6465d22b3d13de0aeb0ccd08de464fa293c0a5008f6465d222ac10ee05b6090306f8437d2373c1bac0e87073b04038aee45858201c584e0e8a8dd608c3919a8aee239d91bac1187235512ae482208db82e42327d185c061628df05c8430b01860afe42379193e8a27051583d5d1834043a058d826a92ba81882099405d8425109a78afb89da842b8816829308f6864b245c069dc223d0e788dda0de910264a9c837580e6240ba28e6132a08b013ea0cf834ee0b1006160c3d043a135511361c3508c6141f1136197506fa24e5073a493589a782da12cb8a1c04c68713a1ba41c1e131a1834058c0c410b8f464f2311858fc16f016ec2aae120c11e224d61cea171e8c9e431081888324c17611cbe873146e7837580e72074508070c3e871505098250821d84d5c53b0677410e81834563611bc86fc0a27010051b9c0e16070f0206d09924f1e0c3004440447a1bc51b9e0e16070f013244dfc221c47b410010b0c541a0de28de746e78375c1d0e0e372b270b17022201860187c94b409c10e16070f13f38715a1c590dd20dd6070b81c409f9c1c441c5404ec141d09c7049513f085178219847dc403853b41c141c5404b60a130e1e46e786f184d5a223d1c3686e90de506c94a90a33bc3664275c27941614153e2b2a151e15920d3c8cfb1adf0c4b195f0cef1a6f0c9f480713da8200234681a5c0d370234a130112fe841404e3849c8a6d8dba864f22e390d928d964677833d81b7c0dba03252325918d40c4a195f1135098485010228a551611b49305209b04004200a2cd811961261046b22268115c0b2b440da151098a4389c27cc10051cbe8e6646e7837680de20e0e037601125089084c5492404c688071060846584cec46d440389744495856f416e4154e167a1cbe8e6646e78376898cc1721193e8bfe05ff861e884e109486f324d1046dc1f051f2e8b5f2867040142c7044d40892904910370dcf0378844886e721ba90dd88dcf06eb037680e7207450733102e82d6050e0262c1001171e86c946cb233bc19ec0cee035b1509866786148237232791a3e0dbe22f7141f1b9d06e90dd105511595040045c7a2a980bd808164325233b919de36de2a040ba742fa02b2915968aa602a00816853f817d8565c29fca6fc397d1b9e071914ed040045c7a29f822ea8b8e453d02b5d0d928cef0d7105c8464fa17880cc4319a1b9e06f808d906cc467794e185c7a1b251b2c8cef067b01b301b740ba742fa031bc32541b245c7419e435a433980bec0acb435b233d81b2c2e3a295238aa27ba17621a6e0da604bda1301125e17e608008b8f4533845e51a3e86914677833d81a6e067a06cd852d8102c8ba7425514b7833c86d085c7a36f9297c1b8215ae2b7a19de0cf6069b8366c296c2e9e19be850512dd0beb09810bef293710e5193f14230e730c4a0cc104004237211a508d0844e044f14928627849c82f105d88a4f0b8f86e78e7f82550816869b8369827e005f909830ba742fca1b3119de369a145c266e290c2a3a0bc01306283234de125e1306125e149644bda27e84ebc2e3d125e09e645db04c1840b222d823c42e3d282e13061bf486fe43748375c1c3e070c21fb144d197509da09f305e005db84c188b308f6820022e3d123e51de171e84c044bda177024e433d86dd4312c0a3019821b2e8cfb0d61040045c7a247812f63b3a0c3005880c3d0e1f43748744865d21761265c1d161b9e373a193e876a43bd01dc5255c858c071fa1c851b9e0dd60743839d8201c0c3f4310230bc81cc37581c6c29da0b908c9f45ff02ffc1f2c8f8b4957216300e42930e0c3d04c909bd0a4f11ed08f64747237686ff423791c7e872246e78375c0df80df6047b2115846bc236d11b4845622ed0dce43752373c1bac06f806fd9272870725008384c1c441c5404ec0a0d05c8477b83d9c1f560f9747cf2155823c2140423e505064a0e86f8864f229580a300a06431b0caf86e78e1e82c504a2423c24ac61b9e383a1c1c8dcf1c55040042080207c27a433bc68fc255c26044fc0a0ac375838842fb85d3c18140a34267a08028836041b89f7864fa19391936862e21fd0f374495078c85c7a32790bf80bfb056f0f8a871fa1c891b9e0dd706e701bf01bec4fee1b9c8dcf22150401446f2236911b688c70465023d91154206e099226ee19de06cc174f0b8f4260a17a84bdc1b8091f4114047dc30b8187e873946e78391c0e4c056c27c5051e134f0640197505be0b0112bc49ee04af127b049aa1b9e397e1c7e9136201d0cba46170c3e872fa373c71fc33bc1b7c48fa0c304c020f08892a0f3908de42440a768677219e919de0cf6035701b809c9c2f1c2534493473b41005137e884a09bd0401472fa39991b9e0dda037c01bb011b488db42321207869ba1a7119de067906a581aa013ae279a14d68cef0d5d081646778cee828c0a6b83272326d18b60c7b19750cf61a7505c844b3126e8657a45c4364c27a91a9e86a84677819e41b7c0d5e2727094f0290028b81254097b469ba34e919de0cf606df0357c247c29ae0d5086790d390f6707d584d0d08029385193f0401464fa4de41ece0fab09a1a339c19d40cba4743a1d151d1c8dcf06eb037680df006ea06ff1281833b04d9511bc8c9f4513814500f6404ea053b21c651c6c8e3746e7837581bae0e5f03a0839dc223e0b17187f12ff064da1721193e934345ff02ffc0bac0cb6027504d35187684fc039ca39d91b9e0dd6037e01cf80df41272190d0e5f48e62373c8ddc1721193e934345ff02ffc1e968c3b473b24d091bac1bea23c24a0211bc88da446da1190118c0456090788f68200a17210df08df646e78375c1b9c070908daa131909640966248104a00bb10dd60e6308de464fa289c14544b62098c893f0bb10a1602900a6b867b0d2a834481a500d440d7706e3823ed133e8ae643302105809e211521c1c06ec24590d3e06a392f782070816841d08168887100e84a7814804ffc2fb8968c1ba437cc375873b4375871b4251c4fbc1f41169c1f220e8a908846eb1187833c8dbf8200a236d11b488aa0232081b82c50c3f8200a39fd1d0c8dcf06ed037380df80df72503098f09b5063c19bf040142e4247a40ad48569454b02a5c0bb08bdf061fa1ce51b9e0dce103705c842b5215a50ab2055808d501761178c18820b90856a42b4a2a58932c1bf1241e8dcf0465110a8797a18c008b0064e427d21d010dd2389e17d42e9e08dc8c9e428c81468902c24ac4cfc18c433341464535c19e4351413204cf411b9193c851002888a6b824b0ba7889a84979223290c61b9d0e864898914e82c5126882c6017210ad4856942a49265895822d28169c12900f91058a094685c8895604ab43e84163092344aa064fc327d168e129007cd21628254011aa08cd046440c9c910808720c3a85578461d0ad28dd603912393c1cbc0e7603a28375c1bec0742046d2442021a890e2187505c842c504a240ad48569454b02ab82ec410051c7e872246e78375c1b9c06fc06fb047949044485423f0127c080310430e85120024110d5f14d705560acd046e464f2121016f404684657a45c468d4479488cc369c1b740bf6191f04c6424f05d885e505d883748e1b82c5049500aac15a6236a9232098d05580bb10c0603120660851b0660820022e3d14f62c7e16ac056a4200a2d5892c4152840dc15a923d20a971037057144138a8e871fa1c851b9e0dd60743839d88304117040b43758390c1881216a30fe0dd2070009030418248b0439089305480ad5084a1037040142e422ab8155e05d84250081b864f219c40ce432be11bc8e0e4384a373c1bae06fc06fb023d9118e236a080285c8424f024ec0bb089671037040148daa13190964093e10370b8f464f21730173432be1254279a162e41821b9c86ea43762373c1bac0dda039c81d141ccc41820b1441820dd8901306e721ba91b9e0dd6073f81d14894410050df88dfb46e7837580df006ea046da22bc40dc373c37e411e1195e8d26467d86e2821b08f688fc0236923ca8462037e243f01b9e0e7f225106f846fba373c1bb40e870743112888948568845f8a0682e4213a4236a84c6461fa12808de419a0657c17210ad2856a42ad1129846f2236911b6846221eb0401446f2397d0e628e6646e7837581bb406f806fd81bb011b488db422b022bc11ec846210370b17236d05c8470701ce48e0c10051cbe8e6646e7837680df00e0e03760236d098c841a10370620461fa46d5098c8bc702f805d88200a1be01c1c08da421311b5827510c5827484c5832f0c0e86e781be01c7e46120ad2856a461fa188117be0bc60bb10401439ca39d91b9e0dd606e701be80e42413208028e5f47332373c1bb406f8071f81bb0826410051d0e874546e7837580df00e3f0375104c86e787398200a39fd0e848e8646e78375c1bb40dce0391037dc826410050df40721046d221382b4c35a90d6c8cef067b0347c1b2c1179171d047845bd0caf823721230123411e2118e23da171c8ade486586ca8657a33bc6df419f06ddc36190cf21b2a0a5429da1ad686791b0d0401446f222b81156444a1bac37ee193c8b2e43612361919de067906df01b70195e86360c9305c848978c9f8200a23791d0e874547472373c1bac0dda037c01ba81bfc44ea080288de473fa3a191b9e0dda06e701bf01bee44ea080288de472fa1cc51ccc8dcf06eb037680df00dfb03760236911b6881b4463910986e78e8784650156411b490440ad30dda0465104283272326d18f4063e065d231682ec42a582ec41721193e864e464da316c18bc10de19751107193f110f103705c843272326d18bc439a14d68a4608f10401446f2236911b688c7022b022bc11ec881b46fda375837543a1d21f88dcf046381be046d422a847b443b464fc1ce51cec8dcf06eb03a1c0e82064e464da316c18f432ea099226fa11bc8e8747472373c1bb406f806ff10dd822b08f6846f21ce51cec8dcf06eb01bf00df44376193690ea03370cba82e42193919368c5a05ef05d88327243880cc432ea0b90864e464da17880c78176211ec845611b70c9e4362036f80b3c85ba195f067906c30b2b8200a1704084808ca0231021380b802c1a19ec361e155e2b3e0cf235de201c8e874844242c51b9e1be2080288de4857a397d0e628e6646e7837581bb406f1037c037ec0dd804484224a418883d41721193e860a060b90288200a429446f4100511bc9096484e01881187e906246eb01be820808e8747472373c1bb406f106ff011210892842420eb0401439e241c51bb40424037a0448884404181080288de439ca39d90e788dcf06eb037681b9c06fc037d01bd083e4100511bc8e8743a2a3a391b9e0dd606ed01bc40df006ea06ff011210892881b4417810d811ac890f11ed0440046b211f847b42dd823c423790e728e76439e2373c1bac0dda037e01be80de808d642242112508fc044011ed0de60221044883102410061fc100511bc8739473b21cf11b9e0dd606ed037380df806fa037a0206d0892882f021b02359118c23da103688db441b056a8200a20bc083208db42b5237d91bae1c8a1bee236a115623da0c2c05c8464fa17610c120c2e19750c2e060b8cba8517024a84cfc23791bcc0dfb022421125110c043811ed09c6203505c8464fa1881187e8c16030601761185632ea11bc8de606fd838d81cec04484224a1881087004d2047b2122853b41480129e136a0800846e47b303ddc1f4c404a1bb4399a102c8478433d233d8348c327d0ce80ceb1975040142e421319098a893b024f012c0096205d8440da39991bb41bb2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19735 23830 == pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116 ||| pos 121 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116 ||| pos 121) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19735 23830 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 23, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 5 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 16 (by decide)), (sz.holeEC 17 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scIncC 5 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 6 1 (by decide))⟩, ⟨(sz.scPropC 7 0 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scIncC 8 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 8 2 (by decide)), ⟨(sz.scPropC 9 1 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 10 3 (by decide)), (sz.scPropC 11 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 11 2 (by decide)), (sz.scIncC 11 4 (by decide))⟩, ⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 12 3 (by decide)), (sz.scPropC 12 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩, ⟨(sz.scPropC 14 2 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scCapC 14 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 15 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩, ⟨(sz.scIncC 16 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 17 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116 ||| pos 121)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = false) (b48 : f 48 = true) (b56 : f 56 = false) (b68 : f 68 = false) (b69 : f 69 = false) (b72 : f 72 = true) (b73 : f 73 = false) (b76 : f 76 = true) (b80 : f 80 = false) (b92 : f 92 = false) (b96 : f 96 = true) (b97 : f 97 = false) (b103 : f 103 = true) (b109 : f 109 = false) (b116 : f 116 = false) (b121 : f 121 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 92, 97, 112, 136, 138, 145, 146, 153, 160, 184, 193, 194, 207, 218, 232, 242] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 46 ||| neg 48 ||| pos 56 ||| pos 68 ||| pos 69 ||| neg 72 ||| pos 73 ||| neg 76 ||| pos 80 ||| pos 92 ||| neg 96 ||| pos 97 ||| neg 103 ||| pos 109 ||| pos 116 ||| pos 121).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 92/2=46 by decide, show 92%2=0 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 138/2=69 by decide, show 138%2=0 by decide] at ek; simp [b69] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 146/2=73 by decide, show 146%2=0 by decide] at ek; simp [b73] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 160/2=80 by decide, show 160%2=0 by decide] at ek; simp [b80] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 194/2=97 by decide, show 194%2=0 by decide] at ek; simp [b97] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 218/2=109 by decide, show 218%2=0 by decide] at ek; simp [b109] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek

end C5Leaf

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]
    simp only [List.append_assoc,jumpsRun,stepRun,lastRun]
    decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ,jumps]
    apply congrArg (changes (s 0))
    unfold tailSides
    apply congrArg List.ofFn
    funext i
    apply congrArg s
    exact Fin.ext (by simp)
  rw [←eq,cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, true, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b69 : CertH5.Sinz.extAssign p w 69 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (69 : Nat) = CertH5.slot 4 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (4, false, false) (by decide)).mp ⟨i, (coord (q i) 4 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b73 : CertH5.Sinz.extAssign p w 73 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (73 : Nat) = CertH5.slot 8 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (8, false, false) (by decide)).mp ⟨i, (coord (q i) 8 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b80 : CertH5.Sinz.extAssign p w 80 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (80 : Nat) = CertH5.slot 15 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, false, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b97 : CertH5.Sinz.extAssign p w 97 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (97 : Nat) = CertH5.slot 32 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (32, false, false) (by decide)).mp ⟨i, (coord (q i) 32 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b109 : CertH5.Sinz.extAssign p w 109 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (109 : Nat) = CertH5.slot 44 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, false, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b56 b68 b69 b72 b73 b76 b80 b92 b96 b97 b103 b109 b116 b121
