import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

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


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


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
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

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
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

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

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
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
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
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
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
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
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,true),(59,true,false),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,false,false),(59,true,false),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,false,true),(59,false,true),(59,true,false),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(31,false,false),(59,false,true),(59,true,false),(26,true,false),(41,false,false),(55,true,true),(7,false,true),(37,true,false),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 118482109776551452418818180) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))))) (.fork (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316511015053)))) (.fork (.fork (leaf 97316511015049) (.fork (leaf 114908697059465) (leaf 97316510998665))) (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 47830836371463) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 100615985488007) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 31337759301641)))))) (.fork (.fork (.fork (.fork (leaf 31337759285257) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069837))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 56627600613383) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 22542605918217) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)))))) (.fork (.fork (.fork (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 61027123585063))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733))) (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 134702322573461)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 135802505322675) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 35737953443865) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030286625992909299906) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566992417901034094726))))) (.fork (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595131529)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 121509793800333))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028197556295) (leaf 61029271330887)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 1712209)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843385361)))) (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 48933972254741)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 47834326425623)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7181459523) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 62129856946257) (.fork (leaf 70926084186193) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727329300565) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554793) (leaf 136905775554777))) (.fork (leaf 136905775456441) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8523833451) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4227389))) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4325717) (leaf 4342101))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4505989) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4440491) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))))) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4489661) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (leaf 4440541)) (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4407791)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))) (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4407807)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 112160387203096) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 100067235512366)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 116561923440716))))) (.fork (.fork (.fork (leaf 117661435084876) (leaf 14698512460)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 117661971955796))) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))))) (.fork (.fork (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 97) (leaf 192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697059469) (leaf 18143619768329)) (.fork (leaf 62126769446959) (.fork (leaf 135802505322663) (leaf 68723839311901)))) (.fork (.fork (leaf 1564735) (.fork (leaf 48933703852041) (leaf 128106595147973))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 123709622509721) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 70926084202605)) (.fork (leaf 139104664461493) (.fork (leaf 151124878140404171691163828) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988790) (leaf 69827243532351))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 136349643374616)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 136350985551916)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 136351522422836) (leaf 136351656640566))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 136352864600136)) (.fork (leaf 136353133035596) (.fork (leaf 136353669906516) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3ef01ef4377a0bbc03bd0edec1b780b7a09bd00de0f5ee0ebc06bd0d5e82af00af4397b065e025e822f401783e7bc1e780e7a1b3d059e019e874f60d3c053d049e804f078f7071e031e868f41478047b0e1e061e810f41078007be1fdc0fdd03ee86f702f7407bb0eee06ee8177413b803bb87b703b740dba1adc0add80b70737419ba04dc08dde00dc1f5d07ae81d706d7416bb01ae0eae835740ab812bb8057079741cba065c1a5d82970097438ba0c5c045df8217001743f3a0f9c079d0dcec1738073a1d9d06ce02cee099c019d0f4e83a701a761a9c0a9d014e872703277812702274013a1f1c0f1d038ec3638163a031d0e8e068ee051c091d008e878703876061c0a1d010e870703077c0838103a001d0ff607f681fb61bec0bed01f6877b037b702f604f6807b43dd81ddb03760d7682bb405d839dbc19d809da08ed00760fb683db6076c1b6d05b680db075b706b602b6825b402d83cdb07360336869b414d804dbf871b031b408da086c006d0fd6c1f580f5a1bad05d601d6e1dac0dad02d6826b006b61eac0ead035686ab02ab780ab072b4195a04ac08ad0056c3e581e5a072d0d960596e032c1d2d0696814b024b6012c1e2d0716818b028b7c0458385a0c2d02160416800b61fcc0fcd03e686f302f3701e60ee6837340b98139b00e60f6683b340d98359bc1598059a1ccd066602668233600cc1f4d07a681d306d3705a601a6875341a980a9b04a600a6879341c980c9bf0d260526809343898189a044d8213001343f1a0f8c078dc3718171a038d0ec606c6c0b18131a018d0f460746f03460d4682a340518391a0c8d812302234011a1f0c0f0dc0e18361a0b0d01860e86c1a180a1a090d00860f06f838301834141a020c1c0d0606c0818101a000d0ffa07fae07f41bf505fa80fd077d60df405f504fa807d07bd783bd01bd435ea0af402f50e7ac19e809ea08f5007a0fbae0f7407750dba82dd00dd61d740d7502ba825d005d7f879d039d40cea1a740a75013ac38e818ea0475043a003ae1fb40fb503da86ed02ed4076b0eda06da816d41368036bc3d681d6a06b50d5a055a80ad61cb40cb5025a822d002d70f9a079a81cd43668166b019a0e9a834d40a68126be01341e35071a818d028d4046b0e1a061a810d41068006b87f503f540faa1bd40bd580f5077541baa05d409d5e01d41ed5076a81b506b5415ab016a0e6a8335409a811ab803507d541eaa07541b5582d500d543aaa0d540555f8255005543caa0e5406550d2ac14a804aa1c55062a022ae085400550fca83e501e561b940b9501ca876503657816502654032a1e940e95034ac3528152a02950e4a064ae04940895004a87c503c5607141b15058a80c507457c1a280a2a0915008a0f0a8385606140a15010a870503057020a040a800543fc81fcb03f20df282f9407c83bcbc1bc80bca09e500f20f7283b9606e41ae5057280b907397067202728239401c83ecb07b203b286d9416c806cbf8759035940aca096401650f32c1cc80cca1a6505320132e1c640c6502328219001961fa40fa503d286e902e9780e9076941b4a05a409a500d2c3d481d4a06a50d520552e02a41ca5065281290229600a41f25079281c906c97c1648064a1d25069202928249601241e25071281890289701120e12830940848104b00120fe283f140f88378bc1788078a1dc506e202e28271601c41ec5076281b106b1705620162873141988098b0462006287d141e880e8bf0da205a280d143a881a8a05458251005143c8a0e440645c3488148a02450e220622c0888108a00450fc207c2f03c20dc282e1407083b0a0d85816102614030a1e840e85c0d08350a0a8501420e42c1908090a088500420f82f83c101c14360a0b0403050e82c1a080a0a090500820f02e0e04060505028081070160c0404050402800107fe783fe01fe437f20bf803f90efcc1bf00bf209f900fc0f7ce0ef806f90d7c82be00be61cf80cf9027c823e003e7fc3ef01ef207790dbc05bc80de61d780d7902bc825e005e70f3c073c819e434f014f20279871e031e408f208780079e1fb80fb903dc86ee02ee407730edc06dc816e41370037387ae03ae40d721ab80ab980ae072e4197204b808b9f005c0f9c83ce40e7036720b3980ce074e41a7205380939c02703c720e39031c051cc047038720c39021c041cf001c0fec83f640fb037b20bd980f6077641bb205d809d9c03b03db20ed9036c0d6cc15b005b21cd9066c026cfc11b001b21f5907ac03ac86d660b5803590eac83560156704ac00ac879641cb00cb30d2c052c8096438b018b3c08b010b200590fcc07cc81e661b980b9901cc87660366702cc04cc806643d301d33034c0d4c82a6405303933e0c980499044c802607c641e33038c0d8c82c6406303a33834601464123201181e19838601864143202181c19e0c180419040c800607fa41fd303f40df482fa407d03bd3837a017a413d201e81ee983ba01ba435d20ae802e9fc39d019d204e90474007487da60f6807690db482da00da70eb406b4815a412d002d30f340734819a434d014d3c04d038d20c6902340434801a61fa80fa903d486ea02ea701d40ed4836a40b50135300d40f5483aa40d503553e0aa802a90e54832a012a4115300540f9483ca40e50365382ca00ca43a520d280529824a004a43c520e280629e0a2802290e14830a010a4105300140fe483f240f90379382f200f243b920dc805c98272007243d920ec806c9f86b202b2405921cc80cc90264c119001921f4907a403a4e1b480b4901a48752035260548094900a4879203927819206924149202481c490624c0890109200490fc407c4e07881b8905c480e2076260d88058904c4806207a27c1d100d121a8905440144872260c8804890444802207c270784038486c24161006130e8406848142412100213c3c101c12060905040104870260c0804090404800207fc707f803f886fc417e007e30ef806f8817c413e003e3fc3de01de206f10d78057880bc61cf00cf10278823c003c70fb807b881dc436e016e20371875c035c40ae209700171e1e700e710338869c029c404e30e380638811c410e000e387ec03ec40f621bb00bb180ec076c41b6205b009b1f00d80f5883ac40d6035620ab180ac072c4196204b008b1c01603e620f3103980d98c166006621d3106980298f04980098878c41c600c620a31808c070c4186204300831c00603fa20fd103e80de8c17a007a21dd106e802e8fc13a003a21ed10768036886b460ad002d10e688334013470468006887d441ea00ea30da805a880d443aa01aa3c0aa012a201510f280728819461a500a51012887140314702280428801443f201f2303c80dc882e4407203b23e0d90059104c8806407a441d2303480d4882a4405203923832401244112200901f1183c401c4436220b100311e1d100d1102888244004443c23070803088284404203823830401044102200101fe183f801f8437c20be003e1fc3bc01bc205e104f000f087b860ee006e10d7082b800b870e7006708138411c001c30fb007b081d8436c016c3c06c03ac20d6102b004b0805861e600e61033086980298701300e308318408c010c300300fd083e840f403743e0ba003a10ed0836801684134300d00f5083a840d40354382a800a8439420ca004a18228002843e420f200721e1b200b2101908748034840a4304900090878841c400c4382880088438420c2004218208000843f820fc007c1f86f002f0407821dc00dc102e0c138003821ec107600360e1ac00ac1016087300330604c008c1006087d003d0781d006d04168203401d4106a0c0a80128201410f200720e06401a4105208090071060c4004410420801007e07c1f000f021b8105c001c0876060d80058104c0806007a070740034086a04150005030e4006408120411000103c3e001e0207010d80058080c061d000d0102808240004070f00070081804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16bb0fb5833ac14b61e2704bd8990454113bc98ac98584a57930bc9050a821ac3cd61dd30f198762c14e629c98f9482b942b2921c9850a8258c3e260c650ba6877c275933a090aca4ab26100234a104c048b263f0a1fc49e64c5dac15d61f6b0b758761c1a4e27809864c5e0c1a8520c997f88338a7e93083304f9876e26e931fff0ef3879341a2d2b498f7a8cd26452208c291a4c5e0c18093d4984b182e0c6f8232a106714e5262c16162b1be08581242931dd305554f926179209630b528269418093a498ee987ecc4de13249937882b2244931dd30f954f126180227a10b7582bac2e820b5105d887c6c15361f6b04f58789c3f0e2ba095c4c23ac19d6159a91c4c7dac19d60bfb06038c2c24b130aeb0ba04e6263ba616f294c4c7f743b7131898ee9856ca431316f30edc4fa2619420c049744c28542dca0b8306a182aac13561dd3051987ecc2f1626f10aca4e2262cf20bb90b8182fcc3ba608aa9784c21a411aa3d61052d4ec263ffe16cb0fe5825b43e993d099f708226a5a130963058182c4c2ca209689484c285412c608f306358338c2cca0c650fec4e8263ff215b89504cb00411a9320984a5878cc3be61db89604c2db415d134098ff68347248130c5306714e0263ba615d29404c9bc4199130098ef48565240130981048487ca25fe31dd304354dfc613020d090bb887ca257e31f5104344cfc610661eab10f84f7c6142a16e505c18350c2c0a0aab18f8c774c2c1521f18bc185e343e852ef18b028dbc62cf20bb89378c2f24142a0c990f8c87ca245e30801057082f84130134f185c18338a49e30bc9050a883043e520c990664856cc176627718ee9820cc2c563371843587aac5a413d71844e82cf45ce13571840085d843dc2098094b8c5ecc14661e4a90b8c33247ce337310f554b9c63e7a15929b38c774c2ba609809d38c7c0c107216f89938c20043fa609f31638cd88413013471845c8309248e31e85050a4e1c6113a0d350ffa877d44162087d0f6e4dec62d6a16f493d8c3004113a0d63052182484121a173d0f49823e4150539b1906088704578221b1865985acc3ba61e330b15821ac2b562d209958c5e7445631dd30b154f2c62dca0ce29658c20043fa60bb304c082c24119130b18606878324163089d0ffa828f461213731841982eca4e63083305594ecc61ac60a4316504ccc61066233184f9856e27a630a9b1708827ac1ada39318fc385c7252630c0117e882db44f42171d0b7582e1c3f0e0aeb0fcd833ac13d6175b054d82ba417e217410f0887ac47fa308610ae44bf46180217c917708761453a21e11058885d0415d621510b758796c10d129d18be48d34450820b1d0ae48761c3f0e1f6b04f58296c15363cd18434830643d6134d1860085f247aa20869052d8596c3ed60ceb0f8d82e6c16361eb10ae4821843c613d518be4824642c321eb10ae48326c62a316eb0fcd485461ac6176b057587dac2dd61d870693895844f412251844e87ef42f7a0b529a28c5e342d6a0afd0508876e4402216f49fc8c2e843b612f9186b18296c1ab61f6b0ef5879ec3b0e1727046a85c74163a0d6d1fb04a6462f920d1917b0823541ada0b7b0b8e877ac108d2a918fa18ca462dea22918f55820cc2c952c91858a876e269231db90461827cc512308330f554c246181a090c9048cfa0410d13f1186af82344199d37118be48358c3cb6157b0bc38349c4f420869058e834643fda08d504c98584a422316eb1f08c55ec11a92e118be48358c3e360a9b0fb5827ac14b61e270fc3821a42c261fed058e4a0462dea15b91008c252c3c661df297f0c5f241ac616531c308584a57c31fe50b094cf86674216eb13d04f7861802089d0aea82f541abe0b6d0b8e8aa843c193ee186758301a5dc317c906b18b5842e3a0b1d06b68bd8410d20a5b06ad87dac3bd61e7b0b93823547ec30d530b094bd862f920d630ff6834642c2608d50f138f5863ed61e7a96b0cf9842f9135618b7585e1a4ac30b1d06b68a5863fda161298b0c21a412320b1c9f30c761c3f0e08470fb5827ac3bd60a5b054d82dec10d215b10f0c8235270c31e270b9387dac3bd61f1b06ad886842b6127a18bc38349c57432c010b8e4ce86113a1647061387b746b430a630fde8798a73431705051d87dac1a7521a1848c821a27d431fb9067c4ba86142a09631ac08bf0411852aa193108301a6543092b0419829aa79431f6b0ec34b28611260a829a50c7c7412c615d31b908870261431f1d04b187ecc418237218ee9877f417fa31009590c2274147a0d3d0f314f4862dca0c049690cd6045441352184008d00417913921841987f4a5243080104708a6024243178304da8b886101a1e8c9b10c24e42b712621867582e1a74430ceb0b5d4a8863e3a0963121082ff46f822381067149086142a1f1d04b182d0c3e861dfd17e0c234c19c537c18f8e8258c17fa3e4095e0c200417920a151260826043da208e106988c90415321f2890e0c28543e3a09630ae987f4c2c661dd30419878cc15560a6b05958950249830bc90af08b10464821f289060c28543e3a09630fd9831cc14e61dd30419878cc1556092b0f35895066b020ce3046988e043e863e418ac185e725c830bc90ecf87ca24c8317c90ecc87e6410d13241850a822642ba20d309620c28541532085105984e1062f061f429420c2e6c3f361f6b0b758789c2f0e2781960082c7277030bc904b182ca419c52381850a8234c120608c29ac0c28543ea60b830fa14a6062bc2098098c0c5f4c2d5521818be8826027d031f6b052d4ba062f3a368184c082cac75031e330b194aa062ed2171c9940c7dac2dd6176b0fcd8d2062e821e890ae44e2061a4e2c0113804c20618020aeb0fcd85d042d1215c89380c326c3cb617871980c2ec43b6217c9058e85c74123208e904344a4063ed6176a9880c2aac16852101860082bac3f3615c90ee485a2454031ff10ba04c80610d22201861885d0278030d030bbc4b00660020d629a00c26043e521fd31400c20cc18e53001856987b4c2c25) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d851c404d0d61802089d04918a7543ed6176b1c7485d0410120c3904e285aec13760ceb04f58209c10361e631ceac78f41a4129d58be48227415761d870fe385c743cc61769049e8271265ab0c010be4822743eb208d9056c87a3c134617c50add82eec3ed616eb055d89e842ed20ac499aac5f24188e0a470b2387dac19d616eb0f8d82c6c5a2a27a09f2ac30042f920a15044e87ffc19aa15d50eea82f542faa16dd04f387b5c121e0a1f0f0f87b7c3bbe0bdf0fef820fc2f020c41052e835745072167704e98e694150a0b95062a82e143b0a0ccf0497878946c2a1e5f05d6877d43df609fb0afd87dac19d616eb068d8296c3c4e1e1b064d85e1c4f420b1d1a8a822a45a2b08e91dd44d4562f920d630434824643fda1eb10b09835b419a1361584ba8284415fa34651b72894942ebe3ee51c0a85ba454f138158be4821a414b6165b1b6c87dac19d615ad0b4d85b6c1576159b0eed876ec18120a390424832e4138a17a306124fb962f9208a915724db96142a09630fa98bf0255cb096306b18357c3ea20b6d1ef08d2e42b5a080706038581c11be1f6b0675827ac133615db0add8789c11360b8705538212419721eb1068e8309415a20aed059185e8c154616130f098564c19c61e0317d24d19610d60a6b0ee9820cc2de620659938827643b712fa5850a85b9417063df117448aa1418a60a79063c896144b4b1dd304b54e69674f21e5f123889494142a0afd0f128ea924d4b322906a14ea96142a09631a6287d4c11a609950671821ac18d60a6b0b35879ac3ba617d30419828cc3c6615b3046587f4c2e960a7311788e4924a4b1ead0baf4e49610020bc905648332416e23ac51c408bce42dd61ebb06138bf143b2a20250f118a4a42ebe0c69057888022404b0a630ae287b125f8b080105e4823541aca0b651708876c415a236c504978bb142dd21f290bb885e34424209809762c9e142f9136c58b188ad1461713ac585e4856b42ebe08df1e62c23c4598b0d090f944d3162f9233f917028be142bca2b4504348f9a43af609eb054d8fce2568b0d6305218296c2cb60d5b0fb5833ac3bd61e7b05a387f1c2b361dbb0b938235416ca161305518e11410921fc50ba2827f418c538458ad68b8e2508b16b5068485bd452e20cc897c2c5f247e0a278584348596c570b0ceb058d878c2470b08f105644f6163dea2d8594b882b226b0b0a330bd949616142a15b3040585de42e2a0a65066482b244d0b0b0905788d482550b0a150f8c834243fd2097306b98774c2fa615b305e988bc419913f0586b28fce41ac61f1b044d82a6c3ed60ceb04f58789c180e1d7b046a82f942c26176d1a5c8357a5c0b17c906b1876c43e360a9b0fb5827ac14b61e870f13875ec3f0e086906b28235417ca16131bfcc5db42e3a0d1d0ad68207267f317c906b18290c2dd21de519dc8235412ca0b651ebc876c43e361f6b066d85f6c1a760cc70f1385a9c423217b90b098586415460b530b418310c2f1a0b050fa1878e43d560833050888cc27af317c90b18824641832092f153c822b42d5a3881046f85bac110e092c9d3cc2eb449712a79840082f242f1a21f118508d2843d5626f10f9488bc410660bb30b2582b242dea177115dcc26d4130133b98ebd8bce413d60bad0ad682a6c3cbe08df1aac876c2437308430b824fae610d216310ed84dae62f92089b05c3876c412320d1c915cc2ec47a121e0c965cc20741a3934b98fa887832497338810efa85bac2bf530b98ec28f9a43b613f39997482ec25e731e7b0ebd82dec3ed609eb0ef58296c1536084719804d4e62f9208a90b18876c415362e1104f58c8625c730d63052d8356c3ed61deb0f3d8761c2e4e08d5058e82d9470730bed0b094a0e672b21755186c8ff662f921fad1b6c88d6414860b9b0fcd8216c18b628410fb585bac13d61deb0f1389e843e8e1627146c4db6614860a5b06ad87dac3bd61d8705a387f1c2e4e0b1d0b8e8a36613fa2598986cc5f242f5a1df50f7d877ec3ed609eb052d8216c46b31dc90ae485fc442d1355985688e2624ab3080d05464e5662f9223e9174c8322410d20a5b06ad87dac3bd61e7b0fe385c9c580228591b4c4d1662f1a16b51b8c87d0a50b316c917cc4c166101a168c902cc5b842fc22ac897cccce6411aa29290ee28ae663c460a6299ccc358c16ca0cc50b0982a8c14c5259986b18798c2cc60c9310ccc594c2c253e9984b487ca25d3326991b4cc7eb445d12699998c87dac17363818994cc774c1066086b0f558338c160608c29c4cc58c4125e178d0b5a85e0c43e2371985558774c1a961f4b17104cc662f920a5b066d8576c2b761e2704348b0043bca3c18908cc358c3b620b19054d87fb413d61613190cc75ec16ca08d49e0cca0642af616eb0fcd8e0663f5a15c8940cc358c11aa0b6505a28584c178a1fed065c8f9a4163133e986768347247d30d630bf88359465d20bb10f8d8226c15361f6b0675827ac3c4e175b0ebd8b0044ad132e98fa88357a45d31dc918a88e20259d3086b0bbc8774c101538e9860085f242ed60a5b1fb4c5d0412a208689bb4c300411d616bb0ba08308410420ac49eb4c235417ca16129ab4c5cd41a412569846a82ba417ca31698bb68584a42d30c8904344f9a62f9216310af2821a41aca08d49534c7a642b2932698be48358c18da0a6d056f857bc2cde1e1d06928d58442013fa9908085bac2e3627a9864d8eea63c621eb095d4c2f24142a0a99044c87ca25b530b9b0fb5856ea4b530d6d0b094e6a6508215c894d4c20043e3a09630b05858ac2f3a37c10ffe8fa242c0932a98f8e8258c3bfa0bfd06a14d2a6101a1d8c9254c5f643b7138a999488230a515315b305644c2a613d61f869054c2db47a613f298ee98bca62de615b89b94c30043c4e0d270fb585bac3e360aeb05d88d4a616a217409294c2c74725317ed04344a4a62f920d630ef282f9410d2161306ad877ac2e4d2a298fb58789a64530b030671488a62ef20d431614cc6041815342984508260248531dd310c44e0a61576) (ReplayFast.packedGroup 6 0x98098d1c2004142a1f1d1e1182654192a26f10fd9831cc14e61dd30419878cc18960aab0495879ac624635231d9182b542daa08f49d91cb60c577a1e8f18508980c3b0a1f2e9a91c7c7412c61dfd05fe85d0a62471f1d0ace8793c14fe26030ec285abc15fa3271061a87bd278470bc9050a87c746b86159d0f27829fc16fe26030ec285abc15fa1e251da18c9c410660c73142287ca26b87080105e48285466861e8f0abf87d7c177e260305c287614139e1f2f057e8789468ca34a118508db943e523b4304c0824246c423703115885bca76870af1061a8f6126687080105e4828543e3a3243056a85b5411ea0c4b0f258774c14661e251321c7ecc2f662cc506644c90e17921f1d04b18fa0c3e521fb30639829cc3ba608330f198312c1556092b0f358b60c17fa1763057e890825b071f1d15de8db943dea16f504618777477793e83850a83424790632830ee9856cc52f932838b15821ac7e053c83850a87c7412c61dfd05fe82bf43c4a217105a14fc0e577a36e51b81c28543e3a1e25066482ecc2f660833051987aac2be61e4b0461856e43b7216f50ede8d80e17ba179c9301c23543cf61d7b0fb5827ac71d20a9b05d84d00e10020bc9050a87c7412b20d590bd382e5c181e09b70b4782bf43c4a09b90b79857cc3ba60a330fd985ecc63fb1f2913788342419912efd8f12828526dfb080105e4828543e3a0ad50b6a827543dce16d7060f829dc2cbe1f5f0b4c8204411ea0c4b0b258774c10661fb30ee582acc3e520d31068485fa41799297d8f128332262fb15dd0461485f6193e1f1f173ec20043dea16f51fde830d43b6a3680913ec77742d7a179c963ec30d41301347d8ad985ecc3ba60a330b158792c7f7b1f1d0f7a85bd4106a3bbd8ada85e72577b1f1d047e85df42f393dbd8b6887ca25b7b178305174d6f610021f1d057e8284416860aab0f558774c1066162b04f98592c3b7215b90b7a879642daa1dbd0bce4e2f6196616b30ee9878cc10d615ab13964dcf6181a0b0c939ecd6b47a7a313c959ecdb94667b2ff1062548cf63ba61fb29e9ec59341abd2d3d86268357a6a7b1613129ec5db465d9393d84f989cc41661313d8be4822741ac622ed1bae82db411d2176d0bb48287469ba23ed1d9685bac1a4e1ea70b0982d4c6bba1dc905cd8316c3ed61deb06238589c3dba2ddd91288598a6bbb089d176e87b74188e1f6b05a387f1c78b92edd844e889442cfa16630fe387dac120e170713d68b83269bb0c01044e8236415b229cd1b1a8292440da0aba9baec3004113a0d63122e87d6411b20ad905ae8a73414922bad0b758349c7f5a1f6b055d82d1c3f8e16c50f118584c15463c5d8b318290c3c9a09fc922ec30044f3a1fc7041387dac19d6176b0bad88a724f3b0c01044e8358c43da1e2311f68598c623a16eb0fad85e1c1a4e091d0b0982fb4513a1edd04a3877ac2bd6229d948e85d02793b392105354b2762b72349d86718bfc42de5389d90a487eca513b0c01044e831f4523a17410bb5823ac3ed60ceb05cd8566c3b7617c50612823143b920848948ec202467d9311d8600822741ac60aeb0ecd82eec1a0e08870b23884042e820d4d0f6e8202418fa087d0612821243c5a0bed0b098789c3ed60b5b19f6c254415d123ed844e8358c15461ea30b0987b741a4e31ed8b758591a43db33a1053185bac154609a30ac385e1c65db081d048e48bb6113a1f9d0b2e8248c41da0a63055188cb47ad920ed860087f1c104e1f6b067585dac2d76174104048cab27adb0c01044e8358c3cc62b21049e8f1b42e82080904e282aec3d761f6b0b758789c194e3bc89e36c358c2ed60aeb0fb585bac3e4e0d271de4481b63ed63fad8add8a4d4134617c493d6c2874775b0d4d0f164aeb63b360bbb05e285f14134608489ad6c30042f92089d14168236415b232d514e687b3414923d349d56ca8a43df52aad867e85e72655b0c3904e248ab62fa60d729e56c2004179215d3049987ecc13021f290484833843f6a0bd10ad049cb66dca08c29d96c22742c8e254d0f6e48cb6113a0d630bb68584c3c4e0d270fb585bac15761fc70b2387b74124624749d16c358c4f42171d0b758761c67421f6b0f118789c2c25282d86008f954646a34351f1a87a8c679a274d1d6689e82679b17f10ee488ba417361d850fb58e3a47f5129cd8adb85fc43b9236351d1085e6a6d9b1fad05d6879da759b16eb057585d0410120951057482d6c2eb61f6b06758346c14b6089b04bd8c1326e9b1f6b0bbd49d362f920b6d047485db42ed23f8d12a685bac6899254d86008227415d61feb05dd823ec184e33a10ba08598c18fa16fd0be287cd43e8a0d209a26c5c6c19361e5b0abd8c1363d6230b90f184fe3618020bad0ad6830745c1a1f6b05f587c6c2ef61fc70f5882ec43e6a1d851746834845cea17409746c22741ac63f0d0b098249c1a4e0ceb0b758566c3b76330d042487d14184a0c7d06314fc365a1a0c630fa28cc342dd6171b0f184cc363b360bbb042487f125a1b089d063e889443d4e16eb0ecd82eec10920c249706c22741ac6099b0add8789c2d4e084906128584c3cfa0b529206c3004113a0d63105a82eb42b5a170f1c7a87dac2ed6099b0aed856ec188e1e271c7485d0410921edd0404830e4124609c50f5d8e0a42dd61d850fad832e415d20c250bb6893d6154616129c7ac30042f92089d0f8d82d6c15761e7b0fe387c9c11aa1d851ada87b74124624751b3a8271410120d690ba087ac45ceb2b8504754d9d61802089d06b1830e4127a173d0ba08318c2b2633b4923ac30042f92089d06b185db42ed209c5061c824f42e820c6319dac2bac154616eb06938584a6b6b0c0106b18291c2c8e0947067585bac3bd6159b0eed876ec1a4e15eb0424832e42e820c25040482544154630b598b482ba2416b0c010be482274646a3e35046c82b6465aa1ecd1e9aca4d43ed60abb0ec38aa046c69293584cd856ec426b084905e24f8d6113a34350f6e4d8d61802089d0fac82b64158932358b238cd542dd6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e7b860085f242e82176b057587bac3ed616eb04f585b6c15761e5b065d821a4108a0b85199d4feee3e3a0963067182c0c2af20d430aec88eee1306179c9eddc96ec6b752dbb8b70826026b773f1b106d496ee180217c9044e8358c3eb20ad90adb87eb4539a0869052d8596c1ab61f6b0675877ac17360abb0ec38566c2e4e15c90b6282c7418921e231c1c4acee78b6353a999dc5f244f4234350bb48c36a6a770a15149d8789441b5293b860085f242ece20db05ab82fbc3fde1ff70bb7823bc101e17410ec285dac15d61eeb0af5830bc3ed616eb04f5877ac2db60abb0ec387f1c3cb60d27065d8251c43e6086904228cb6c15de0c690456856b415fa09ef1549882ca65b717c9044e8f96c4f4217690562824f4170a0a38986dc28e4158920db86008203c3f6e17410fd68ad6a76b71d850efb4ad6e2f92176b057587dac2dd60b9b0f2d89e843b92315b8bb4821a242b72599058e4f96e2ed60aeb1e6487dac2dd61fc70693896644f413c5b860082e043e82176f142d4e16e16a2269a942dcfe6c2ece0b571bcd4fe6e142a1e251f8d4de6e3fee08ef1f8d82fbc3fde16ef0ec282e1416a20c2f05a78ea6c4d3608ad0ad687bbc669609ee934dcac6c45d53a9b8be482df415fa0aef05d6834d445d61ff505b6882443df5309b8ec282e141a9d3f1b8fdb85bbc3f5a271b85a88a4c276371d8505db4ac6e16da3d31127948c6e100209811f0d82f4a6a3715d30fe98774c106615b306398a0227c3717d30f0588d226c37086905f68c5a274370a1504b18574c3fa61dd304198762c15560c73053589bc46dca27b29ff5c21d42fe92feb8b19826026fd71d850b5749fae3b0a0cae9df5c76143c5d2beb94598200267d731f10b7948fae2f920b9b0fcd87dac2dd60d1b052d8326c10d208e918f94bbae161209ee9b75c5cfc1a7e163f05678bd2c1a5d22eb8be489e842e3a16eb0ec382e1c11761f6b06758211414b6175b1bb4821a410120ae899b5c30042f923a7304348296c2cb61e5b06ad87dac19d616eb0ef587c6c17360abb0f3d8321c3b0e1fc7058d8566c3b760aeb0b2385c9c11aa0a8512b985d043e822d7310f98892c2e3a08ad0ad68fb2c4be60afd1f55876145be609769f55c28543c4a178d155549aae2b6622b11e994aaae10020bc9050a87c7446261fc90414830a414520c9915958d4ac12b20c8f0edc823c46c952b2b840087c7415aa0b5f129587bd26a571d851c95494ae11e22d849c95c200478560a7f0b57823c4159215b30bd98774c146615d30af98b1c2785739cb1ee5823c4159215b305d985ecc3ba608330519858ac10d61eab0f258f4cc5b061f2e9ee5c2efc2e5e2ac90584893c27397157f06578f20c16122ac89f65c28542e7e0d3f048f8779c2cbe0b0f0aeb879dc147e163f0ec282e143c4a0d2f0567897cc5e970a1519a589d2e4d262a9315a5c32645295334b9938820cc18e626f114a58f4cc470a21d294a5c58ac55261dd304788a2a25c9709a104c04d92e1592264b9ac2857ca74971ea31a384a92e2d5a1ead05df4892e4be635f3050a8258c1ac60afd118582c7415da259910458584c3c261e2306b68298c67421ebf0adf8257c3e1e0977058f82f5c2fce0b2304ee878943b0a0b85059785b3c68ca32711ea48db9419c608330b7282dac18a5208b844e82a8c17da0a6304248248c184a0c7d0f6e48c2e115a15ad050a8258c3b0a0b8516f982cbc3d7e15bf065f822fc12be1f0f04bb82c7c17ae17e70b67833b43c4a1e131a328c9c46dca0ce3041985b9418e60b8b13788565414ca2a9310e94b7ce16a23ba89af9cb3cc187d25f39179830fc16a231f38ec28eea243e7089d05d685c74163a25991d79c5bf43dfa1edc9979c248c3db922f38508825dc59e71d8505a8893ce5d8a1eb09c79c22741ac61e6d06b6830742d9a16130be182a8c16a60c63061285ef419712d738fd687fc43b9125738600822741ac61f59046c82b642d8a17c50f11893d274e70c69139e891c4115a1fad05d6856b45ca624b31fd9856dc1422170e9fd9ccecc2f1a38b3069749ece2b2a0d430b328d3c267670801050a85e34123e1de70b2f82c3c2bae1e770b1f833843bc2352104c087c6415ca0d090fe887bb417a622ad0ff4492ce2f1a21329c59c76144c0528b38ae98a6a4130120b385e48f4cc63fa37338fd9831cc3ba608330b7987f4c62653d338ad985ecc3ba60a330ae9857cc62673dd30adc484ce142a1f1d0b8785cfc1a7e091f0ef38597c161e15d70f3b858fc3c4a2a9313498980c481a0b850ec2832f4159e0d2f0bce88b4c2bb224289ee9c20043e3a0d391b1085e744952098098e9c7a8c3db921d391698c62475a52ed38fa6833341a26096c9d69c332415920d09134248b4e17920a150f8e8258c3f66086b04b587ca44de236e5068482b9419920bb3041982e2c3d5615950b328338c13da0b8306298350c2e463e53868185e725ca70bc9050a87c744626170f0b9f834fc123e1de70b2f82c3c2bae1e770b1f8980c170a1d850567834bc3c4a3893154989a4c481a30a11a32832f43e5226f10bce834241a060cc91f388ba824d271f1d0fbe8aab255270bc90b15824ac3ba608330ad9831cc63f93893840087c7419c21de104c08ab242c661f7d067e878cc66270b2b0bce48c4e78262e1314898284415ee09b718894a44e14220a769889cf84c42270a110acb4f84e15fa36129709c284410ed36138508856dc3b4e26030ec288164176d3c13840082f2468062ce311b1832042e521fa70b8b82a5c102e0a17130182e143b0a0a670f3382bf47dc63fbd06258592c3ba6083319b84fb8e12c6162b04958774c10660aab05358d60464522ea09671c200417920a150b4087ec410e20b37065b8565c186e1fd7057e8789468fa08c891b1cc98c2b6e0d7705bb821dc11ee0a77057b8980c3b0a0bb7057e8b9f4189627710b254c98e63460801050a8583c183e159f0fcf8980c170a1d850ba7828bc15fa1e2510be8312c12961dd30f198574c3be636210edc8a68e13b2) (ReplayFast.packedGroup 6 0x291719a3894dc5a2e1f1b0fb58296c3d0e3237165c4af3e1802089d06b18e2045e722eb70b7582bac11761ebb047d8591c2b8e17c7061388d3c10f2374f05718eedc3eca0b810b2e82d742e1e08d50af28f5dc409e26f69ba7c358c2c261fe5046a825945ced234f860085f24113a0d631dc78f93c2c261fe51507823527c9f089d06b182b8c16ca1e23046a8798c2bca204f0b8e85db45b1e33a10422824f42d89204f8fc3894dc13d62d8f054d8bdea771f370f11fb8223c4a6e21f3061f4b63e180217c9044e8236419b20b810b2e82d742e1e2c8f148b8235410d215e5052d8f2847aed2c8f86b18290c3b2a09930b8e8761c3ed60d3b0663886e26e1f17c906b18584c3fca08d51f0782e1c3f0e0ceb04f587eec15360ce50fb482ec27c1f17c90b8e82c7419d21fed13db4a83e6a720d6504348b84414b6165b0fb5833ac190e1d87059d85c74163a0953067688a5c11b20cd90b8248fde2f920d6d0b8e8761c3f0e1f6b04f58296c15361db105d8858c457e126f7860085f24113a0d63179c8badc7f6e2e7705718eedc3eca1f59066c82e042cba0b5d0b878a45c11aa15e516db8f5de1ac6171d058e835b419260cb50531892e4185a1da2973bc3004113a0d630b0987f9411aa1765170882ec45a2e1f79046c85974796e207786918298a7f6f09f70567894dc43e527b79b9b821a2776f2537168b85c743e363e81191b4b6de3b0e0b870fb5833ac14b6163b043485d4419f12eb78f1385c9c3ed61deb0f8d8761c1ab633009e5bc358c3fca0a530b2985c14163a30b79e50834ea416f0d630af282a8c7b2d3737852d833943ed617ba959bcc55c2b2d3337846887d4419c93d378f6c85c0a5a6f0833063989bc24a6f1d870fc387dac13d60a5b054d8c99a5c6f1d870b8e4d8de17920a150b0a87b9453ad32378be48358c2eda0993148b821a2486f08e51dcb4e0de3ba6086b181bc760c19c52037864d8b39c5faf1f5105d84df5e588e0bd90edc4ef5e3bb2098095ebc34e42f3933d7850a8258c2c16086b067182e0c2dca160494ebc5e143e521f710f224fb5e10020bc90fd8831c43c893ad7854d876c255af17691ed382ec245af1f6b06438761c67d134d7862387dac168d38d79b018350a51af0bc904b187a942f093f5785e4828543dd2300893abcad5c76af16350fa64ad5e3ffe096c99abcd92c3b7123578fc382c727aaf2297044d8f4c419d60b6d0fa88fb9a62af080105e487ec410e21f489b2bc2c742e3a3a578bf68d86a54af080105e487ec418e20a44962bc21a4163a24579e508296a70af0a150f4287ae260af0d630f1385a9c4c2d2f9790a385fb4799127978ee082b22772f176d0ac94ae5e1ac6157b06938f65e4fce08d496cbc22ec17761f850be24e65e2c260815046a4c65e41221e7a90cbc2214160a1e7d04214da5e2f922f91043485f9453222926914bce25c18013c979a4b8258a592f0aab1ad34d25e2c16086b1dd34e25e3b620bb105188d4a2412f086b1f8bc85243e852f1793d3821aa6e2f08c31614855e2762f1dd30be98762c2b163d1784f2856525a2f0c010ed88fb1c14621740948bc5f942c6208d51713876c25c2f1d85150b857da4c2f0b530b094e85e2fa61db2950bc285412c624470f5c85bcc3de61dd30be98582c10d60c0b15d38338c2cca310693f3c7d942c253be78588878442e8133e7869388f9e62d227a09ef3c5f242ed60aeb0fb585bac3cf627a110f3c33a411a93ee78bad82ba25dcf0c0b18c08230a4dcf17c906b1833a411ca3839048e4f39e2c9a1f0e9673c5f2419361e5b1f5c4e39e2c6208689473c259411a930e784b185ad43eea0c4b0b258774c1066086b0f558338c7acf1d830fa14b59e3c4e0d270b9387dac2dd61deb0f8d82bac1ab632669b33c5f4c3e15266786008598410c20c849933c30042f921db105d8828c42c623f689c33c57243b9230678600876c417620861041085d024f4f1dd30b854ee9e19c62ba7850a82e0c7a4123a7846882ec27b4f0a9b185485c726b4f21f105874969e180215c90ee482224540121a786718fa9e6542179c9753c32841a6136a78f8e8574c2c661dd30f198312c15560b2b0fba8230c3bba179c9453c2aac63e20a049053c5ad4544d3f278b7a82a841a6137278bdc8210c11093b2795908ac9e1a4633a09993c5f246e2216eb0fcd857242c320a191493c2c7411aa08470ef582dea5c4f1d7b04f582a6a4c4f289105a14e89e2c320b1c9513c7dd467e2164a9113c22743bea087d0ffa4d09e2f92176b057587dac2dd60b9b0ec38796c3b9227c798ad85c72778f17c9044e8358c14860ae306a98347411d20b6d067c87be4438f173d06414fb1e1aa20bb09763c772462a227a09363c30042f5a1dc90ae482c743c420c490516877d2498f0d63052d8596c3ed60ceb0f3d8761c14f608d5058e8354c182933478be485dac15d61f6b0b7587c6c3cb60bb10ba8821a2428f17c906b182bac799216eb05f68796c1a4e27a118b4821a2588f08010bf08b6ea488f0b850f7b4e11e170a0a669423c2e1418ad304785c2876da408f0b850ba74fe1e10021f6104f0826024f0f336b157d4ee1e108a0ac495c3c2e6c3f360c5b0fb585bac3bd60c470f1385e1c2c4e21f290c3c2004179215d30fd989a1e7b7a09809d43c7c744d261db91c5e87d0c2b72348785ee8921e3d7a179c9c43c7bec2bf61dfb0fb585bac13d60c470f1385e1c144e21f29983c2bf419e923078fd9831cc3ba608330b79824ac4d261db89883c2c0c2af1210785358db927c0f1ebd0fa14b81e3e3a15d30fe9858cc3ba608330f1985bcc15560a6b0595876e46dca30078bce82f7411853ffb8f3d855ec16f61f6b0b75877ac188e1e2706138211c43e535fb85fe82d0a4bf709d906288e4f43b7131fb844e857ac7cb61deb0f7e85bf475f709470f6e4abee2f923b7b046a8e0a43cf61d7b0fb5827ac14b60a9b04348980c5ef717c91b1a835a417613b7b85428acec7b760a11040782bbc3b0a0bad1f3d8e16c2ddd317b85fc857642af1)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f75055582b043ba6786106a582032f6c30963048982c4c2d994b61afd087d0ae6c315d30fe98774c10660aab10838230adac30a6b059597682eac30c4b0b259a9843ba608330b15821ac3d565da0b8b0cb11c2de951618ae9979843fa541618f5a85e72fcc30a3515dc579863ba608330555829acf8c156618bce824ac8cc3083305358c0dab4c31eb50b7a5a9861896164b0ee9820cc10d61eab3e30cdb943e855c6197f782aaad8c30bc904f4820c2e8c3270118a885722c8c31f75199e8338af0c308010fa182aac3ba615d30fa5826042e421e8cbfd0c7fa43e515fa18f8e87bd444fa16f4bbd0c774c1066162b043587aacfb415ba18be48227414861fed048c8ae5c2f722196bed0c7d0cbb431f1d04b18760c13060ce311c085e728b43089d38d08358ab34317c90fe398684412171a18ae18770c14c561a18be48309c2c4e16eb0ef585e1c18b60b1d0b0c857228d430c010be4822741ac637110b7587a6c3f360bdb0ae38309c764e15c90ee4822242c320c89060c85824163a16210ec382e1c3ed60ceb0bed834ec3c4e163b0b0985be43f724b213d90c298c2cc6163d069152c861ac608a3052982ae4190943218ed18298afa432a810ee4574862f920d690474877242e3a35610fcd51486164a08a50fdb56486113a0d632b10920842b861dc30b7b8274c3f5a2701053185bac184d56218be4822743eba08dd067b8274c3f5a27010b7582bac3f3615c90ee48c19c9f021f1b054d87dac13d60a5b0fc38e89c10d14821a4e082a3c2ebe09d33ce08e2042dd60aeb0fcd822ec17761ecf0600957043b2a176504b28fbfce8021f850ed88fb1c2e820861063082f143f6d55c1ace093e0445d20d76bce0c7eb41aed59c1b8c0835dad3830c190434527061802089d338098b04170208410b2e82d742b6e09d30fd68e20445d216eb27c087a6c2c1233271fec896eac58317c906b19b1043b6e167704e99ed041152175105d887c6c11360a9b0fb5833ac13d617db0f438789c2c7608c70ebd87e1c11aa798105718dfe2f6830c010be49950411aa1e7b0ebd87dac13d6176b052d82a6c10d21db11f6388802ca830d6330a090a043b620bb1274082344a3021612b0a0c5f24b4821e19068c876c4153609eb0fc3834741ada0976bd20c5ad4b1015a418be4821a414b61f6b0f8d82ec411a20976be20c56b413460b2cb620c5f24113a5781052e8357413a61fad1c408bce445d216eb046a87e6c2b920a1927c08db6410d14f818be4835a455ad57818be48274c3f5a3881179c88ba42dd608d5057587e6c2b923067050c87c6c15361f6b04f58296c3f0e27c6bcc0c358ce50216130fdc8ef1ae3031fad3440546062f920d630f0c8354c10d222d7052d53a062f921e270b9387dac3bd61e7b06ad823543c320868b940c358c5ace2be117af50a062f920d630f8d82a6c3ed609eb052d8789c3af639970434562064bbe30e6b440c5f24710222e9199385bac10d233470fcd9bc0614b615c93b80c7dac3e363066b380c5e942caa1d952c00856b471022eb717cb85bac3d361f9b06838221c820245010b3b83534cc014501860085f2445d2740105b485e04199e09650b045040618020b8104fb856dc2eca09650b0488ba2cc030c0106b19d0043b6e1f650bb28584c5c220ca305f6876c47d8e0d2d043085d02e80317c911748572416d23eff183356006180217c9157f87eb471022f39175b88ba42dd60b690f4d8766c3f360c270ae48fbfc3b620bb1060c8218410420c4917cc858227dff0d63054d8b84413d609931c984abfe142a09b70edb821dc11ee15970ed382ddc14ee0af70b3b856dc3eca176504b285edc15fa178d0f42828541ac630bf16b3884bc59ce16130b758db7c15d61647046888a5c2d6a1f1b044d87dac19d60bfb0603830342c4a23bf1b728fefe10d60a6b0ee9820cc18961fd316238b9f2477f1f1d155f8312c2c96094b0ee9820cc3c6615d30b1587aac3be61f431beb88eea557f089d173e87dd4588e1fd51b5382434197a1f030f6e4c2fe179217c906b182edc694230a104bb8234417621f1b054d87dac13d60a5b0f1387e1c10d216130b7487fb43e520d1d04f8879b4707e08010bc18829c68b20c3510c04e0fe10020a1504ca8db9410d60a6b0ee9820cc166616730625824ac12d23fbd0460859424bbf2b3d0fba4e77e2ed60a5b19004c77e2d9e096504374fb7e15aa16d50fba4db7e2f92235f0bb28b39c2dd60aeb168b87c6c11361f6b06758296c150e086906768d0225ebf2917046a8980c3af60a3104f58eb5a46bf17a51caf8f83c3f5a15ad15b74e57e1aca2ce70b7582bac3f3616470613887cc6fde0c010ed888a5c64ce0a31052d8596c12b638450ba087dac19d609eb16b98321c16760c3b0bdc833b41ac6171d068e822b412a617050f1c830fc2d9e0a150b4282c7c17ae229f177e825da453f08bf184f8b27e10021f1d04ac85a3c68a209b6984fc200415fa09770508856e42de609f30af9877cc3ba608330519878cc3f66162b043582e2c2f66094b110f832042e2e0a97050b8c87e2f1a3fbc910fc2f244de20ac90664823c43e520d091fab82dfc2afe36e497f7ce024588d37ef860085f24113a0d630f8d8226c3ed60ceb052d8336c2fb60d3b05fd8301c150e08690bdc830342c621fed044282c1442320d1d0f3e8294c2cc20ced0f6e85d0416a21735049182434147a0c6295b7c30042f92089d06b18c6bc11520ce90fb482da41a3a0bb10b298254c3e36089b064d87dac19d616eb0bb58576c2fb60d3b0f9d85fac138e0c270bdc822143f0a1705051885d04661a39af06318348c3e7a08bd06904e6be113a0c7d055c4c6be59ce0ce50b7585eec3f760aeb0fb5833ac14b6089b19334f2be113a0d63052182b8c485e392f0eca8264c1a3a081d0b188dae43b620ceb0f8d87f6c3ed617b9069d8331c432d392f948b82074745e0d1c9097c761c520225369717c261c545e262f8675823aa745f0d6d061f4a8be3d0e09870fb5833ac3e36165b1933490be3eca) (ReplayFast.packedGroup 6 0xc01044e8358c3dba1efd22248794c2c261e2704938349c3ed60ceb0b7582e6c178e0aeb1840951262b9275910ed15112618026f510b31945442b920a270ba08798413d61dfb0bfa57e261802089d0fff85e34127e7d890f938229c3ed60ceb0bb58209c2e824c89374487b72fb130c01044e9c6243dba16fd374485d042ed651510fb5825f43df617f4b8c4c7bf499123d71051387fd4bd1309eb0efd5ba2614ea16fd0bfa857ec2dd60c9b05d85ea263b920b9b0bcd87dac19d61e270bad942228513089d37a89322463a56c898510832d2991316230f7e8798aa913097d05fa592261ac61fff24448788c8e121612a444c7b14404a0844a844c358c3ffe67090b0993c24de131f6d0b5f53c263ffe0ae90fa885aface131fff2384c2f943bdd7b0986b187f942bca161304228324c3d896309844e8358c14861ef9067c85a4c438d7509868287ee2aa13164d0adf5942696c208c2a284c5934163d79098be4822741486176d047490424438e0cf8a084c5f241ac6176d04748584c3df21fe50fdc598261ac616af0fe787f942ea230b4a504cbf5c2d7d72098bc287912a413096d04665882619361e3b0abd85ac419f20d05046a5d026187a0d450b95828cc191578098fa1916c441920aaaa404c324c14c5700984fe8598aa0130c490ae4580262f920d63048e833a42ed2176d046a9cec41a461613051c82f94770d6bf1860085a242cc21f05060a58fc61802176b04cd85d042d1257b1060a5d7c61ac60b9b0fcd8a1043ed616eb06a98789c47cd71f1860085f24113a0d630ee48572417e217f10bb485d042e3a27a10b448761c2dd61f6b0ecd8571c184e5191052d834ec18f616633d3885ef4af620ae3060a5e3c62f92157b05bd85bac3bd61f9b04239f48281e30c012db88dc442dd61e9b0fcd925c43b9269b10ac085822b6e317c905b4833a45d8d7371865a877d2a6e317c92cb885bacffa217690ee485e6c18b60ceb0ef58271c2c4e2076acb8c571c184e2076a4b8c3004113a0d63057587e6c2b8e0c2728c885d043b920a630fce82a4ce7a17a71844e9c9c414c61f9d06915c9c62f9251913ae885bac3b9217693fe85b1c6142a1ee53bd85d1c62f921fc706138589c3ed616eb0ef585dac14b61e870bc38316c3b9215c90bb493ec685a232ecbbd8c57b418a557b18600877242b9242d129e8956c410c21f04b9d8c5f242f361f9b067585bac2c7617870f7c823a4123955b1860085984189145b18fa18314c4b4a0aaab4d8c5f243b920cc5053187f1c3ed67eb18bb58296c4b4e0868a758c30042f920a890f44821a414b61e5b0fb585bac17360aeb16b985d028563164d04df5f2c63ed60ceb0ec38261c65d974b1860085f243cf6097b0abd87dac19d616eb0bb58296c138e1f9b0613877242b920a6339e885d04111208690bf88348ab66315c905cd87dac3e7615bb116458cc62f92210106b285bac3cb6086906448572417360c5b0fb5877ac2b7616270fe285d1414c561318ee49b8c42b917e3192d385fc410d16e318be498b446101763184c4857245b521fc4a318c359453997a318ae48b6a410496a3186b182b8c4a797231864485a24d9a16231840082854d0a23f870b1282cc413720d310f608861c14a21fd8ac18cc56c123968318b75877242b921e5b2168580c62dd60aeb18335ff461ac6157b0bc38349c11aa3f61048e59f46100217e10f7a82f043b716bd18ee490b442b9173d18ff88348aa7a30c010be4821a418920bf10acd898bc2e8175d1844e82e6c18b61f6b0ef58311c2c4e7e90a4e8c22742ed615eb0fb5877ac3f8e09473f485bb463e3a09630bce858ac3c561dd30be982aac3f561f4305c987c8aa5a30a4d0b5f58b4619125850a168c30042f921e8922285b346b0a21740a668c30042f920d6324a8831348ea21741044487a2410d250d18bb482da4123a08d52fa8c354c10396f51862d9b5443bd616fd0b138598a8ea317c906b1877242b920bf10434828642c3208d5048e9754613260cecb6a8c227417360c5b0fb5877ac188e16270f6e87bf42cc549518be48ae1cab215151844e85dac2bd61f6b0ef587f1c128e3af30b31559463c9a3880b328c2934474d46518613946442dfa1662b528c30042f921e27069385c9c3ed616eb0ef582e6c15d60d5b0ee48572488a3174105449614617e20868b428cfe1c2b7148518be48358c3c9a22e9175b9d1849f021613054482fb458ad57918ff8831bacf2309b50b7a51e4615120868bdc8c349416ad5b91b9c8830dad7231e4d0b7589c02e72317b50fe654e461802388715c3877d42b921dc90f109d6463d121740aac8c77244f4217691b885e646189a0bd6acc8c2f3415da51911ab082c72a323089d0b238309cfd231edd0b31858f414c54e918f6e87dac188d56918f8e92a4411860aab0ee9858ac47754a918f8e8760cb9220a6b0419824ac47755c9184b18338cd6220acb0b658774c2fa6162b0b5597682d1231f1d04e990c44a123179d0b15824ac3ba60833056582aac14d65711846187d0c12c61d8306719ac463fae4b1184b182c4c122608ccb188c593417ad4311865e9b444ba230b2505ab5b446e42208c305558774c1a961f4b04c1968443f5a4110a488c5cb42b9217073088c7dac1735411185eb87ad42c9a25593a3088ba415da4f811e648f4c460cd5a11850a8565c3c4a35bcb908c258ce3c20983353087d0c15561dd306a587d2c3b961f2b04358338cdfc20c370ad6900443d6a21130b7a50046efc20b56bff0c7ffc12da7ae0b7f0c56d42e461fccbbf0c258c3d6a7be10bc989562f7c3089d05de87f343c720c3704d1826242b920b9b062d87dac3bd61f3b0add8311c2c4e08250f6e8298c12461f84b8f0c258c1626091304c19a9843e8616ab0be98212c2d9608cd0f1a96b82f5c308cd0f1a56b863d6a1f74b570c764c19c54ae1846887be2e5c308010f8e9a984a2c21f430f7a85bd4155609b50ee9826042c560a350bce563862c9a1ebeb470c29ac10661fd316235438610021eb504c19a9843e86)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51f986b198364192633ecbf7cc30041ac646b9327c8560417e21dc905cd85e6c3f361f6b067585bac1a361e270bad8326c2af608d52b9c8584ca9f3176d19f6593e61ac64be924bc82b8cddd208a33a5894dc411aa17f10ff28354c3b920b9b0bcd87e6c18b61f6b067585bac3bd617db0f9d8789c3db6163b0b5d8231c138e17873fe88589c3f72488905b69e42476626008a4bcdd6e42eda4678a8bcc22742b924319274882e6abcf3081706568285a9cf31eef0656827baacf30a6f0656831ba8cf3781906b190c64e8e260d90449931e2a4f30a7f065682dfa84f308bf0656832fab8f31f1f06568327a98f3164d36dc830042f9263b90ba09cae41ad217510ee482e6c2f361f9b0fb5833ac2dd617db0f9d87a1c3c4e1edb0b5d8271c2af617870bdc82074c01163b98bb59f2c411d57db98abf832b410fd6db984c485bba9b736a61067a5d6e61ac616133a648349c9d3259b98b758c202d373165f05af832b43ebd51b984008fe1c13021dd90edc57ae62bae1fd70656830daed730a152f3487a14997146b9bc78973a411aa0bf13af887722e5730c010b4487a2410c24e992a4c85db4e9914cb98600914e42b020bf10ee482e6c2f361f9b0fb5833ac2dd60d1b0f1385d6c1936157b046a9cce4ae7317c906b182b8c3fca7fd10474878c42d61733986b18584c2eda38e905745f4e62c462b210ac95b4e6113a1ea30b31831f4104965398f11827128a7317c906b1973a4171a4be92c1c82b8cddd208a33a5894dc411aa17f105f287f943b920b9b0bcd87e6c3ed60ceb0b7585f6c3e761edb0b1d85aec118e7fd10fdc8211411d20b6d31848c36ab0737819065e90c643c12403905279d86280735fd93fecc59342fcd5fd98f8e8258ce5b2159d0b6187b0c196e6bd90f2685cfad7b30c010be48358c12ea76d905bf87a24d4a217410b0985dac15d6176d0fb585bac1736177b040387f1c2ff61dc9045a983641ad208931b9e856faedb316b52b6cc7f343b960bcb0ee985f4c18960bd338b05cb661ac674d91840826242dd615870bc38349c6a7974d9a74c9d3243c260bef05ab9a362b1b316ed22d85a3662ede08ef206c5c3662fa616cb0666583666b42089ca06cd7a64180217c906b19b96416421741304c85dac15d616a30fb585bace992515105cd85b6c1476177b040387f1c2ff6176d0ee4858e4116a0a6306b48224c13f2373d061f821bc80b21ed90b675b966180217c906b195e642d461e8929b885d042eda176b0575945443ed616eb05cd85dec100e1fc70bfd87724116a0a6306b48224c6e7a7b99043792c6480b160598fd29d02280b3096332148b11ce5c21db90ec18d272af330c01304c82184f9317b99860085f241ac616a30f448598c14c653710ba085bf4192608930bb582bac3ed616eb05cd85dec100e17fb0ee4822d4181a0d690586830fabd330a150b12826ba9d330d630bf8877241736179b0fb5833ac3e761e270b5d82114c53316130f1187b12f93317c9278c877242ed20d692a4cc5ac43e360a9b0fb5827ac3d0e1f8719765c2663c9a50998b26830fac1330c010ba08ae2418915f198ee58774c15954f1986b182e6c3f361f6b0b7587a1c3c4e17871a9e52c6610021f1d05ec877645d01431986008358c2b920b9b0fcd87dac2dd6176b048385c1c3d0e1e270bc385d042c26176d048e820741a9a16a30b3a82cb2ec3308010f8e8356416b20c0f0bc787fdc1ac630810b75855ec1a4e08d50b09857943c2615f71e4b8774c3c9a2c96bc0cc22743dba474906238291c2c8e09470bb687dac19d616eb0ef582e6c3b0e09870f2d857ac3b924fb10ae452fa6113a1f9d377491d242c46176d26f49d1c414c54de9b7648ac842b263c6d0f938229c194e1f6b067585bac14b61dc70bcd984c4fd921dc8b774c5f241ac60ae339388794c2ca608d50abd82dec2dd61deb0fcd8211c3b921769048e573a6180217c9044e8358cba4278f11a13823542e8275f10ee4857242fe21769043085a243d1227a10b8e85bac3b0e0b8704ed8591c2b8e17c70fb5833ac2fb60d3b063d858ecaad21f9d28c88794c3b455569844e8358c3dba33a10b1c8ac9c112609f9057185ee4d7e20a7d38f8579a6180217c90fff8345c126e1d8f0b6f891c4f0d208d50f3d855ec3af61f6b0b75827ac2ed61f9b054d877242b920bf12234c35a4d7517869860085f243ffe7a8905b882fc42fe2176906b4879bc97524fa986238251c3ed61deb0f8d82e6c2bd641a8b5d4d50a42e814ba9844e8358cc5920ae331e487e74925255a90b31821f4bd5155a9860087f1c184e16270fb585bac3bd6176b064d8316c835317411fe885ac2bd530a15044e8358c3ffe16fd063e85ef4127e1625205487dac2db60a3b0fe3858e414c617c30449827e43b9e1fa50f6c835142e161f0b0ee985f4c2ba61ef31623876e281530c0106b185dac183617db069d87cec18f617410fc2914a41ac216b135f88226c193617b9067585bac3db6163b19d0858e4112609f8a294c3004146208613d188305292530c01044e87a8c2d46097d0abe829f4d45217410bb5823ac3ed60ceb05cd8566ca0116a29a21485bac1936167b060a950a42b920b9b0fb58306c14620d60aa14d9d2418016429b9e48258a88530c0106b187e6c13b633a10ae48224c10c216390b5887c6c11361f6b06758296c2fb60d3b063d858ecc7e209f90bdc5cf263fa6466128b058f26113a1edd0b1198324dd922b210ac98f1b43e4e08a7065387dac19d616eb052d8771c2f3630813f64c572485a21da2b764c30043f8e16270fb5877ac2ed61dc7062d85d042b921e890b448768ac59367093a6450b262dfa16630ebe87f1c3ed60d46ba64c22741ac6161323a48789c1a4e1f9d0fb585bac3d8e2b26b064c3004a32275d124e885bac2b921741064d99d2610c216b0a3a4c30041ac616130f138249c1a4e1f6b067585bac17360bc705758c204a8925190aaa4c7ffc171a5f8934a485e34127d6949844e8358c9c9216fd22248794c12fa16131d5685fd29c93) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d30ae9858ac3de64ae4b39ac22741ac660d9053187b74ab2a2b212382890dc2c2543358be48227416e20bf10bf885da416d24be90f6e832f48a12096306b19a0d419c6086b05358774c1066170b0685824aca46a54350be18ce84c1b216eb3fe882b8ce8e152358f8e82fdc175e0a6f0637959e42f3a08353d20550d610021f1d06a28791412b228d6b41ac7c7412c61fff056187b0c13860d6f053f949e43c8a088b0545820cc3c66082b0ae594822d7ab17c9044e8358cf84a46253a6a82fc42fe2176905b4835a497d266c50f6e85a8c2cc65371043e82b8c898a51790fb58782413121f1b0ec3859342d62091d056882bb4163e1fef256ac2f2412c60ce30635879ac2fa61e3306b9829ccff4174d586b1877241736179b0fcd8316c3ed60ceb0b75877ac2ed60d1b0b8385d6c114e0c9b0bc38589c4dce08d529aa85db42c2662050f4495ce2a6ab0c0106b182474ffa20d533e9c953e4eb225178aaaac77242f361f9b067585bac2eb61787137382ba2a2ab17c906b18311c148e63450fb5833ac17361e7b0ec38261ca1a21dc8ad2acbc5c19c56a55862694154188e0a470b238251c3ed60ceb0b75877ac17361e7b06438761c130e1e5b0af58772499a215c8a82adba541736179b0fcd8216c18b66f510fb5833ac2dd609eb0ef587a1c3c4e175b0fbd855ec2f0e1dfb0b139565411aa4e6505f89a652ab2b17c906b1833a411ca2199048e5a6562f920d630bb482da4123a7fd10b299ad14d4616e958be4822743b9215c905f885da416d24be90f6e85bf4992a1f6b0bbd87bec3f8e0cb52a448598a992b0c0106b185dac14b61e87216885d042cc21e612f8a82474103a09530b2990b22be2b0b870bc3833ac2dd61f7b0afd832d417e97b15adb891ae2b62b0c0105e485f24113a1fff0f7f857fc1a2e09370ec787a7c2dbe36e50435831ac14d61e6b0ee985f4c10661e330b7985c2c1ae61fd30495829cc3e5248650f379139416e20bf10bb482da41ad252e5046a92b94127e6ae533f2857241736179b062d99c243ed60ceb0ef59d3242ed608a70b139f4e42e821edd0590832f4c1b24b1928f259f9610020c0106b187824ab5261e50f8d8326c3ed616eb0bb58296c3b8e3081232885d0485a21e5305908768c130260d90eec947962f860d44b0f2c30041ac61fff0b5882b4410c21fe90ba0945443dda1e5320e2825fad5cb4fa9060052b9610024d650f8e54b9618021e7b0abd875ec3ed616eb04f585dac3f360a9b20d45139610021f1d0fff877241736179b0fcd8216c18b61f6b067585bac13d61deb0bb58296c18f60c470f1385fac2eb61f7b064d855ec3bf616272cb2824fc9acb37d7162385e742b721db9059c8ef5ab2cb17c906b19bd44b8ca0a4d27328235411ca1f693b928584a9ccb0c01044e8358c3b2a1e530b09932243dba60d904be85bf419260bf5364482ba2b8cb17c906b182ec464ce1f6904a882354d2921e5321448305290cb17f106b2877241736179b0fcd8316c3ed60ceb0b75877ac3e761e270b5d855ec2c4e6489046a5ce96171a5aa521d258e963c461612a1d2c7ffce34a1dc90fcd85bac19364a08aad2c7c74a37268511fc382ce43b720bd90bce5c6962f920bf10bb482da41ad20bb10f8d82a6c3ed609eb0623875ecaa9208d4ad52d6dc4bc496aa58be48358cfc4a0b6906748359411ca1f690ee482e6c2f361f9b062d87dac19d616eb0ef582fec188e1e2706038271c2f0e16273e928584a9e4b0a4d05d85dc961802089d37a88228c3dba1efd0f3187cf4117a0d2105fa950942e817d25b89283034113a1fff20928228c3dba16bf159082c34d24b1f3d0f1e8798ae24b0d63048e8594c824b7b21044e5f896e04a76b8af12c2e34f1e208d53af893e043b9166258fb58b8da8c4b157b2c1285bac17e21f9b0ee45c89612c60ce31ea48825a844b780904b15f0963c4e6a510fb587a24e84b0b9b0ae45509614c216b0b212c260c3d6a0a8cbc12c21d43db958258600879ec6502157ab812c3004113a0d630fff9fbe41a2e09370ec785b7c48e25405368291514c68a66c520e282b8c194616630531858f43dba74b1043e823541aa659c50ba087a24922159c5847587bac19d609eb0f8382c1c775941c5844e9d6e4d68a16630531858f4a58a1edcb362c30043f8e16270fb5877ac2ed60c5b1a4054b16113a1fff306c8598c3c46087d0f37913143ed60b9b3062513161802176b048385c1c2e820d4d0f4482cb2c18b0c010be4877242b920b7106b487a242e82176b0fb5879ecbd5208d4b5a2c22742d466ec9202287b72c68b0c470b238251c3ed616eb0ef582e6c3cb615eb35e851516180217c90fff825fc930a75b93e229e9143f8e0c270b1387dac2dd61deb0bb58326c18b65044bd22c7ffc3f7e0cad049f85bf42cc61ea30ef7509163ffe52d0be22c30042f92089d2fc2901143dba0c4704a387dac3bd61f1b05cd857aca08b1dc9223485722808b162326f48298abf0b0c01044e87ffc3f8e082705139bb243ed60ceb04f59d74493a20c470453877ec2b9217410f6e8f5c43cc216230fdf8564c195a0a3d05fa824fa930b17c906b182b8ced0a16270ef58316c3b920d692ad45da16e60a0c01044e8358c3ffe47050ee4857242fe21fbf0656824fca10a1efd0b318798c3ca60aa30f9e82354c132157b0f3085bac2bf60bf4a842c22741ac61edd062387dac3cf61ec7046a8348c3ca60a62a382c358c3f3675d10b758794c7c2173058fff8228c2cc616fd049f97416195a1fbeb682c30042f921fff0bb48772417361f9b062d87dac2dd61deb0bb585c1c188e1dc70f13855ec2c4e1741046a9681412fe670923fc568161ac61fff0f4498814de121612b102c22741ac61e5306a99d7442cc6087d0b965501617e21dc905cd85e6c3f360c5b0fb5833ac2dd61deb06238789c2fd6175b0453855ec2c4e5df9046a51fe61ac61fff0b098324c3f7e0a63306c832b43b464289049f577e62f92089d06b199c242c2651f90f6e8588cfa721e630474824f473a9) (ReplayFast.packedGroup 6 0x17570fb3833bc3e522a93105987ecc10e60c731183830bc3ba617d30419876142de60c4b0565822ac15560af30fe9856e49dda0981165882ce4134216f10bce826bc107a1f25057a9dbb4fcd9419d8670877846a415e9d84b18238c2e2e0b3719548e2744de1469d85ab82fbce53a17570fb39f872e53b591d067087784142a1f1d0bb385dbc3b0a0b853216930b4185e0b4f0ae982f4c3fa621c10ee985f4c1066080b0ec582aac3c1617f305358db94863a0ae51d0d856542c860d031b788af5c1809431d850a8258c6a420a650aca85b9419c63fbb058182fe41a85591d8bb785d9c3b0a294b06178f4cc470a20b2bf0ed43b416c2176f0bb39e872ec3b0b6d1d1655876180231fb230ec2444d9d97a1d8bf78207c101e0cef14a595fb45dd64b6d3e0ec20042ba60cf30435826046dca0af105648cd5c3b660bb30bd989aac2fa60833051985b2c19561eab0af99dfb69dda15b8abf6c20043e3a0cc91a8d856cc3b660bb30bd989aac3ba617d30419828cc19e6086b0b65832ac3d5615f30f258db942b721db9277682604167276ed0bce87c9417b209aea776c2bc499d976ed8400830043e3a0b21059c826842f3a0bdd041e8230c15ea0b8d05778c7ecd9db17110ba0533b610021f1d0500892a4178209d90b9c87af41a867b610b81543b6cf5a176f0bf78207c2ece0cef14a5919b45dd60d092f36826bc3e4a636d25b6c774c2b66536d91c28eb4ac6db080105e48574c3f66086b04c087ca43de20ac905d985ecc4d5608330519830bc3d561e4b37d69f9b69f5a0aeeaf36c20042de20ac919ab856cc3bb23670a336c20043e3a0cc91a8d856cc176617b313558774c10660a330617821ac3d5615f30f25856e43b726fad057793eb43e4a09af3036c776417b27fad84c097eb61672179cb7d6c5e345b054fad84ba87934579d57ad86498584acf5b0ce10ef0828442ece4dacb5d6c2274db5a46510f3185fd43fea097d0f9e87b72db5b3af3044e536b6100209810ae982f4c3fa60c330ee985f4c10660a330ad9859cc2e160d73063982c2c2ede0bc9050a8358cd25a0d090b2485fbc103e080f05778a35c19de56510f94879342dd60c69175b82bac2c8e0c27299685c743cda21f3042a87c94135e086504b4829143f2216d90f6c82ec4169e089b1708833ac2d26163b04fc54cb6180217c90ec387e1c3ed609eb052d82a6c10d21db105d8830c46a5216eeb496c2f24142a1f49047885bc4d85a1f290bf78207c101e0aef0677959443c9a16eb175b8591c184e21f31097830bc3dda1fd1057287fa2d85b1f2504d7530b610020ce10ef082602c85b080105958a52c3c660ce10ef08bfaae05b089d06b187a8c15467fcd8f6e8588c2c256fcd952599f34155a5bcd051f59f36b79a163ea3e6c29fc155a0b7eade6c79345e716bcd841085ac2979b17c92cd08dc442dd60aeb0f4d87e6c2f8e1dc90ae499334180217c906b1903c4d59a0a8912d3832242c321609058e82084170e0ceb0fdd96b3415c60a93306c8768ab59b46a106725ab362f920d6304348296c2cb61f6b06758761c130e0b1d0b168594c103964cd846a8cc9c632d78cd8be482864d19b4b4d04345233617920aab0b558774c2fa61fb30f398fa62de9b0d3905de53d3666621eaabba6c7de411a9574d866082602ce9b164d1b889d18445d23d31301852d36ee020a5ab9a6c27743db9534d8be487934aca222e93a3085bac15d61f9b18339d0043e363327104856536180215810f108889c3bea1e7505448262485a22457136353936fd6217c8bb26c5f24191215e5178451936180217c904348296c2cb61f6b067585a6c2b3616090ac083122d89b0c870ec396132e89b36670f7955136bea20d62b226c5f94b74208d52c26c2474baa20d62a426cfc5c3e95704d8be48285411520c69355287d4c11a60d150f8a82a543d2a099539d298e34b6296b8d8be482da419d21f692aaa58e36f62a6a5528aa963849c1a450d24c696634a31a0a972efa85cfab31b17a72efa82c3a931b1ee72efa8597aa31b0bc90be487c74113a0963328687ebc123e1de70671821ac14d61e6b0ee9820cc3c6616f30b8587f4c1a16092b053987ca4a11a17c32bfa8772417e20b69051f92fa418464b0ca846c5f243e3a089d2986858fcf84a46253a6a82dc417e20b6906a292fa417b24b0d8f6e832f42f39530d840087bb4e412750d04c08570419821db8ba86c5c2417a24ad4b286dff64bbe9450d840082a042d020cb71dc08255c10d60a6b0ee9820cc2e16092b2206538362fe21dc905cd85e6c3f3657f50fb5833ac2dd60d1b0bed87cec3c4e1edb0b5d8231c138e0c9b0abd85e1cc569440d8be487c74113a2a571f6b85f0c3fba179d065e87b74afea1dc905f882da497d157f585cd85e6c3f360c5b0fb5833ac2dd61deb0f138229c2f0e1627339a577d63e3a096335ea90cd43b920b9b0bcd87e6c18b61f6b067585bac3bd60d1b0bed87cec3c4e175b0f6d858ec2d7608c704e38229c1936157b0bc38589cce6a17c3315a975d42b3a1d9d0b6187b0c13861f6306b782dfcd06a0a7f293c857c4b6ea1dd30b85859142db21ed90fe785d9411aa66090ba8857e47d415b75840082f242ba61fb304c087ca43b6a17092b6c575d6b76a0bc904b197ed48d6a4c751b7287a94134a0c1f0f8f8327cb8f215f1333a8774c2ba6162b162392b9440223fbcb33ac5c2c1896164510be85b643db216b90b7085d3c463617650ba898824145d4c75840087c7410d60a6b0ee9820cc2de60c4b0fe9824ac95ca0ad50b6a9a6e43ee95fb5840087c7412c609590bac8303c17ee5a550b2256ed610021f1d04b1976d412b20c0f05fb969541a895db5a35a820043e3a096334da82b542daa0c1f34dc99182d36b0bc904b1986d43d4a60b4b0dac258c19c6086b05358774c106616f30fe9824ac95c946b584b1856bc175e0a6f0637959e47f7e0ce2b15ac30041ac60a4306b28788c124608d53fe88584c16da0a1d3d8495ce419061fb90ac098022c16b1e450b8587c2c3ba6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f1274c8568c172a1dc905f682e6c18b61f6b0ef585a9c2c4e2ddcb0b1c22741ac615c905cd8316c3ed61deb048385c1c188e1e270b1387b74c1b21e230b098353411466f512ad18598ad8c7089d20318358ae8c70a15044e8358c3e2a36e504358774c2e1641a304ab82d5c80c721010b758796c1a4e79a30ae482e6c18b61f6b0ef58241c2e0e0c470b13835343dba60d90f518788cdea216630b099568ebd72087d05f6824b2f34717c9064485a2410d2704d06b282e544e7941a38f8e93a8c14895ea3850a87a14ed454ea38fee87912ed4742a30acb8274cd54546a39423876147dc61656b551cbbf499861e4d0aeb98a8e42264722a151dc28cce46482305ab9228c197a66c30ee98772ccb860b2304d196e42914750910f8e5c28e58021e27069385c9c3ed616eb0ef582e6c1ab6613105ab59c8e13ba4922a391c28542b2e7323219182a54b8057323850a85d24192a08c8a191c56cc176617b30ee9820cc1466162b0f558792cca1179238be496cf41ac56923b82699d3292470a152b1182e3499861e250acb82d5c2f1a15d72de19120aac470a15241198c4499861e250acb82d5cd04644830feb8575c106a54bd056585b2c3ba617d3043585aac878578238fb5856ec1849682385b09808a90470a15054a98c449985602385ab96f0c2bae7bc30f7a8ad24149609030be98ec243fad7bc3841a87f5ab787089d38be857aca2a21deb0f518ebea87871f4311c08760c77016dc38f8e85c2c1556317d04a25970e2f92519124e89d7442dd615c90ee48796c2f0e42d1061b85ed4179a0b57057683224b06166c3855595a443e857ac38f8e82d842b721dbd0ade85bd43f9a15d7061b9c5f4ec865150a661d130c3fad74c3853a85d02a9876dad0f315930ee2fa4482a261c7c74fbfa0a593b819ad0c6dca0c6b0535822942fa6083305e5824ac2f3a0cbd3da197974186d7b438be49c50c1ac56b438f8e9610c16c27b913321832f4e886178d22a18774c2de60aab1f03856e28a8717c906b18772cac860c3738a1dd90ca32216eb0f2d85e1c1a4e27a11d2b82c72ec8709a305ab5590e2b6a7182b321c7c742f3a162b0ee985bcc3f160c4b056585f2c11560aab0ed5876e4c88674438aeb8c7ece2f964438bc68230ca5061ef4ac21c7c74114a44830aeb91e0c2f3a162b04958774c10660acb0555829ac2f1a5710a3c1c3004197a51830ee98352c3e961dcb0f5a9c60c186e2f970bc69a24418aa0bd704069909452620aed05a89d64473517183a72e87f32a3071f1d0b7987e2c18960acb0be5822ac15561dab2141856e43b721ebd0ede8350c15ea5283a58890ff4ffc1428384b187ffc9906177517695320ed1221f430ec28560c2cad44838be48ae1c710e44bd0ee4857242dd61e5b0bc389e84163a17690b0c821a2ee0715973a0182d84422615d7060082274d17a71030f2a82c944e0216eb05758591cdb5a1ff50bfa9240c8a070875063a87b74166a1740a481d62f4186d71038be487c741ac644bd0b758796c2f0e0d2713d089c04163a1e6d290185e74197a555d1d2b830daa407162b0ee987e2c15963b56ae01c2854132a51fd1b725d00e3e3a08c90ad9876cc176617b30ee985f4c10660a330b15821ac2d961fcb065582eac3d5615f30bce8db942b721db90f5e8350c96222b57046690ff67a6e0a22befec7c74193a09dd2e3e830dc14b20a1517cb945f483fa09951b72914f4a3fb086b18c48acda83fb7dbd05b09f3f42bae0a1106088844c114a733d389e85bac2d9627010be9876142d5621f10b2b5f3f6113a68bd3cbe9a3f43caa56510b758591c3dba6dad1ff55a3f6142a713d056585b2c3d961dd30be9820cc19e61db30f7985aac14162b370b8a935f470ae44bd0b7589c04508e17390681855e43bf20d42a6bec5764508e565105ab85bace9b9797d844e82294a72263453c125c5f6c37a0c00a8bec22743faa08350aeb82f5cc17a1edd043a919f42dfa15f4a33ec5f243df615fb0fb585bac14b6178713d0909f6163a0b6d1c94571f63e3a089d265e9aaf4fb7a083d041a85f743b7215d705eb87bcc2be660bd0be9828cc3dba1f0b0b6585ecc128a08cd04648255c3cda15970b9289e84745a16eb045191942fb7b6ebd04648565c114a713d0b6585f4c3de61db905ec8576412ae0c5704b29faf2c37b0d110f8885d02fd7b0bd72f5ec234452616ebd8f8e876cc2f6617d3051985b2c2be6298906665aaf63e3a1719062c8565c566e33570ed9820f43fba70d8a65ec2d8414b27e3caa5ec2c94e27964bd8b75912f62c8e0c2735d6562f6d4ba1596b45ec57ec710e16eb0f2a89c02c17b17c906b18311c2c8e1f6b0b758761c3cb60d2713d082c74b67b0b6d06b68a58410d1733d84529c4f4674209cb0be1828cc2e56553d142396482aa7b15d90681830f28a7b36e50435822943ba60acb389ec7d34199a1e6d0be18cf82fc7b0a1505ab930f43ea609951b72821ac18d60b250ee985f4c2b660bcb0fd58acdc3e4664dd0fe685ad42bad4c3d850a91d743caa7ddd0aeb8844c106a28470aec8340cdfba16eb10808255c18466058b7eec5e1c4f420b1d0f3682bb43e9a0acb0b658774c2fa61dcb0b5582f3416ea08c2beeec7c74710e74dd0b7585e1c1a4e27a1058e879b415da4add062387dac3f8e4edd0ee982b2c119a17dd0fa653b761ac61dcb0bd585f3416461f2305318764caf594add844e87b74db5a22270bfa87f54156a1f4d2f8c82f32e9bb164706139d572c9bb0c010be482274570e388718fd877242b920c890b4485d0417e21e2104348889c3cb631ed0f6e51d764e0216eb057587e6c2bf6164706139d5742bae2113069288ba4de026130baaec2c94d759555d850a879543b0a28470b2b8df04fcba1dd30ad99d974132a2b36bf2ec772cbcbb17b539c89397616465990bb2ec7e2c159617cb05558350c16062756b52ec28548d3a0995064c87c64bd3a0b57362e57176db5a17f4b62ec5d9ce8b94c5d858182de2e8bb176f040082f243e3a419d0bf78207c101e) (ReplayFast.packedGroup 6 0x17b937a582aac3d561dd30419858ac13e6179d3ce9856e4197a1e670f1c886e2de971f1d046187d0c8a660b030b418f5242f3a1e670b1585c143ba61e39179450d2e3e3a096320259e52c9a9708c30fa1914cc16061f9310d35e52e3e3a0aab0f558774c10661f4b0b15827cc2f3a15b93725c76f43d7a1e8cbb25c7c74115a5c4b055587aac3ba608330b15827cc2c96179d0adc876f42de95c4b8f8e8230c3e86453305818f5242f3a162b0f158774c2fa616f3057985ce42b71404ba2c59de2c19ce1f170b4b9862aef17550b285992e2cdd6608c30fa182c0cc7154b8b86618317c2ffe748ab1c5dbc2cf5664533065282b9c2c1e0a1f0ecf8217c9fe5458b8f8e8258c3c2e16370b4f82bfcdd66568ab0c5c2f243e3a09633a4585ca4152e5a8b2b45c230c3e864533058195982b5171f1d055587aac3ba608330fa5858ac13e6179d0adc87af4c9a5748b8fff9542ca166588b0aff9422ab117508b0f4b8793c3fbe4ff2a845dbacc11861f43058199c2cde171f1d04b187ffc3d3e750ab385c7c7412c6730b05739d42ad6171f6b040382432e6171f1d04b19742c9fe6160f3a855742e3e3a0963050f9d42e8a665660aa85c30042f920a150f8e8258c2f6216710f38825c419ae16b737598230c3e86453305818f5242f3a1e570b15824ac3ba608330b798762c18e60a6b0adc876e419c61e390f6c879e42eae085306ab824942bca159505e285c644de215bb0ecb87dac173609c8a7f9c7c7412c60a59285997acc158609c30fb19c6cc1ade56730adc876e413b215bf0b26957ccebe70b250ff7557ce100271730461879e48ee609810ae982f4c3fa61dd30be9820cc2b661d8b0fc58312c13660c7305359e3cc2dea1ef50f1a9d3cc15ee21f10b5a8dfac16fe2f9720799a48ae9e7221f1a8d87b347eae1f08bc79da3ccb1e76133057b5a3cea4f22f972079887c46fd66922a079cef9c18017f7385e4828542d1a21f13630820c417d21594a3b9c200418020b21049c826846fd61fef37398774c3f160c4b0b7a833d43c6a1ead293c82bdc5f2e09890ba082c44e8c17173840082aac3ba615d306a587d2c82656e7386a587d2c101a4fd2ab39c20042de609f30af9877cc3ba608330519878cc2ba61fb30f5585ecc129615bf0f92936cc15ee63b33bd9826041642164d0600949e45f2e17410ff8887c46fd60b1111745dece18021f410b26949e45f2e174110f8878443d1237eb3a3058ece2dea1ef536d9830d414fd6db395dc820029b6708011378984cc2dea1ef50564833243b821ea104c05c6ce142a1ed90fd2876e4e89a1644af59d5accdd671f1d0555960cc656156b38fa18260cf56546b38f5687c7af56708010f8e85e742c561e2b049582cac3ba617d30419878cc2de608cb05a5858cc2b721db90406827649fa60980b859c2c94d85950b3840082f2416520cb7058094ccc2c561e2b1f718774c2fa616f3055582bcc2b7245330b9c54cce3e3a179d229982aac3ba60d4b0fa582034c84955339dc08764cd72545338f8e8258c11861f43058187af43d062c9cb099c7ab414fd413384c08328413423058b719c7c742f3a5833046187d0c16067a3385e4828543e3a09630bce87a0c3d7a15b90b79827cc3ba60833043582e2c19c60aa50b5285652b0670801055587aac3ba608330ae9827cc2b721db9059c8a68a9fa708010650826842d1967d384f9892a464e17bd386818576469216bd3846187d0c1a0637c0a9e9c20042c560b2b0ee9878cc2de60c4b0b199574e2b7265d38b7a99f445c9579d38f8e8df042f3a1f43069c93d32a3a7675304345874e2cc61e633f69c22741ac60ca30b519ff32eda71edd04518584acda70aab0f558774c1066162b04f992b92e5a70bc9050a858ac12561dd304198762c18e626f114e45534e3c9a1e5eb269c200417921e910ac882632d1a717510f7c5234e142a169513788e2743e8540d385958aa4c3c661633117853d4e199a0ac91d0b85b2acea733e706b151d4e2f1a170f2da9c2e34111e4b5385b687d447b4e4f24b1a9d3e0445d143538be48796c2e7608690bf2858c4110955538fe38589c3ed61deb0bb58296c18b66bd0b8a9c58641039515386b18796c1ab616eb0ef58ce842e4e63a4bb29c760cb1b1565386b18296c1ab61f6b0ef587f1c2e4e63a505315494e3b927e310be45094e6b02214919eb5714e100268511fc38ba9c2e7154538af29d93411aa15c918a8855ead0a71ed905225214e12b20d590f5c5414e100217b505de8563419420830b7c9c28547a9216e523c99bb448b6147938f4185c8c8b615b9384d194642d727080105e487c7412c60a810b4087ec410e20c710538834a42f2e1ed70f0082c041052569305c985e4c3e860aab0ee99bb441a961f4b04de89562ed27169905a455a4e7ace1f1d055587aac3ba608330ee5858ac176609f30b2585e74197a1e8305ab9644c2b2e7b133b519f04c2f920d6304d1946442dd61e5b0bc38349c2c261fd70f568575c3c9a27a1237182c72f6270a1505b082d24122a422505769704c186e09a328c885bac15b647e33da187794171208b1058c5644e92267ac33b515244e16ae4c1304ab9c84c16c27c1304d1946442dd61db90adc834e43db21657062b857942b0a2b96b909df04c131215c904d19d742f8270c372e09c5bb42f6a082ca609c358cafc621010b758796c1a4e79a30b098572417360c5b3ae887dac3bd609a306238589c85125eb8abf1d578cc7c65eb8a3f1c5f241ac61e5b0bc38349c10d23169048e58f8eb786717d049187bf42ed61e633af1c7dac3f8d55e3860085f24131209a33ae892744a32209c90b7585fc43fe21e5b056d821a42e821de50bf687684163146e38bf685db410d15ae3850a87c74193a09dd0f429d18ccec6095705ec9b70c3ba60cf3043597d8c770270e304a287c2c2fa650e2b871c308c3fad50e38f7985aac70ae35810b9c57d8e142a2381063285aac6cce41a2b3b1db18cc2c64b632f5c9e64489054b63844e9f094c68a4eb135c687b74e09a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178706939df2c4f414afb8f2698d4ca69952fb850882bf466923306be7dc258c15fa330706258e0dcd4c154fba30e83002c9f70ac91e6283322f1f70a1504b18565457923cb0b87dc5d9410d150fbb3a98dc42c1f70c59207dcc7ecc9857f7b8592823babef7172125bd5bdee8af61db8a7bdd30b48ef615b8abbdc2c943ecd677b859287dba8ef7617b0edc5edee8b426b9106135adee3c9a5620a5bdc7814100a37c10aec82ee286f71677067b85bdc2b6e1d97052c8793483d5657b8f2691daa8af708010f8e82cc4ab4a5c530f60832743fb1617b840083324159216a10ae0826029cf70801242987c72acf70b250ffb599ee142a1f1516748db92b4f708010f8e8574c2c567bbaa93dc7dac2dd609eb0bb587e6c15363866a63dc7f1c14c5747b8b1882c12a8f7687b0be7591ee2f920d630ad28769411a9687b8f1d90d4c2eca68d2a83dc33241592080105e487dc419e22008a7ddc328c17da1e2cabddc200417920b091bf85eeee2f3a0bb504c05aeee15420980a5ddc200417921fb10438831c414e21e010580820a4c37662a2aaddd06ec57521fb306398774c10660c4b0555824acca1161bb8fd697a8a83776c3b06985faeeebc615baaf5dc20043e3a58bb3f9d8774c2de60aab0fa1887c41306179d0f1582cac2fa61e330579858cc588e1ef50b7a826d4c97709810b9c82f04137158bba45d8b11ca17548bbb2148240ce6c150bb840087bd4fcc216f4bf9dc7c743e96162b24ed85e72ee774bab0f8e972aca7a6179cbd9dc200417920a150fff87c0411020c81054885a443d2209910ac885ca4134e1fa706738279c3c2e0d170f8b85a5c2c020d010f1487a14e0755e3b8be4823442b6216310606821a416da0d0d0f0687c0c11694a3b865985acc3ba61e330b15821ac2b567da0b61dc32cc156616b31c5e8774c10661e330b158592c2b564b60b81dd0c6c16c27b9b052c98e6c142a1f1d28ed85d4c1a2a1f151b72821ac18d60a6b0ee985f4c1066080b0f058232c1256179d34ed90a6c708e1d8504bc8799c2d720804b4edcdd2493b709830f5a87a32a3b74edb0baa8b004ffb21f1d16b39f36a9db77fd9386d92b6c14221da7226d9c134ce9a17e6a56dc779c710e44bd0b759136caca17cdb8f339d36c2f3a5b9b0b155d36e1a721583145387d0a89b71d851c238799c9f36425339125c36e3e3a0a250f2a9c96c2f3a162b0495834ac3ba60833051982b2c15560a6b06658230c3e860963045287c943b4e0d6705088779c71022eb70b75857ec2c8e6dad0ffa8205c3faa16f13b2d8208c16267b61056682ab41299765b84b18358c19c63d490ec98799c2c2623f70bf35c96e1802089d065e91e6c3b4e0a110ef38e2042dd60aeb0afd8591c3dba0b2536d68205c3fea17f5059a85d0418ea0a1737cdc2ab4d4b94f9b850a8599498ba0b03177351e6e1a4a1766bdcdc2774e7355b9b8ee982aac70814b9b84529120ae7370a5936cd98e6e175a1fad0ef3828443b4d6d9bbf8d9ff64a33608c30b5585f4c1816719b1c238274cf535719b8aec875e2a3370a150ba987c546dca7a9b04358e11c3ba6080b05bc59a6e3ba6086b1b725ea6e113a38810b7582bac2bf616473e4d87b728537676b244d5f26e9136749b0508822943b4d749b86008779c444e17e7069a85d0414ea5c5ca44dd426c8ed61de6a84dc28442fce69230ed35fc6e1a060a671c2385f9c2c9a08d105d887c6c15361f6b04f58789c3f0e2c01105485c7286370a1525f582894152a1e15058a858943c4a176706b38769c13a60c590fd69586c9c360a6704b29ff64bd7a17e6a70dc340c2bb23716ab0ddff64a43638470ec28799c7dc639491be08fc5aa4371f1d27f5907acf7d61de7050b9a06c3e8609830bce858ac3ba60c4b1bd85a06e3e3a0aab0f558774c1066162b0b2585e742b6a16f4a7f5d07ac3bce7beb2f3c59fae2dd60aeb20795efae5f2e098920799d18297d71f1d3e7585d4c6dca086b0635829ac3ba617d3041985bcc189608cb0495856e43b7216d9052c9fbacdc96179ca0f5c2eb48ed57eeb8f8e85764107a0bd905338e11c1ace17e704b287c942c9a08d128b5822b4175a1ef50ef35f3aef8d61de7052c8dd24ded67bd31c2382eb413a6426b046187aac106609f30edc82f641ace1f2523b55bdae9ad609d305d691dacced70b250bb351daeac3a3887325e89c02d6d70cb3055985acc3ba608330f19858ac13e615ab1d43535ae708e1d850f338fb8cf3a5456b86008349c5ace16eb0b88824444b11516b977082db42e3a1d8705c387e1c108e1f6b0675827ac3bd617db0b1d82a6c16f60cf90ad89d42411a9426ba23587c72f8d71f1d2ad59ef4c14ce4bab0456921ac88d70bdd0edc961ae2de677a104f9521ae11861eab0419827cc14b21db90bf382f642c9a08d106b3825943e4a09d314989e72c3b4d4bab8f8e976ac11862b490f55820f47e915dab8f8e8777417ba32090f7a556ae3e3a76cb053391cac115a43233855972ac2f3a162b0ee987eb42b5a1f730b798312c159608ab0ed38285c102e1db90b7a87f642e0616f139918573496215cab8f8e952ac2d7a1ebd1408552ae3e3a1f43353087aac2dea08330ede88cc2e1571f1d04618e2a415561eab0ee9820cc2c5609f30bce876f42b71472b8f8e8274cb25609830fa182aac3d561dd3041987d2c13e615b90ede87a32ea5709630b898244c3c8a0b4d0f1a564ae3e3a179d0b15878ac12560d2b0ee985f4c10660a330fb985bcc2e161f8b062582aac11960a2b053582c2c3b7208c30fa18e11c2db21fd90f0182964af9653cb042a85f9cb057164d0468827e41476163b0fb5833ac14b61e2705c393f2e2e3a77cbbc9182c72af9709630fff87e4c111a1ded067a85bd4195a1e34a9e5c258c8b961ef5181b8258c2e2609130f1a9672c2de27208a2e5d672cf3971ead040b5672e3b4e17e70b26823445262168d0bb285ad4ce9a0a1717cb903caed971f1d0521821e4ec96434b0fca85d5415a62c01049382c9c19d609eb059d82b1c1876) (ReplayFast.packedGroup 6 0x3248ba6bc7e0c190954d7b46b8db9410d660d705355635e3ea21eb0b46bdb95c4de21fb306399835e3ba608330b798312c125608010f8e892a43b7215b90bce82f043b7a0af4a5abc33c43bb23356a9abc27f410c56357840082f244d560cc90564834242b82177121835955e2f92171d1e248761c3f0e1f6b04f58296c153641578ed882ec418622bf0b72bc20042f1a43233ab089e5c3de94657bc2b87c64193226f12a2b8d482e4af1e5b0bfd9895e10d2425785b68303469715c57840082604f0ae26f12a2bc7ecc3ba60c4b3c8b5e15e10024a9729cb856cc3b6617b30ee985f4c146615d30b15823cc2be61e4b04c0876e42b724ae504d087f64106a0af4a9cbc200417920a150564833242de208f11d699dc5cf83a09811a908774c18661de90f5987dcc2de6168b0ec582b2c146615950edc8332c3cca1fd904a687f0c106a21c8a54bc200417920a15258b82b24199208f13b8b9f074130235210ee9858cc3bd216f30ec582aac3c6615950edc82cac3cf216650aec9e8cc1a857717840082f242d4209090adc87ca4467a16f2a58bc20043e3a15b30bd98774c146615d30b15857cc13021db90adc85764bf5979178bc699e42b22f080105bc87b042af1711785788276466ad61178ae987f4c3ba608330ad9831ccf9cd76178b7a87c343d6a72e0a30bc200417920a1504ca8db9410d60a6b0f358774c10661e330ad987f4c14e60ac930f383322882f17c906b1856b46cad6817864885d0452020a1aa80bc5f24f3ce16eb047d9cf9c3e36089b0fb5833ac1a76163b067c876542eca38e705825cf9e2f9215b10b18821a42eca0cf9051d824ec3ed61deb05fd8781cbc7579e78be48326c3c7615b1067c858c4e1f561e78578823c440117ee78bc685ad4eac216f4a773d5eec199176e78bc69eceaadcf17b9058259b9eaca216eb0fcd97d9cb9ce4afaa573d77ec81e572e7937893deaa5cf163f3e73879da85cf5dfb2a7d5f39e4de2536cae73c3554580222e90ae49dc043c4d64e78be48358c3cb617871320831b414da161ca873dc59c4a6e22972de38fbfabecf0d250b775bd9e1802089d0ffa9140c2fe96767850685c728ecf1df5050687ac2b6cf1e5525335ad9e3e3a15d30b198774c3c6616f3055582cac600e1db8a6b3ce24cf0cd75678ec582e2c3ba608330ae982ecc13e64f7aa4b3d386c82cd7167914b8f55c9f023d30a0b3d799c19c26a66af33c7c749c366a672616877842c66231b0f19834e466256a67b7598e10294cf6267066f8577cc8cd6267a8339099e2f920d633233831b42e3a17872a33c5bace40d6467a8639119ec17a6dacbc33cfb8ceb4d586786008572452621e891a945419e113a0d630afe8200c14060c130f8b85cdc2ffe1e5d0f718778c8a4e6ba785c2876142f9e0aaf1f718d284614275a71c499169c19ed75a79a328db94f7a679d2a2d3c5f24e54e16eb057587e6c2b8e17c706139c71c2b925aa7052d8596c3ed60ceb0ec38261ce2a60b1cad53d84c48bf61da320925ca9e10020c0105e485f24142a1e5b0bc39e81c2e3a0b1d0ebf831fc3cda0b6d0576821a42dd216191ea887ca42b921f9105a8829942f060b9b0fb585dac2e820b2104c087bc413b24d2704ca8db9412d2086b0ee9859ca9a4f222905818340cdf267224a293c200418020bc90be482854192a0a95058a878942c4a0cf704b785fbc420216eb064d8796c2f0e171d058e831fc3cda0b6d043485ba4123216190ae482e6c3ed6176b05c2876143d6217cf055787e4416a23ee31a508c2842e826bd30f9482c84919a1ef104c059f1e18321e30a3e3c76c414c21740ade3c2db42e396bc78be48596c180e086905b6835a41a197dc78be482c742c323426a6e3c7ecc18e60a730ee9820cc3c660aab0495879acfb4171c78ae48772418021e89216885d0414b60d3504109ac2aad8f162b0435976828d8f1ec1065082602b58f1fb30639829cc3ba608330f1985bcc15561fd30495879aca98d74c78efe8d7eaa98f36e50fa19631c118578c78b759c31ab18f1f1d11838d21cd0a170c786939cd1aa18f64072efd8b0043c4e0d270fb585bac3df616473cfd59d1e3bea1efb0afd87dac2dd61e2739a3cb0048df553478f3a877d2c68f454704b150d1e43620d3105e48c9043da27d0713498c284a60d4547adc38c8a2f28f5da128b05651e113a1647061391944db5a1ea319798798afc8f17c906b1831b414da09170f1b8563c15be0cff0b7f82afc2eee0c4d0452858743b0e4f070bc35711e180217c904a0835042ce21e710ad4822dc3d6e17d70ecb83134114a2b8704e45011e2e3a0b6d2cd057e1ebd0e6f06b7c3c34ec16761f6b06758761c2cb6092727e556e1e3e3a1f43046187a0c7ca55387869a8b5cc3fea5e89042d5761ed20e0d230b758571aeb0f08a5207d5561e10d60c6b05358774c2fa608330fb985bcc15e61fd3049589a4cdef55e87865999a6cd6d54e87be438db9410d60a6b0f358774c10661e33065987f4c14e60b313043834c2f90f6b6b0598834c4c90e26933de99b8cac90f092b0595820cc3c660c730b199821ae10f0b1d185b82c12c10f080105e48294418a22686b783d1c1c1a614f078fb585bac2ed6717d390351c1e179232410f689f41c4d2637332983cab2458821f28a183c8c1c3e517d07840082f2412560b2b0419878cc18e616330f948b104130169078be48796c2f0e171d058e82db410d259a10b0c8798c2b920d230bcd833ac138d7a078be48796c2f0e427d0b8e5c81e2bf644bca903c5f24710e44bd0b758796c2f0e0b1d05f685fb4a3a564078626982f48df65dfb0b75857ecf3f5700786b185b4c19a61612a003cbe5cfff70cbf0556822fadff7171d155085c32eff71ead0556858facff7080113499adac2c560b2b06988774c3c6615b30b198d0a416915dfb85758f3242dd61e5b06939e48c4f4145fb8b929494af3f70c01044e87fd42fea0935069a9d30c3db941fb863a85d02fdf7717d062682bac2dd646fabb7dc2f243cd20a690fa651bee3cb6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x428eb20fc2004179215ad3ff785a043f6208710aeb8844c2f1a4722bff7c20043e3a45ef056a85b5416be165f0faf98fbc4de21fb30ee98312c2f1a1f74b1f7c284417920af506258792c3ba60a330fd985eccc9f545ef85e49fd3c16c274ef0ec282e1414220acf0697930b43bc20ce11c498574c3fa616330ee9820cc3c66080b0ec582aac18e60a6b059589bc46dca431d0fe48cecae9df64ef05088347ac9df58ef3bb79a3bc3cbd58ef8eeb9a3be45e248ef8ae987f4c2c661dd30419878cc15560a6b05959b33aeedf40cf23b782844187d476f850882cfc3e7e170f051f858fc86de636f859282bba86df0c01044e8358cd95e0b210ac0956bc3b621f1b044d8326c15361f6b067585bac13d64c2d0ef08296c19b60bfb0f438789c2eb61fbb0fbd8301c184e1d7b0fc38574c3fa6163306068774c10661e330ad98202c3b160aab0639829ac165626f11b7282bbcf75e4ccf237b822d43c7a1f3d059e8318c1a1a0aa312d45eebe2f921f510468821a4159e16e90ef285624863a08d5108c834bc795e3336aad7c2f242f920a150518830c41a5e4c2d0ef08e24c676615d30fe987f2418d20c990ee9820cc10d2642d04058762c15560a6b052d8db943ed6431d0f8d88e9c159d6caf9b94830042f924c2d0ef0833842ba61fd30b198774c10661e330599856cc2ce6080b0ec582b2c15560c73053582cac4de236e5057799f3ce25e1f6b0f8d82ec416a21f51046885d04159e0aeb0b758796c406e0869069785ba48639712f860087c74113a176b068d8266c14b615db0add8311c2d4e174105a882ec411360c9b054d833ac2dd609eb0bad8309c3f0e4ccf237b87f542e6a1edd065e85e749176602f1d25858c41091602f8be4834bc3c6233b3060c8246411e238f3068e59f3e18020a150f8e8227412c61db10f8d8226c15361f6b0675827ac2ed60a5b069d87a1c188e175b0ebd87e1c2e820b512667823548dee17a50b9a856543dba0cbd0bce922ecc59e0d2f0bc185b9467660d430671823c45a1162cf86b18f2bc117274d70b095b33e2f1a7946a667c2f242f921d950ef2821a418d20b6d0f9482ba41a120b710fa45833e2bca17c4a067c28443c7d7f4f860085f241ac67e4f3d27831b414da166d0f1b8563c15be1e3f0bdf879fc1a3a4617308b9663c3b0e0b870fb5833ac2ed60c07055f9893c16421db50ba082bd416a21fd50f065f93e10020d1f054f8227cc22e4617312782804b8ad7a4fbe2782cfc3afe0c7f20c79663c643d624f84009a35c13017c4fb53b9de3cbf1e404f2c27828dc3d1e177f046f9143ab09f458f04005a13e1ac60d6d0f4985832a09f17db069d95b9a809f1f3f0f2f9b63abf1f175f041b859fc8d1d778f8ec282e14d71e0bbf0b979ac3c851d6b8fa30b9f63c3e5e09cf31c7cc9c45a6e4a96bec7d845cb8ae36eab6c7c20048d1e1dd7041b828dc8b1f61172f4782602b31f0c4b0f258774c14661fb30bd99f39a831f0a1515a59034abd1f178d3ab09e45a9d1f1dd30be9856cc10e67ce6a347d143c2e1e0a8f0f479185cc22e5c56a947da05c1801628f865c85f12851f0bc9050a87c7464e226ab0419831cc17161eab13788332415920d092bdd87ca42ba616330b348774c3c6615950b7982cac2b721db9069c87fe471ad6b0f850a826546dca086b0535879ac3ba608330f19856cc3fa62cb1053993b9a8a1f690f230b969dc147d690f8400830048cee0a3f0b1f9845cd66e09810577830fc16420b2538bb834bc2bca58f7340b830042f920b510fe091bdc2b6216312afb87dac14761e7b040382354d01e16eb392b5a03e142a1f1d044e8766c11760bbb0b238212474961edd04ee977dc159e4b17254b9f39c19321fb315498774c2f3a16f3059c856e2bbef09651d3887e14120a0bc4aafbc5f243e3a089d04cd8296c2b760c470424821a474960c690f6e8aa4c13ba179d059c856e473123caca37bc358c3e36089b0fb5833ac17f61e27060383034121a1e0d0f0185a4c183a0d430b0985a0c15463056ac7bc3004113a0d631b94905dc406e2e2f10978f2bc5ebe1741114b85bac2c26235f05a887c6c11361feb0f4d8591c1546176504b287dac19d62d97050482fec180e08c7045c830344f6235690f6e5c5de4d56327114009f39a82ef176b057587dac2dd61f1b101b82ec411a236eaa33bc28548cae5a77bf7382efad4ef080105009535cba6e0c3eb13bc7f9c111e09bf06af85f5caf6d4c779ffd921dc4de217570af28235412ca4b5706ab521de460e17570eec8579451ce0d56bfdbc2854c6ae1715064c9cb4c416557b7bd5b85d543caa0b850edf82eb4a76e171f2b0e54edee40e16eb048d8326c3cb61787069385c74163a171f22dbc30042f92089d1c438c7ec6a2a1741047487ac414c21df50bfa9f4dc3c7a0c471ba6832d28d6f5f37050a5eade142a09d305d697cdc1ac654b72e5b8204cf96f6fd73dbd572de2e3e50b6b65bc7ecc176609f33973552dea9f6176b0fb5879ec3f8e7f37285b99decc8f550b7b2bd82c949bae1eeebf9bdbf5c8b415f3784ca8db9410d60a6b0ee9820cc2b6616f30fe993dead66f0aab0f558774c10661fb305d99f39afa6f0bad2e2e574de2f920d6304e9968dc18da0a6d048b878dc2b1e0adf067f85bfc3c7e0d1d05d68761c2f0e1f6b0b7585dac188e15fb2a7d9e8dedb5a79faad1bd28dc8bae0c16a51bd48dc8bae0a3ea91bc2eb4cbae5c3722eb831fab86f4c3722eb820da986f543722eb8227aa86f089d21eb82b74efae6fd73dbd87614170a1eaf04178d1946dca4dd70b3f5bf5e164a081ea7ebc9bc466ad77d7aa7d85dac15d61f6b0b7587f1cf40e45a10bbf859fcc7af0b25352e50f5ebbf660bd3aeb9175c151d4dd785789675aebaf54fb36d69431acbaf175f22ebc2bc48c2e59d7b16b9cb5ca3ad49d78fa88f782e3af1d85114b5475eb5ae26f10fd9821cc460e1dd30be985bcc159608ab055582bccefd95ad78564856cc3ba67c1cb96bc9aac6e663248b16bc58ac12561dd30419856cc18e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6aff5420c5e34eac2fb80c420c2854113a0d6371c087d7411ba0c13064b85cdc3b3ebb8104e9858943c4a096f067b85fbc3f5a21010b759e81c3afe178d3ab0978fcfdcdfb81ad309e0fb77030b61050a8274d97021e25067b72e063f5a40f3057585bacfdce9381bd03875fbc7030a15044e8358d6b020cdd056e87f8c132e09d346c0878942ded8d818fd6900fc8b41b58184e985f24142a0d6350c0831b414da09170ac782b7c1a3a1d870fb585dad63021e250bbb6c606142a40f30b1287eb464d1a181c880828542c4ac681060ba4c043f5a70c70b7587e6d6d020b6177806da063b92579153408c2043ddda681d440822738d030801060085f2509021d9105c885e442b4e0ae70fb382d9d790216670bc69d584b47e5e3f0f7a9e45c58f9bc8186b182e1412ca15b10f8d8226c15361f6b0675827ac3c4e0c070ebd9f3fc7ad18481e280a4c04113aef014c80ac2055103165d05ae85fdc7fb2080ed840c7eb4e18e5dfb349185bac18aa1f9b14989619c16a2308178007bc0618021e110588adc042c1eb300db80c22741486f3010b2e82d74101e1fad386385bac2e8e0c2704fe8598c13467ee70f477cc061802b3018ba087eb4bbf59301860085f24113a1dd50bea829741aba0cef0bd787eb4e18e49d71b6cac0042dd6086904c48221c2fda092ce280c2d85b2020cef1f2a85ebbb203f1014c80c583c2b5e176f0fd69e31c4201f101a0af85e5c2f1a4bbac880cbbf42b2e08770adb859dc174ede00df00dfffc2f91de018bc69d585ac020b616700c5bd43d6a72e10646b9803ac03c6010568b9806bc7e76172f5d71806142a16252f1f85edc3f6e7ee70b7a91d7d78020b770f5a82fb42fda09a33c1f9594d18023b1b2e9f9105b780316f523af87ad4163a783f1d8d98b7b180317c90ec387e1c3ed609eb052d82a6d880358d7043461006179209630fd9821ac3e520ce3047882c0ccffe0d42f800dfb9c13ddb001850f833bc7caa08df05b09fb9b80030c0104308fe42ffff1e27059385c9c3ed609eb0ef59d3facfff1eab1b989cc8af7ff76e7060085f24e5fe6cff0bd8859c43ce20cd704e982854f3fe08d1052b85a14d1fd45ffbf1f9a7faf3ff71ff34ff567fe114a09c8b4ffc28543d0a6bdeb8ffc285416c246ff05d88326c2dd61f9b2b7f87a14b87d56ff8f64828443b2d46ff8542876143cae6aff962385e34438172ff8ad382b9c142a1e85347f5f3fe1ada088306865b3fe142a1e85227f5d3fe100e1ffb06ad9895a89ff48ff0b1b85a7cd1ff413f35ef523fefa7e0ca50fab8583c143e1d9f042f9eafc16c256bf043b828542f1a09d3279f9f97cbbf670c737c385bac1a0e0887061394f4cc37e7dbf3f3f925fc132a697f2cbfc2c942edd697fa53f8da5a92ff1f1d25d585e7413061eb515485f9fe18021f5105b685c743f0e791f04f587f04153617410ed0856c294ff1d950f8f8358c76860d4d383f94a3ca37e0c9f298f896a4c8ff089d05f68328c3c5a1663043e94642e0ff080106008358c164217a105d087e843b425e6d04c0832142b5e15d305b28774c2c260c4b04a98294c3e5a217cbedfc5f243c4e17270fb5877ac3b0e0d5b058e85c7416da08690bf68327ca37f16b5312f586fe3e3a0a2f16de98cfc1a72179d2ed5964faad7f0a49207999d7cbbf57abf8bc69cafc2eaa5d3f16005cafef17e087733af9c31c2dd64cbf365fc34942edd4cbfb4918315452620b51184085dbaf17f0d633f2f93cfcc5be5d3f32ab82c741ada161305f69c97c193d4f3f8f8e87614408e0a2f16de82844a7a6633f069c85e741a06593eb19fc56e467d63e48be9fc274c927d5d3f8be48789c2e4e37290fb5877ac3e360d5b20ab564fe2f06262733e9524fed87e5c3f371f8235c827f178d3f1fdd584bc7f463f0f8e5b8fe3e3a423f0f6b85e34eac2463f9623962ec947d5a3fb21482c0ce6c14a3f8b19945843c6609831989508fe82be1797266f570fefcbe4d5eb61fdaf7c2f2e08d70f6b9337cfcbe6d5ebc1fc7c742f0634a13970942eca07f3ea71b72580fe81e66bd0a01fc7f1c184e1f6b0b7585dac2f0e40f3202359f7e2b721db91b10834e4af3d6bdf8f8e96d7c6dca086b05358774c10660c4b0fe9824ac2f1a16f5285d905828bbf346518235e77e1802089d0fe09a494116971df85e48574c17a61dd30be987acc2de609b30adc876e46c420d390f8492c643f921df0a56fde47c2e3972df85d8882a4caad62df8ec387e1c3ed609eb054d91c7a99bf080105e487ec410e20c71053885cdc156e1e010580820a4998560dfb23d9bd7c3cf6290120795bd7ec8f61e7b0abd949ec3af5675f8fd6821da8ebf7ee70ad682ddab6bf178d3b9d5ad7e1002162b05958774c3c6616f30b198b1c2babf0a6b13525b57e3f5a1596a6afddb9c3f5a15ad0acb821dc16ee615f0bc685ad4588e50e11b535857ed1c236e4a0afd23bc588d7e5f852496e7c11ce1f5706078307c2b3e1f9f048f856b4193e178d392fc5ad41422625f850a87c742dea0c4b0b258792c12961dd30419828cc3c6615d30b1587aac2f661df327bd856e4132a1f4325d58921a9f3f1d851899828baaf3f08010f8e827642bb22e80adcfdd67c9b3e0b0ea5cfc2f249cf633570b79857cc11e21dd305198990a9b3f15ad164f5d67e3e3a0963334f826743bfa0bfd0b8b82cdc1a7e15ad043f855fc2f1a0b4305559acdc3ba615d3117859a7ee53e0a973d9d96a7e2f1a1de6b54fc2d94ca714a9f864e85ce2e53f1f1d04b19907c2b3a0ac30b6187b0c196e173f0ad6829fc16fe0a112c4fc2004c22e6f1f04c082c243b6a1fcd0ee593a3c17956f1f8578830d4199a4f531d2482b2a8e3f1db105d882d443ea24b1f86008e77c2f91531f860085f2416a21fc10be09087cf23e0d1d0bf682fb4d23e0868bc8fc761c47120b86b48fc358ccc3e1f6b05fd8789c181a16130f06823942c0e0ae904f58236acc3f0d6305ad8201c84ae0ae90ffd8239413d60b270b095087e14b6095b0fb5827ac100e1ffb18585507eff6e) (ReplayFast.packedGroup 6 0xd4305818340df822346568e08338c2b7216e50b79827cc3ba608330fd98f25c171626f11c4485653f8231f1d04b1930b419c21de10ae982f4c3fa616330ee985f4c10661e3304058762c1ad60c73053582cac4de20ce30bce90c74d8e20cbd059194643a0231f1d04b18e21ca40e44bd5eb085bace18e16cf065f94edca83ebb610fa0930b419c20d430ae982f4c3fa6163305818340c3ba617d30419878cc10161d8b06b5831cc14d60b2b13788338c2f3a431d0b919b1c3fbc3091f5ef0ce21c897a16eb386382c7b5bc30bc904b1a1784154a16a504d28247c145e174f24b3af5830bc3f6e160f0a47842f0634a10fa1aa78615561eab0ee9820cc2c5609f31899647861a5e1e4d2db382cbb83c3cee10f268e21c897abd610b759c31c71260b2ee770c34bc71261e76fb70c29257ac20aef6dd0830fbcdc3657b048f834fd35c21e773491830fbb5c37bd3375966b87ff828ce1061f8358c2c9a5dfb38639439ccaae2eb70b75834bc1ada0d0704438309ca83e0d4d0b09991fc2c7d8ce184b18358c985a1fd30419829ad21c20d2f1a5082e345d6e0c3f48909955c2f060acf06b68350c2c260b03357064387da420c3ef070c5fb417dabe010b0960386180217c9052d821a42c6215b105a8823442e8217a128276dd865262d76185a88c20415dde761857585baca1f637110ff28f79b76c30aab0f55a6d863ba608330ae9858ac13e6f361a6168c4cb66c30b6d050682d447a6247c70efa70d86142a1e250b12bb5837ac31e4d207d9587562c1ed61b84ca95835ac3096306b182c8c13460aa30b1f8584ceca6e2c0d2b0f6584ac3a1e772079977ec187dd961d8b0903ec15de1faf108085bace18e0c3ed8b0c79dc710e44bd0b759c31c12edc1618fef85cfc3c9a75f37730779861a4a1feecf30d7c643b99ee61ab0e8e21c897a16eb3863856fb6cc31f1d04b187ffc12eac221066182b0c2d861ec304e187d8c152e1e97065b85adc3c9e0c5f0fef82bfc2ffe15ff052cb2e84150a1755062a87954170a1fcf73d0bde8540c271b30ff7835bd20c216eb06838221c184ed061057b85e359a4226f15190878253642a72105bf74187df422100c830c56fdc0c3164d386368186142a1e250b1282bdc3fde0d6f47d0bbe8619620ab11498856fb1f43d6a110807de86142a1fad7c908789415ede7a185b08284415ee1fad0ff7856fdb743164d4dd0ca4c4e18e0b512cdc72e874d420a2562d082d8413a6c3a10508ba88415edc3a18fd682bdc45e20d4904a48574c17a61dd30be9856b415960bcb053f82dfc199a0d750fe6716873d42b9a10fd682bdb734315ad053f82dfc2f1a16b5040085bd418960a4b0ee985f4c2ba61dcb0b6587f343c920b09163e833333d430a1504e98789415eeea21207982badad4316eb0adf859348df5a6a192388274d0c42f92171909d7cdc1420af7207985dac11d60aeb0f7587dac19d616eb04f582e6c3cf61fc70edd8261c3cb60cbb0bc6a52843c1276d905bf826243fdd94a18be4967fd714208d505b4954246e21b8a18ff785f243bca0be5043491f8c103a17f104d187e14da7249d0f050c5e359a4226f151908782536420b7f5b9085bac3cb61787069395424882db72186838221c184e1fef5390c227413465b930b31821f41a9a0b2ccd90c5ad42dea0c4b0f258774c146615d30bd995eec1591e321baf9a64834643080106648d46c2f660a330af98792d8a41ed218b26977eca1cdcd21840087ecc18e61dd3041985bcc18961fd36290d9f44f22e0980fc90c7eb42b5aa621057b6648734420af74490856b54c4189218ff7a84843f9e15bf4890c593411a272ded090dc6cc2b7e0d6f0b2698b7ce5be5d3f32ab82c743ea20d6d3c91829fc525238452c4f82dfb4c430b7f2c4f829fb0c430b61050882bdc114a9a218fd6ba886d24615bed510c5f2419361e5b0abd90d4c10d216310bf29dd342d61c221850a87c7412c6e9c10efe82ff42e2e0b37054e87a743d0a87c17c108b11c2ba61dd3055585e341685f821850aabf04152a32a9055587aac3ba608330ae9833cc13e6164b0bc68ad24f22e64bb04007ff0615561eab0ee9820cc2ba66cb6d7e0c20042f1a0b43055587aac3ba608330ae9827cc2c9655d2c3e0c2855c7820d15054a85e3416860aab0f558774c10662beb04f98592ccfa1e3c1995482aac3d561dd304198574c13e6164b1623828542f1a1ef572e08785457d60c35043f79706cfa23270d2e0c2855738232710f0a8afab73830a1504ec8b244b22de9c18fffb73041a2e09370f4f891c57d81d1c18f8e834e41272179d2bcf890a42c55fec184608f0037d830a15347f82a542f1a84c0d760c789c2e4e1f6b0ef5879ec1ab6b2c1046a79b06c5ae72d6d360c7c6c15361f6b04f58789c3af69ac1b80382353d5831fff5560c2c943bddcac18af9828cc2f66507ad960c5f242f321599043478b063c260ce2d160c5f2415d633470b75822a459cddcc1852cae304171a164d3d9d82f5c163e0a15726087a148bfde4c1850a82254152a84c1bab0978fd9c01b8c1c1a085f5c2fce0d5f0edf82f5c111e171f04df82afc163e1fe74060b0306164a16eec060c28543d0aef410ec2ba104165def41d3a082d85ae8240f30fd68be5d8681d741850a825dc3c4a69fed3a0c285413a6db4104bb87895c681db418be487eb4e09a746111748e204979a16eb050c82bacd199e34184bb82844d3fdc341bf73832fb06830c010be482854f7fe0a25044a82a54edceaa4104a0835042ce21e7104b8856a43b5208b70f5bbf9037283089d0f6e8311c148e1f6b067582aec3b76a1410fe28235416ca23ecd0a0c358c3b2a0be5314c7f906142a0d630f128765c2eae09d30fd68272417361f9b062d87dac2dd61deb0add8789c4f421627369c835b449ea75d0d520e2104194a16e7046b8783c3c3ef44105b08274d5882176b0fb5879ecc8f61d855420858bb58830a1520798789418edf44184e9b6104c8f61d7b04f582a6c3b620ad10bc69d585cc01d8418ec2858bdd083))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6346c3b8c5f242ed634271e6487dac2c327424d5b8ce6c418225ac715d49dcecbd0e4e872ac38db9346e30a150f72827b43fd1fd718644877941789dd7186b28d8d33ae30a6b041999f4b5ae308010598a71c41a61f5718400876e42b7285710559820cc2c9665d2c2b8c2004166246c70698765c611560aab0b818230b52e3640706269119b12e3be711fc37c5c6e05a1e62d8b8c574c2c661dd30f198312c15560b2b32847f9c69b8e2ba8df38c574c3fa6163328b08774c10661e3305559b5836ce356c70fa1759c62c8e0c272a61799c63e3a179d2d3d876f47e51fa718f8e82af42b7a4f4d0fa17a9c62af6178713d082c742f920d63287d8dc441aa621e6d138c5bac184e1e630b318248c3c4623ecce38c2704d775ec718af28309411aa3d610add7d1c617921f290fc68b10328e308010f8e8c9c4d6be098104198dccc2ba60bd306199c77c3d160b8b05358774c2fa60a33254b823c43d661f730b7982b2c13660ccb0edc9d3cc129a1fd90f3287f74107a21c8cbd8c5c4c2b29e7b184918788ceda5c7b1860082854113a09315b30b774416821f59046c8336415b217970b078213c3c9e0b81042085c3c3c9aa9b10512a76c75b621e250adb6b6c6142a0a49044885894101e17f723189668573620b95062aaecc5aa61b9b1ade68badc45d22f993a306a6c6142a1e855298856dc1122b6b12de6959445d6e16eb0f4d8309d3d620d25040767ac645d2746127c0858245f32080efb58c2d944b75b6b185ca831543caa1d8505c2877dda56209f6fd58cdb9410d60a6b1a328774c106616f30b8587f4c1a16c330e958c2004142a1f1d639887b643f4a9f310407aecc549621dd3069985bcc101638570edc824e41a72c0b10b08692c610021f1d0ae98242c51ae80b10f858222c2fa608330f798282c70ae1db9049c834e41302c0b1ff6085e7301630a4505b88772447d62ec6cf98c58ac1a560b2b0ee9828cc3c6616f30b8582c2c2c66c3310edc71cc62fee27870407aecc619129530ed98c2aac2d561eab0ee985f4c106615d30485858ac3e1609f31899b0cc610020a1504078a35d2a620c896a9887b643f4a38570522824e4ae99d53199b585fdb2a6315c916d482f134a630a49235bbff0554620b95062a879543b0a0b850efb827dc142afa3105b0930b43bc20ce10ae987f4c2c661dd30419878cc10161d8b0639829ac165626f1218e85ba415ca15950fd289e1c2fedfa31fbe89ad7c6e6626f1254b82a3b54638a316518c2c94101d8a31c7e88223d906217830fa196d4c7a620a8f3328827dd3862f7d131c7670c6985a1de106708574c17a61fd30b198774c2fa608330f198202c3b161e0b063985fcc14d60b2b1378a20c390632bcf0efb620c617920a150bc18e24c1a865b531e98876c4cca20ad104fb90c7416061fc905728bbc4f1f58fd185b0a5f43efa308010500950dcc4ed97d184479be1ce18e16eb0f5d82eed87a21df773609507c16e21e8f054785bc4101e17f704d182b143b2a17c4e1e8c203c2bca747b15d66f7467dfe1db0eee8c2f2573a20b290f6b82cdc196e15d70f26a97442b2e089125cd69746142a1e25050a87a1499bdb9d1860082854113ac1617328857543baa0bd50bea8287c3bbe17810620829741aba54d30f2fba5442cee1e25050a87a148d6e8d51125c82d8532a216eb05dd8221c2b8e0c274d68b6b46164a0ceecd68c33bc1ac60a4306af9275cdf0e3d310bafa4d4411be541f04978da5c2bcaf7510bd78259416ca0ccf54688584c3c4e0927059385c9c3ed60ceb04f5877ac3cf60ac7061d8356c7cd23726d468c764c15460a630ba28cc342f8a1fc50b7487fb43c721e09058e856e43b0e16f30fb58774c60ae168342007dd462f920c450b78bad443ed60a5b0434858c42b623f110f6c88c1c9fadeb518bdd8201c3b0e684f058e90494666e2fe0c9a8c5f241ac67c4104d182e243c5a0a63043482fb45f22565305498348b1aa31d8505c2824bc199e99510b75857ec3bea0b61736085d7c15e2638ecca8dc31c1abde9518be4822443bea24b90f7d827ec2bf61dfb0f2a82e143ed60ceb0b75827ac14b61e270f0d8326c2f0e27a1042d82c743b9217691a8a7994730a20a250f2a98dbc3c9a82516528953ec11225dfb04bb72946aca216eb0575857edc4a266e704bb78946180272df59b09955b04a30a150f42a9144aca216eb0575857ec2c8e0b253aeb9b6b4dece0cbf352e822fb48a354fb17cb977ec197e0b25352e87bbb30a30a1561b087a1555220b6175488247c1a7eb1910697876153f2246b70f3b903cca132e760cfc8c30fc1ac6164d2efd9c31c81e616eb0f3b823ec2b8e0c273f3f8f4c46d2e1d95407087dac3b0e171d058e835b4147e79df6ac8b0e44c22ee0e10b1f70e4610020c010f8eb66442f3a0cbd28c88bf8416a217410590974dc1301d59184ee8ac9c12ca0acf0aec88c1c4de2b991b88b92a5bb323162b04958774c106615b30b79831cce5cdb191f348830fc2c9a5dfb3863903cc2dd61e77736085e0d2c220acf05c282344fcfe2ee104b287ebc2de20a3ef348cdb9410d60a6b0ee9820cc2de61fd34d48c24ac6265ea918f269587355230a154e8887d4c11a60d1504cab0a44123e1e4d5ef070a4612c6a3110671821ac18d60a6b0b358774c2fa608330519856cc2de61e0b0fe9824ac3fe6f091235baa2443c9a657b207d8ec6b51230d2f061f87615da41f091cf8891adc3cee90918577830fc2c9a70c7349185bac18aa271b184067c4610021e4d32bd8e21c897a40fb05c285bac12360c9b0f2d85e1c1a4e70c713d082c748b6e1f4104c0acc4470ae5f7b18996cc4610021f210b50833248bbda311869f87934710e44bd0b759c31c3d7d9d1184b1b9b8418aa1d8505c2a944411c60d3f1954bff057ac1a511d6f082e35fbc29e1106978e21c897a16eb386382cbb92230a150ae987f4c2c663a1b0ee9820cc3c66161505fc8202c14d60b2b1fdd678462f06d0110567830fce18e16eb4b08add843ced9611850a8258d76c2) (ReplayFast.packedGroup 6 0x92a98bb58f284fb8da2a98be48309c2c4e59a10b75877ac2f0e0c5b3e906b2a62ed615eb28a887dac3bd61fc704a39b6b5e2e21deee254f7ca42b9184a9844e85dac2bd651510fb5877ac3df6094736d687fd42fea093504be87b73c1530b9b042db02a63ed609eb0623877ecf46ddf298600b1ca42e820b516d94877241736085b0fb5827ac188e1dfb1c3871ca6180217c90430822258801db298be482d4417e23cd0d594c78c43ed60d1ac594c200417929bc90fd8821c418e20b29059b832dc3c020b010414858a42bae09d30bc6b24a44226aa29045287c75f252179d23519a48c17adf929865e97ae4ec8651913ae892744d061c929de148285412c61fff65148565d54527b917fe48260c3e860aab0b5587aac13561dd30be9820cc1466098b0b15821ac13e617730bc59e74caa661db90f4c82d8c52123d16d514c2294b5c5ca298b56830dd44527bd314238315d22420bd6d114d7445ff920cbd31889ed0b7853084d56148565c13a6f428d614e00242b6677a105d97d0a6f72209632d719d585ff9209830f5a87d0c19ea0aab0b558774c2fa60d4b0615821ac1096553305b187ffc101a1e354964832b43bd9ffc98f8e8258c2f3a8e090b15824ac3b721dd3041987dcc2e160aab05358230caa6609130b8982c0c7dae1fd8cde4c2f2412c6954968e482a942d4a159f0fcf828a41252091f043b8274cd97ed9c90498be7243ba615d30b15b9724146615f327cf9a48c163de5c9850a87ffc2ee6178b15347e726142a1fff78e476726142a1fff1623830442ba61dd378e4c2dcc3b162a68e8e4e3b242e7e0af704e9abb24588e15d30ee982aad0c4221f11bf56bb27bcc2fa09751063b263e3a096363a4a8b243bfa1ffd054e87a7465528e09055585aac3d561dd30be9820cc2ba60c0b16238274d1e1192c984c192134c849a2c984e985e350593be711623a9d255e92309b466482eddda420976c664c22943e3a704d349185b3c165edf49046187d0d6ce216830ee9aa8842de616eb0edc8341c110e0c2705eeb65c43c260d63213c83534f84a647f0b0977d26cda631df2a2985bbb5e931f1d04b1b6b84f7a64d4b202575d2616ee0cad06bb79d27bc121f1cd3a4ea78443e1c7498f3b8274c114a9090dda4c5f243cb6083b0b9d855ec2d0e17870b639913410d1d34985758766c3f3615c927268969c5ae61f6b06248586c3e360a31066885ac31a930c3f7aa4dc31c526216eb6bb0655270c129e490508834fc123e09d354488e24c171a1783061f9c31c2dd6824950a487954170a96110567685261ac62eb7316f9955d7c930b1d06b68e0e33c9309d3672491acc123dce49f42482e35cc92178d069f759264fd60b854504799262f1a8a48d324c30054e420b890bc485d0416a272df05ca831544f0e2d96c524ff124197a0c3f386385bac15de0b252dc9a0926eff60a3efe24eb1251c1215b95448b47057091ac498f8ea51243b720bdd5448aed846191944984f9820cc3d56a89118648340d70930c3f056782e152241e849e444834fcbd0e9e8935b3be624f7a60acf57c485bcc13e61dd30419858ac10d61eab1690aa2435f1308010f8e8358c3b7215b9125485b6417ba0bd9057782604118670b30fd7824e42d420aab0f55825941a5e1dd30419856142bca1fb305d98e0a411aa26f105a4879ec2af60b710fb585bacd53e09070b838789c184e161306a6991fcdf99f989850a87c7412c68e090bce856e42c56092b0ee9820cc3b160aab06398230c3e8626f154488f5243ff297b0cf44c200417921f1d064ebe9c551121f43246994584155616ab0f55aed85b5c21dd30be9820cc1a5e0acf0f99833cc3e96162b0f95821ac11e60bb304f9856143b7215b922bd878e540120aef385987f643f5e15e50ae0825941692aec10f04bb1c41346ad610b1f877a4139a5052d444c560d5121c8898f5687c7412c687090efe87ff4153a1e9d1954a3824155616ab0f558774c2fa608330605a3c272e1227eb0657bb4843d7d9709d2e082f3c170a91210f5f61c26b0d61db90adc87c7562126b677284b34242f3a162b0f158774c2fa61f8b062582bcd7a129d09067a6f42610020bc10f1a67426100209a10bc185ce39a1308010f8e82f74107a17d9172594bebca1308010f8e87d0cd4c20aab5db08774c19e6162b0b9c85e741342083d067a6c42610021f1d0f5e876f4167251613530833d417820980ef04c574ca2c22e070ee987af45e518e098f8e85bcc13e61dd30419858ac3d5632a90bce61826c266173efd04cdfac170a21f10fe787aac106609f31032628274b820bcef904c2c9417ddb20984e9879354411920984b288444b28da209bac39919c12eed4090f2a959442dd60aeb0afd8591dc4a26dad37b39ffeba8137207290385bace18e7ffae204d30b4135ef8098edca80242b71d809861b82ab43fade809a51daf9c46ae2f7f0c404c20043e3a179d0aec8e15c3e421738d004c2004c0da1f1cc004dda4c1429fff1b428a15c43b71dff184e9b1ec33fe30d6934e07bfc6189a6746d7f8f8fc49476fe717bf8c20043e3a0d3104e887744fa0eb3f10ee982aac3e865da104c1879ac2f3a1e33245d829cd2be1b3f184008574c3f6695f0f1f8c2004142a08d304ca8db94c852086b0f358774c3c660cb30539834c413a21dd14af8fd1c41301e5f1864aa47c34be30a15054a8265565e20a1504ca8db9410d60a6b0ee9820cc3fa60cb30625a2bc323e308010f8e90d1cab766c3b45788312c1496164b04a59a9843ba617d30419878cc19e6162b047987aac3be608c355788327417ba09b9065085ce355e31f1d1243988c315e31ef556b885bd365e3080105e4828a4123e53d34c78a93c43ba615d37ab8b83c413e61df30419878cc1566094b0598827043de9e4f1bf7d87afb49e30b33065985bcc18960b3133e88794331e325fb70788574c3ba616f30625876e42dea15d97338783c61002f57104c0827cc3be608330f1982acc12963f26d7b8c574c3fa6163339b08774c10661e330555829ac1656)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xecd9d26c879543b0a15c9051682a24163a1d875594a300349b34b530be48f4c49e4a0a0d0b8e8761c3ed60a5b043482a24e8c21ec90b928582321b30a592173783661ac617870693af9244f41ff598fc6ba0237eb308011f6f87c733eb3096306258ca642c95cf598b72b08631eb3631173ac7dd663fae1ead0acbaac6416ade759d1cc85bac3cb61f5b0f1d85e1c1a4e1ea77aac87f1c2c4e1f6b0ef585dac18b683590b2682bf4187dc359857e8247b06b3c01942acb5564a132871966acb7fc35ab3be711623735662c9a603f75cc7d5672ab2e5596aacc59342fad9559e20c8779bcab34509284cbe5650ab3164d0b8f7e56615fa0a150f8e8258c3d0a58e1662c8567415860a7f6ff887ab415eefe5905318268c3fddfe598be4828541ac6fc590b098588c11260a9306498788c123a0d6f0bf68589410d2d2596c0c85d4415d20bf105c2bac64e09a163920798a4042db5d25985b09c134c68a0b950ff79fb4d68b1fc59844e8328c2cc6163d59ccb2e643fddcc59c38cb7fc42c9ae458da2cc2624b661d4598f31983656731e459df389d584588eb85904d185bbb70b3089d0b318298c2c7ab399065e831f5d73216ef06b1b2e641312161305498788de732db9957cc8db954e920b2ed7ccc21ac18d60a6b0ee985f4c106616f30579824ac3b7215b91ee9ab8642e71db99850a8589410ddeb9984bb87ab4117dcb9985f682f9444a1f3998ec2bb1c36733089d052187b7469ae09fcd1ccc2bac3f360d0704438309c48e2b59905be8598c1346f598c6ccc2bf42e7df599857e82bbb6b33c01968cc82d84a1328719420c95424588e0a1164ccaf9c410eeab190bb772666180217c90b38877243b2dd199860085f24142a96990b38879c419ae09d70f9b85adc3bae59ff0ecb87894106eb6998f569185cee759699fd8ca9a63cd330b9f5b8c69a662c9a171f5b8c8257c142adff1554c8789412edaa99c54c963cc2e7d8a998400830043e3a16ef2dc9a9c842f120cbd0ba087d04163ee74904c0abc643b7215b904d0830fdc932f7e90aec940fbc9331f1d4f8c8774c3ee6170b0fc58312c11560aab570c8cc1c12560d2b041e820cc14661fd9053582c2c6dca28d704619d4ac2e059f198b159d5855c31af198b798774c10d636e52c356dc663e3a099d069f823ddbfe21ead043f61c662c9a095efd8cd03cc2b9209890b2685bbbd6330b8504fc6ac661312a720e58cdf6e41a7d8b1984c485bac1a0e08870613a9c83c63317c90f1385c9c3ed61deb0ec38356c4a519d198426b8063da3309d33ac36b4662bb209d93fd663466142a16f304f98774c1066098b05c58f45b8a330a150ae98ec5c17a5b91986238591c128e1f6b0b75877ac3e361e5b0af58c99ba2330a5917cb953ebc2332f975bf4953ec2dd615fb0b239b6b4decd9e19d904b7fc3dc3340f36da06b86610021f1d04d082ce419ea083d0bce6586744e29a18f30cc22850011a619840082f243e521e510af485b0500119a19b2739c31bd4330b3f0626826fb94330c01044e857543baa0adf05ef8357ddfe21e5ee10cc5bb418a582198be48266417320868ee0cc285556e2b17172f86b0663ffe15ff1a50822bbe8331f1d04b185ff410199419be1298d14aaa661d2e20cc2bf580318419ae3087c74e98e0962ec0cc7c7412c609c306b79c6cc3f9d8819b06c90c83e0330987040e6c066e2a615c8e80cc2bf43cbd9019c4b8abfc3c033be711490abfc380331717054b9ecebffd308010f8e82b542daa0c1f04ef9f3ec2cbd8fe98b268223befd3af714cf46dfa63cb6178706939105bcfd3089d06b18330c2b861dc305e185f8c2d2e0ab70b278217c2fbe0bff062e825742dc615e374f487cfd9bd20a4304e989c053bd316eb0ba38309ca6adcde9850a82a142eaa1e550ec282e143d5e082f057ea6aa42dee1e250bc69359b33d32c4757a47a7a62f92c1a90b7bb4da5b5d21efb0afd87dac2dd60d1b052d8326c2f0eaee96234821a42eaa3a26d774c30042f9208a963748218580021eb10baa823a42e39c6e99c7487ac417621d850f1876ba62f9209d37c74822a519d2dce905ca879543b0ac2e90fb587f1c8b41c2e984cd8576c2b76628f0fc4773a6180227010b7582badff521740c674c30042b02fc69427489c042dd60aeb047dadea309d31e5522d07e3a62f92a0e9060c85864163a17870fc385bac13d60c27054d876c43caa0a62d074c30042f920869052d8596c3cb61f6b067585bac2c361f1b06438761c2b360aeb058e85c7596d215810f308218580021df50f5882e1502d1cb698600821242e820a2d44d474da62f920a15523482a142eaa0b950f2a87614170a1e254334bf9a416fa99a90fe38209c184e0a270fb5833ac2dd609eb052d833ec3c360a87064d85e1c3bf60869058e85c743fea09190bf687ac5d3528169850683343fcd317c922d087f1c184e1f6b0b758296c2b761787043487f14163a17ed0bbf9be6c2cfd86698be4822a554d21dfb04f58289c8b41aa698600a09a42b02095122d087f1c184e1f6b0b758346c4f518269a2d0bf1a618021fc704138309c3ed60ceb0b7585dac3d0e1f7b0bc3b2ea42e81e469c9d482c7348d309d33e5b711a62f921efb04fd857ec3ed60ceb0b758296c150e0c9b0bc3821a43b620bb1258f8246416a20ced0f0e7fea612a20bb10f8d87dac17f61dbf05b6834d4181a22b8dbd4c30042e82fba90ed882ec414c21f5139b87eea63e360a9b0fb5827ac3d0e1f8765d4c2c742e3a0b6d065a877d527530c75040e78ea618021db105d892c7c14c21f6b0efa8761ccece0cb4d6d4c5f243e36089b054d87dac19d609eb052d82a1c3f0e0869058e85c742fdae9a8ccd4c2df410c5e9a98600856043cea89a98efa834d419d9b1a98f8d8761c660191a98600856043c425346e0d4c229413a69aa8ff54c5f242ed60aeb0fb585bac3e361e5b0ed8a7fc41761b6a98be482e6c3f361f6b0b758326c3b620bb160008306471d19aa9d15491683d55317c9183393e041536086904f58586446ad) (ReplayFast.packedGroup 6 0x16250f12a12a4e40e1e6f0fbbb82a42dd61e5b22fd62117d582f0458fffa12a4e40ee0a90b7585c6c19361e5b0abd85fec140e0d277d82b6e1416fa26930b31824ac10660c735dc289bc43bde09a36a82825fb770b1fff75c276e163ffecb8575c2f12a43eedab85b918877bb970b1fff6d829c75c115ebb616342930b417a61fd30be9820cc2f060d6b05358350c3bde0a1504b18358c3ffe82854cc282c8c13460aa304bf8584c3c26cf5906716661612c60d630fff8298c2cc66dad0b7e8291c3c8e0ceb04f58776c3b760cbb6b4287e142e8a1e23046a8584c170a1d9319148773bad0b0c010fe285f142cc20cb8e342c7ffc3bdecc854142a9c141346166336d685bf4148e1e470675827ac3bb61dbb065d87e15390982858be482e543bca2bf12792672163f8a17c50bc4832e3990b0c010be48358c3ffe30b90457b5c1412461e230b0988fb43f7e0be50b319b6b42dfa0a470f23833ac13d61ddb0edd87c1c160e0d4d5b82825fd1e0a1741065c82d44184a67c70f5863c1618ea178905966dc16155a541eeb82c7ffc14c609a35382c25fca83e0aad0fdf7ec163f8ec0a9051376c163ffe36e50435829ac3ba608330b7987f4c1256f3612616822bc2b721db90ef7a802461721e6ece82c7d5412aa72070b758796d6581f5058be4820641091d505f2dc87efb2a0b09d344fca686412aa5466c282f3015120a09d374828255513f1e905bf239c81c2dd69a18c482c5f241ac61fa90f548278c17c60c77062c8274c114a84a93903b82a42dd615c9064d8561c2f0e171d058eb681597f21dfb04f58289c2cc6162d040e76816db5a16fd06238291c3ed60ceb0f7d87b1c3f8e0bc70600ab015d80a412516b985d052752086123b37b0162c5a1da2d602c26241039cc058be48358c1492a9f90fd487694174a0aa90f548278c17c609d3052cb77e5eff26dad06238291c3ed60ceb0f7d8321c3b0e159b0edd8261c2e3a0b1d33bd87dbc103a09a30fe285e2596d1f7f9e5fc87bec2bf61dfb0fb585bac13d61e870bc38289c163a677b0b31ba7e41039cbf986009e8dc3fea17f506238291c1a6a1f6b067585d043b0e09877234777e6113a176b0475857ac3ed60ceb0ef587bec3b0e098704a382c74db5a7d370ffa824d43dba0875040e7a7e613461f6ed4fcc274c14b289f98be48358cc8ce0c6d0b8e8761c2f0e1f6b0b7585dac188e15fb3d1b67be6113a0d630fff857f410060c0305018580c18260a130f8b85cdc3f1e1d9f0aef85ffc10ba1e5d0f718778c13fe2471052cb4be6142aa2b9067ba96e5e77209d3063f8789561f226f10fd9831cc3ba608330bf785bcc3fa6092b2616bcd842b720aaf0f1c876142bca1705069d82cec3ed60ceb0b2dac6a361f3bbb947bc82bac2dd627013d03876143afe0aaf0556b96e576c2cb79235bb19e31ef30c014f3c875fcf40e16eb047d85bec2bf60d07044383535c2f20c5579bcb35e42e81cb798ec5a6d841715f3798be4834d416a2090d37fd8201c180e0b6d0fb5833ad5b520a5b05c38c5843d61cd79863ab25e43b0e0b870fb5833ac14b6175b5cbc85fb43b12092cdcbcc5f251802086935e385cc45811c9798b8e82c7416da17ed50749f1042fdde179860085f24c5be171d058e82db42fdadbb8cf3cc2ab5cb7246b73ab3bff058cf227010b75823ec2df615fb463c719e612c60b850ec285f3c155e541f2616833843bc215d305e987f4c2f061dd30be9820cc1a86080b06b9829ac1606431d0671ab1e63fa20d0951b8631e6180217c9050a8258cc5be2f390b8e82c7416da92b90ba082c85c7521f1b0fb58296c1a764b1f043485ba41a3208d5044285e94155e15950bc19507c2dca0d432616877842ba61fd31a908774c106608f10599859cc14d62d0906716eee63f1a9018eddcc21a525720a5b0ba087dac3e36e3a8f9dcc2df418fe09d30600828544d261e250495820cc18e626f172dc875fcf40e16eb0575857ec3fea17f5069a907ebcb730aad3216696e6144a1e5506aa831fd5d720b7d060089c04c5be16eb0b8e82bac2df615fb05b6a4ae42fea1741063a875fc155a26930495bbae65a6e642cd75cc30042f922701316f85bac2e3a0b1d0575823ec2df615fb05b6a4ae42e82e3a90f8d87dac14b608690bf6875fc155a63d6c95ceb6a416a24f24d15cc29241802093104e982294d6f6403f596c82e5418aa0b850ec285f3c155ef439705c82df43cc61ff50bfa9761ca70e17410530879842b921f9b0b758326c2f0e67670f58782e618020bc90be48285412c65067609c83254152a1e15058a858942fde096f108085bac3cb615870bc39e81c8bf6171d058e82e6c2f361e6d0576820742f061f6b067585ba42c323d510add87b6c2d761f9105a8828342e820a390efa87fd416420ab504b08309416460ba349ec827143ba60b710b3982aac12d20d430f9482c0c10e60a730be9878cc1ad61e6b1204704e61802e8391b728790c10d634650ee9834cc2fdec23905cd85e6c3f361f6b067585bac19f61e87054385e1cf40e171d058e82db4103ae9a91ea885d043f220b21333d827642c21c2398600857243b9271c7064485a24d78e1741067582bed2351f4398be487bec2bf61dfb0fb585bac13d61e870bc39e81c10b6b019058e7a0e6180217c95f6c82e6c2f361f9b0fb5833ac2dd615bb067d87a1c150e17873d0385c74163a081d05b682bb42f0616e90b0c8f545d3521f91050685d043bea0b2104b082ad517b20b23061285fbb17b393d90ee985bcd6bb267dec9ecc2004142a1f1d0ae987ecc2c561f2b04c08b90413b20a6511148340cde9a179cdaecc7c7412c60d330b7982aac2c220d4304ec8340c16061eb9069c85e743c56092b0be9820cc11960d6b05a5829ac69520ce30bfc8314b7db30c010ae4877258db21df50f3085d041042090d040387dac13360cfb2ca671b6618020d350ba08222410c28c0135e385c7419d60a0d044d87ac365b3176b3088857243b9292a90baabfaa305b31e1d0faa8587379b31d870fb585daca9f5)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df7044782344a02de215c4b2b7394171aea710b7582bac3f360d0704438591c184ed8157c0aa10543cee40f30ae4877249f02eaa4c20ac29253029f815b261a605486f5d815b2bd8779b302b657b050a8575c1a7e1e254ff282d84985a1fd30b19820cc3c660a6b05958db944d2686a4cff2e2f94128636e56ff8821ac14d61dd3041982bbc2de61fd304958c4cdf0121faf5448830fd2c327e7f52f2a092317cbd3e5175bbfd950d49d3e5861fa37944d2693650b15824ac3ba608330ad9831ccfcfee31966f2e0b94147d8de5eff89f9fd0492e31930e982bbd4bcb17c9044e8268cb726a721063e82e2410d22f910eca8e1145b2df1e5f2dc89a4b63cb164768f2c309dace2aea523286879617921fe12f4382cc41a624e872ac38db9575ca26930b15824ac3ba608330599856cc18e6a6191620829a4cff5bae5840082f24b58ee7497ff885bcc3de615f30ee985f4c146617330bd9a571385cb95496ff860b96eff652e6fe72c2275cf620d62ee72d95ec3bce15d7069fb1394a132ea716e3285bac16fa0aeb2079b399389cb0a150f3b87895daca0b6140728349c2dd60aeb061f85934fcfee319051f858fceff6274b6ff860397beca0c3effb2c591c184e9364efb2c358dc0c2164d2efd982f42dd60c2749b2b7fc5ce92906506979f9fc7a6236970ecaa03843ed61d870b8e82c741ada0a3f0b0982fb4eff5936585be89a4cc3a6d9650b1f98b5c552608f1051f67597ce92db44f6b2c30fd5122e0610b2698b7cba7e912132ab85bac163a0acf06138966416fa4d66ecb2c591c184e61d341246a596142a0a95230b6259612ea178d69d2b1065dcca1fd77f328565c3d5a99a4ff32c2bf5824adc6547ac830dbdccbf265057eab5639ccbea7143b88badd45527461117485bac2cc61e635b54baaa49f0216473a008be45214a702d19938931be4cbec654132a3d645f2edc65207982df528318265857eb7fc5378a4278ee32fa9c4cfd6db40f632f31953349ac658b26a586398cbb3a5057ea3d645f2eea710b758341c110e0c2706a6991fd30caa14975cc66196142ac0650f5687895ce9208bf5fd285cbd20cb30a11378a5695d689c065ebd282edc12eebfa586b19f9fdc6323d311b4b8584c3b2a0d6d3312a0383af4b0a151a50825dd0f4a0a954ad261e96142a0d6353a49f9fc2c4ae3190fdb85edc2c2609a315cc6ce965496d748e9d2c5c5db34a0afd6ff8b2c651eb22f97770c6f6966dca086b0ee985bcc1896cda58adcae6943b71f5a5a77398b5b6b4b16ad47ac832fb2b4b36e50435829ac3ba608330b79a6a43734bb10957cc7669615fae698ccd2c2bf5bfe1e9a584738583c143e657b048f87c7c2f1a9ea50f56971e4195a087777528be5d86b2ee18cf52f0d65bfe1eea5c7ac8327b5d4b089d30e985a8c3c4e1edd0fb587cf43b0e15f5061682c730d4b8b296ff87ea970a0a17e6dd52c20043d02de2505877aa96f19a4bccd552c2a3d694ac2a547f488ba49f0217c93a308db648f21c2a58f269594490a27461117485bac13120a8927c087a6ded621608da52c7a3d824a170f0f2696f34aca22eb751549d18445d216eb27c087a6c3b36160917cc831242fca3538c852eed242dd60aeb0fcd82f6c2f8e0c270ee485725ee4a941947ac82df5b681f725d69287655564a6131064485a2414b6165b24b887dac19d60aa3780c9b133564bf325232682595a691f3258be48358c2c6208890b0c925c4d89a1f6b069d8789c964216130549a20635a4b0c013b26a94942fca16310444a9b04d79a1740d292c5f241ac6086923268296c1ab61f6b0ef5879ec2e4e08d50ff28584d1032162328a9784963cbe54d374a87049615fa0cad63d87f89613127c40df12e2ca58f61de25840087c743ffe165904ac8356416b217a7043382e5c3f2e0a0f04878263c3b1e178f0fc78293c2c9e09010b4e8274c15fa2471052c959ede84a0c556612826dc3f5a1ff70f8785934bbf640f34dd073096142a1e25170b7d0961262178d63e2939ec2de61ef30af9877cc3ba617d30519878cc3f66084b0bd98252df78a0a1113788f39d804a08ad3f2f70097d4e216eb06838221d4f8a1ef50b7a83324156a1e350f0492e7c1a9a168f3e2087fdb4f8b1ead064771f16142a1e257de2c26dc3f5a1f0f4de2c593495ce6922d5e2c341c110e0c27558c7cf1614b2dff0d9e2c24c5b981d3c5cf7c826fb278b0ad70f078787c2e3e0c4d05d6a14137b8b09630ae987f4c3ba6083305559757b1b8b1e5b0abd8349d04329ac0cae2e98643f920a69730cacfc30b8b1fff0498ad984115aaac1050a87ffd5e8ae1c53803a471410b2e244c8e2fb3155d89e1c58f138349c2e4e1f6b0b75877ac17360aeb06adba5135d8bf2c50be4828543ffe1e250b1287ddc3bde1e6f207988404e09a1fbf0b75832b43cb6097f0434877958989f2c5850a87ffc3c4a16250fdf87ddc3bde1e6f0656825fdb98b09a304c4bc313d98b0a150fff85d54172a1e250b1287ddc3bde1e6f4ca2b1316113a09a304c4bc31481e615c94a0c82e6ceba20c7d3c117c316113a176b0475927443ed60ceb0fce82e6c3f8e1dbb6a2c82724118a6d38d7a2c5e358e89cf45850a8258c2b2a16e5067182c0c1a86317b1be071d163ffe9d450fbb87ab43f7ddb45985089bc5d68b0a1504b1aa78596f208c30fa18d6042b06fd4511c085c4d1c123ac8fea2c258c19c69d7139126751610b2d9455aa29c01c1a4e67eb3e126d517dc8abe711623b1513ca8b1f1b1f40980fb8a8b1fff53a4822bde28a1deeeca2c7ffd328b5d0504bf7a516142a1fff7122903cd4489f14584d1826242bcafe4520799c134b66263312a297f91611d649d10675876ec7495ee458fff82e15efd21dcec722c7ffc2d7e0a154e229c01d348afa4504aa87a15a889fa45850a87a153a0af044cd22c28543ffe0a2542549c81dc15216eb0f2da8915c48b1e250fbb68916180217c90fffa08642b92ab850ee4671163c4e0d270fb585bac3df60aeb0b239e8dba88b0a150fffa2114144a) (ReplayFast.packedGroup 6 0x4c2d79b0be0242b721eaf040f9c2cc3c7260cf3f5d9168312eb08a522d087f1c2c4e1f6b0ef585dac14b60c5b2079b9fa48bf61e4d05b787cfc4d264ae4c73ac9a4d34ea4c2d79b0be0243b7215b93859ae9d5f4eb309b75da6e9d61002ad190f8e669d610021f1d413a82964588e4ae50edc856e4626670b360aaab46461358275852c9148582aa0c550ec2b31d4e132e474e63ac3004113a15d50eea85e05c24a1676f23afe1d58a6a4b9b2133825dbf0eb0d2f0f3b8c4cc16c28d48f43ac3004113a1fff05a087d6411b20cd9056c8319c10ae1e0f0ac782e3c189e094f05c0821042cba0b5d63da822b5cf6a0bad59e285c3bcf6b0afd05d685c3b8f6b8fe97dda61ed6588ecda4fddaf28c413a6abb50542baed614b2c154d5dac2855f36a170f057eb36d43c4a15b7062c8db65bfe2edb50b75adfa43d1e0cad05477b6d63d760bbb730a736d614b2ee9505c28761413ee1df70bc68d2847dc62c473ad37e6d6111e9a190b7587a6c3f361ebb05dd85bec2bf60c27052cbba54172a0c556e5a82d85ee6a3b5b5e5a822442b6ef0d5635a82df44d26166304078268c3d1ee5b9054771ad6cfbe346565bcaed842de61ef31b7285e0c3ba617d306a182fcc2c560c0b068182c0d9e8ad1c11b788f25b796b0b8504fb772d676b6178305c2827ddee6aff350adbadcd414c61e630b6282c8c16fa17f76d9887b653e62fab10f8e8350c101e0d0304d185e743d1e0d390bda87ae4177a22490b797fcd6101e17c504d187a3c3cea17f505beb0c55bfe1f735ced8828536e6ba7350ffa85fd5d9b21e74d39ac2e8c2f8a080ec39ac856c4f41fb35ae3c8be5d6fd240f30b7587ac43f36e544c59ac30042f9216710f38967fc3b2de335c6cca3d65bfe20b7f6e9a85ab415eddd358452a85533a6beea5609287c7b5a6b15970452a3d64bd71f535c7ac909e36a6bc0c15ad2754d63c4a1fe165aa794d64c82c154d29add78c2ed5c53585b0a14d6180217c90fffb6b543b220b910bc882ea410ce15e7058b87604195209d3409a831343fcd8135df1a82244174dbe35850a8258c1ac6c43505be9b6b4188e16470fb585bac3e361d870fe38349c14b215b105c282c742e3a1d850b3382bb412ce3465786ab2de4cfbebb611b7285bcc3de61dd30be9858ac12d60c0b67a2858542cca0ce30ec982e0c18a61613059192023886b0d63060bb7b55e7aaefd506238591c3ed616eb0bbd87bec100e1d870fe38349c2cc60ca30b098324c2c46e3d5798aa0b63dfab8fd5232885badf5a98fd5844e9fb4c2d461e270f6e87dac2c461f3d069e87bec100e0c870ec3857d4121a0c2d067685873e7ab16170556aa594c22e83d4f1eac358c19260893068660f56142aa9d50b8c89bc41932ef150fd98aa4c12ce1d850ee989a4c2b6216f30f8d8326df0121f6b0b7582d9c188e1e2779aa6a756c85a26932a0f87d9c12ce0a590ec2856c43e360c9b0fb585bac3c4e9f54ef6af59c42dd60c9b7d6a8585c155aa965052c856c43b0a0967786aadc14c85a2692fd6ac2965c1b21fe6ed6ac358c3ffea2d504e985b4c19a6099f0b098349d25ab16eb0575953eb45ab17c906b1a0355a1aa0a49706a87694174a1ea92a7d8244414b2176b0475945443ed60ceb0f3d8566c3bb61dbb323d876143ede1ea304d1832e44269f0d5850a82655de29d0d5f06a8224418ede0d58f2682964ac39c0d58626a436301ab1fff04cfb7d537eab87550ef777d57deaa54facfaac591deaa9ef558fff82bac2dd60d273803ab2a36eab0b250f92b10232eabf8090f3779d56e00e7206d3aac7ffd0b8a093ec3aadc5f5aaaa0aeb0fca859542eaa16eb46e272d5726aa1f8d50f27cd563e4ad6717e729194326ab1f8d2fc378d56114a60fad1aac7c7412c6c1550ace87674158616c30f618270c152e0cb764aa7d557ace2702d2328755561ac6717d2de185dac15d651510fb585bac15461fc70693932242c25c955b2bd85cfc2b7e164d46ccb7194b1e6cba0d0aae3d64a4f1c155840087c7550aab055066a82b542daa1ed50f738343c183e09df0b80a5956142a1e850498995ec2cbe0afd04af828542c9a5dfb6e32829dc3c4a0a11492aa61543c5d9255850abb484fcfe36971e9885e34f9f617a50eca833d411a680e106258592c3ed61dd304198761c3e661f4b05c587aac163a0aed3fb9661562f1a178326dc6a1562cb20c0f0487995ed7549b0559238b41561802089d74d2b66542baa1dd50bea8279c14ba0d5d4acab7fc5372a0d5f0b26ba9c42dd608870ae38309c93ae175f05568237d26a20ceecdcac59dd172a1e5f0448b2863172b097551cab7653672b0cef7f128237c195a175ed1cac290c1abee0610b7585d1c13f9dd9586afb81842dd60c270b31833bc134608df609285d7b2b2b0b7d5ccaba9c42dd615fb0afab4063732b0afd2a69766561802089d710a87d6411b20cd9056c87e9c2f2e084f05c0821042cba0b5d47f4bba537d2b0a4305a387f1ce011ee95f53885bac15d61e9b0ecd87e6c11761ebb05dd823ec2c8e17c70613aa4541492f2950b8782bf5bfe21ead05477ca5612ea17c9050a87895892a36e50435829ac3ba608330b7987f4c1256269379b0877dc101e15e5424a82f142c320c193843712573a2af894c24ac57945759f895eb8a8223d2e2adff10be48203c151e0aad0f478268c2cc617c50eca877945f22086923a982db43ea209f5256f7bc56142a1715137883264e5a626931b9975c57062a971585be89a4c2cc6162b049582cac3ba608330f19856cc18e616331378b4c53e62b0c2d065a857d3a62b080f04d187a3deb4ac315855682a3b062b9d650efb8223cdf0ec3d0ce8ac2d84985a15d30b1996f345d6e1dd30f1982aac165626935f388223d38625b530efb8f4c4cca2234ed48ac5f242b6ede150448857243b924f8161528582573620c491993830657ba1de158b8782bf46db2178d730aba85416c22c471a50aaa943bede6158be4828542c4a080f0bfbbf5c410d217f16eb87a857ce92bda557a4827dd4e92)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed90fd2829132e5b086b0535879ac3ba608330f19856cc2de61fd305399cb9b565b1fb306398774c106615b30fe9930b4e645e32de28ca3464985af808c196d0c7558f2bdc4de96c28552a5a1e5f059f878fc2e1e1de70f42ad4b70e1a50996c96654b7b9820a1504c28213580320c1152f8b7063b25b08ad64968567d678a091ee496c91c58c5a15d7069f8779c6d9a0a495716829657c5a15ad0b1f6f8b6142a1ecd04e9878948bddae2d850a85a64147eff5954b28db94793a3570f316c28542d32d534e316c24c56cc1862d860085f243ffe16410f2082a44175215a7057382c5c112e1e9704cbaf0b4115afc2d04baacf13f85b0bad05f36f0b6142a1e857a1682e342f1a0be77216af333e85b1fe76c1682f9d2b9ae42d85b08285411220ba70f1295ded0a69d82d84e982965005a0ba70452aeee56cc2164d060b87d9c195a1617458cb8363005b0a150508878956d320c16cfe6c78fddf9b0bad47866bf362bca9209052b63f362f920bad43e685ea4192e09974ae695ded8a6987cdd6e6a7735f5e9bbcd84ba821b5379bc5354ae67af36142a1e250b1285ddc2cde21010af774f36142a1e256c7a78f371e1a95cd0f9f70f363ffe09ff0eff87dfdd39a093ecee6c33fc2dfe8f0cd6e6c7ffc133e179f052fa5e336b9b0c9b0f2d8c99b2b9b0d630fffba734102609970f5b877fc3c9a0a5973f47a7363ffebf0d48e682b9c19ae1e9f428282c7b239b1f1d04b187ffd799a159d0ece82b0c2d861ec3054b87a5c2d6e0c5f0aff8296413a6e355057bb846416fe47cd053fb7fc416fa75f31c439c81c2fea1ff50b7582ad43faa178713d082c743cda0aed4f3085d33799b1fff46668225c3e6e1eff428287afb199b0a150fffad9342ea60a950f4a8db9410d60a6b0ee9820cc2de61fd30495b433419ce16e7056ba5e34133dd0cdcf26b35358e9abf4d043382964acf6476adfa6c2965b29a8f4d7ba68569cba22a354c7a6c2a45f549f74d860085f253aea1d912bbdb7c341761c74d8bd88269c3f2e09d7052c89a4d669a0b250f928229588121d96d9a6f42347ff6f36126168795c3b7215b97c0485d5d74ea0d570af2ab53651ce0a56e6a6c2d543caafe4d5ca685ec4134e09d7684689a4de6c21d850f2b6e537329ad94d8af3b8a33329b0c010be489a4d629a1d9105c8b4a33629b85050bf3a1c358f6275872903a0537b0121596ff26c219c3f2e85050f87679363ffe0d17058b824dc1a6e1d8f4d466d937b71a2471060085f25349a1d9105c882ea4aef6df0d04d8669363ffe878d5926824dc1a6e1d8f6d466c936180217c947c6859c43ce209710ad487e5c13ae16a90bebb3135589b0b250bab7313613a6d44d0ecb83165a119d44d850a87894e40edf0d0b75821ec2af615870bc38349c14b20bb11c4389e84163a0837706c835b4141a0a372a2687fd4444e0aad046a82df43dfa33375ca09a9731f1b85054bc687c3c12bec78ccbc6c235c141e161f478671e3617aebd0cc3c6c7ffc134efaa5068b76e363ffe0a8505aa85d543caaa38d05488269c19ce0d1754b885f9b471b0c010be487ffded1a17b104d4856a43f2e09d7069b87e042d520a15684687894e40edf0d1c4385bac2e3615870bc389e84163a1d8505c28795c14ae17d7041bb83643c62081d051b85e0c3d621d930556828343fea0b7d2a0faf7149859f68d8fffa8a350d1a086705078763d52e21f0ec346c7ffdd51a0b176d46c267d351b16df47227aa36180217c949468764417220ba96946f7c343d61928dc786b8a370a0a095ed146c200417921fff054085a043f620a710ad38235c126e448329039c81c710e1597061b85bac4f429e190f3687f5c16fa2693055687fd42c561fd50ee982b2c3e99d08d8be487ffc2b520d3715c3b2663011b1fff0f2687a7b7e1b1e4d212277c363e360c9b0fb585bac3c4ee754c786e1c343c7ee70d5386a1414157de70de386a9c36189a0abee386ef365ade9870dc186a2c341a3dbb0dddb08350c1706c9112616bbc5517e98b0d850aa8c343c4a1e4d437a99ded8a69a30d863b822452789830dfd7a9c2657a1b0a154c0682925e41a1e25052cb783416c2b10d05be89a4c13a6162b04958774c106615b30639830fdc0c216eb0613b84343caaaa0cd886e84352219d10d8f0192b83221b09d37086d8dbd60a9a10d85c287614159e0d2f786ab1ad3bc1bc2e505be89a4c13a6162b049582cac3ba608330f19856cc18e616332616830fdc0c216eb061398dbd541b166305778268d9bc9f20d850a87895181a0a594f0c89a4c13a695050495820cc18e626f1708c822fde3ca0cbec606c2d8414b290d97206b6035bfe1e40d9349953eda2324007065fbdbd4117dd80da003953eb301b0a595006830fc3cee5dfb04e98229546aa0c552079bd523401bfff5606a8224412edfff5c282bb46412eddff58600822743ffe15d50eea82f542faa1e1f056f87b7c2f021e5f55fa859dc18b22d3d7092822442eaa24b8d5fad534c14b28df4c5fac285412c6bb6165bc8d194cfbe0d430b7987bcc17061dd30be98338c2c560c0b0b32b3d131beb17c906b18357d9432e0610b75857ec110e15f505be8274d8f6249d70baf82ab411bee31927dd8584c1ada171d0ec382e1c3ed60ceb052d8301c10d21e0d0bf6832c43c5a1fa3729a7dbd6c5ae08f1154975bd62f920d630636829b505b1c6f5969b824ab0debcc050b8f7ebd6142a1753054a8db9410d60a6b0ee9820cc2de60c4b0fe9824adc5eb089d06b1a75d42eba1f5d04018300c14061603042e879743dc61de31349afdd4171ad8f505b08b11c14b20b3f697c826fbb1eb31337c04876e42b720aaf0bf7825bc2db21e395d3a857942f9e158504b28e68415f1bf75c3da82cfc14b21e4d7dba82d84a9f631330edc856e415d60aaf5d3a85bac3b0a547afdbae0dd4985af3617c04876e42b720aaf0bf7825bce166ba750ec2857942f9e5bcd147360dd619ee08a52b109ae9c137d9d75844e8358d1cea0cdd0ee182f0c14b289750b7bb95d64d26) (ReplayFast.packedGroup 6 0x855904cf72777e3ba0a5960ee7c7763ffe1dff0ec785b7dc3bb1edf2122a9d5383bb1e4d0b26aea953dba095f726e67b76115a095f04e98357d8dba1dbf284ca0b241562a3550452825db8dbb1dbf5a9a94263f5bb17ad0448a5733b5bb09ad688ca5733d5bb161f77e66ab7612ea0bad4de662b761a1ee874f96ec7ffc1a6e099f0fbb8229410dabf54e16ec28543c4aa21cfe6ec25d5bc49bcdd844e8274c175a94dd066e916842dee95cd0fe38a404e2f994ddfe2ebbf33c9bb1fff6fae825d581bad8dd59e2834dbb1bb1fff546eacf14126da8dd8fffba1d541ba09ff0eff8267c3dbe1f7f53aa683773a32dcc0e06ec20043ffe1f014a968345bbebb1fff69ae8269c3f4e0ce704f38785c1a2e1f170b4b8779d803209d305d682e352b9ae3550ed3bad7614b2e0d5688c82c94142e6a5d040b74d762f921fff452eba1d5e8bac55d0ad4876a41a6e09d305d6b9575ff82972d7316acbb414b2ee1d041b795763b2e0c592e23715763ffe995d0f6f82f7c107efc5cccaec22743ffe9e5d0bae827fc175afe5d0524bff052e5ae62d5976aae7418fdfe5d867baf9761122ea1969e2679761ac61fff7d2e87f8c3bfe09d305d6a573534ba16f704529c5f54a6a45a0fd2eef175df9aea5d4d2ec292508b9ea5d8fffa7174114a1f76c52ec7ffc2f6208d70b1b824dc2e6e0ab70aeb82eb5e789fc5d85d6b7fd378bb1fff77e687dfb38bb1fff4de6aef34175a1f76c62ef7fd51e19f45d8fff824fc3cbe0b3f0f1f8775c3e7eb52cc22ef98b48d6effc14b96acbb43ffee05d0f0f8267c14bebd2d5b3082eb55b99e05d844e8358c3ffec79d066e8570c3b861dff04e9ad9843e7e0bad4ae6953ec2ed6081f0fb582c9498f5c79d8fffaee75215a9b9cddcec7ffc14b29b9df1ce87efbd73b0c9743166ae761ac61fff708eb8e74142609ff052cbb873c73b1fff548e877fc1a6e099f0f6fa9d55dc3ab6610b8c87d542f2a0a5504aa82d542f32b2c13ab3abb0414b6165b0f2d8256c3ed60ceb0b75827ac17d6169b051d87f1c2b360b3b0edd82bac11761647061d953ecdb5ac3cd0ed6825fd663a4c2d0ef0833842ba60bd30fe98774c2fa608330ad985bcc101608b306b98232c1ad60b4b0ef7a7274115eac190fdca1eb43b9e17830b5fb44341a859c9d8f8e8227412c60d630fff857e5de3a1e6f704e87b7413ba09230bce8318c16460aa30b098784c19c61e837a0c85ed42dda6c71041887633c13b0d631d2587a8dea0a0c6313338788c3f061612f78ec3004113a1fff062285bc414121f850fa48782474960bc50f6e878e43e721eb90ba085b643db20b350ee7835441a41b31d8fffae644c22eb7050457877bca6da15b3768e8774c3f66ddecf68ec2004113a15b30ed985ecc3ba617d305199f07411e615f30590828043b72f5050fec8e92ce699a91ddb3082965dc3a0ad70f0fab734175a0d1ef08ec7ffc3c6e0adf0fbf833fc2dfebd2d5b30bbf33dc3b089d0fffad985cbdaaa1d0bae87d74116e09ff059f875fc3c9a0bad04e9826fda78a92d53d036a8763ffefc1d0eff834dc3dbe093f04bf876b5443b95cd05b0bab050a69fc1d8600a77b41a821eb70eeb87934175a09d34ae682d85303ae6c11355bc3542de208f1057883324ee2e9470cc0ec20043e3a1e570ec2a5fb42ba60bd30fe98d46c3ba617d3041987dcc2de60af30639876e42b7226f10b50ae6449bae5e6d254f87f632fdbf3ed0fd988c1c3ba617570b7982c942bcaf8090adc8ffec1aaeba7556a67cfb64de2b991052bb77b41aae09650f928ffec11aa15e50bab777b79582f808cef6c227413a690ad066e87cfc3c9a0bad4ae69df5c3b7de5ed8f6687ffd6cc2d9ed045bbd6b413fdd9ed84008300575dae5ad06a087adc3bae1e4d04e982eb4d4ba95cd059282d847ff661175b82a5db43cae309b052b8579498ee08d504b2826041aae0b090b78be0244c967322dd76c7ffc3bfe0d370f6f824fd50da08af0ec2a4bb365db0b2b1d40b664325dba2ed05c69f68345db089d0fff915ace00edb6d0ee7a5db416c24c2d5c8c8574c17a61fd306199b6b43ba617d30419828cc2de6170b0579831cc161626f15056877bd101228d70af2832f45ebe1edd0bd2b7db43cde16f1342977db61ac60b6506b28248c2c262ce7055185bac184e0c62cbb6d845d732226f10fd988c1c3ba6ba75179476db62f921fff54b6953edd582176b047582bac3dd61def0fb5833ac2dd609eb0af2879ec3b761e5b15cb832ec11aa20b70ec985e942eca0965043487e143cde16e90fe285bc5c65a1e09559689bc352db1fff5c8ca8b04db5ab5cd168b85bac3e360a9b061387dac13d60a5b0ebda19b43f660c730ee9820cc3bde16f30fe982c942bca4c2d71368bd7b0cdb1fff13789d59d44da4c2d3e73bab043bde17b30af2828cc5ebe15f37136c25952ea9a26d8be4828543ffe15d306198774c1466170b0585877bc164a15e5105b8bd7c18c617a50bb2825942f8615950434879bc6c6e16e971966a1b63ffe15f92a0fb2de471260b6126168778419c20b8d0ae982f4c3fa616330ee985f4c10661e330405835cc18e60b2b1378a1eb43b9e0b855dd661eb7761a164341966eeb63ffe1dcf0bc185afc1a86665104688780c3e36089b0fb5833ac2fb60bfb0b1d8301c150e1fb9060687be41a1a1f650bb2823b3eb5be5ad056f833fc2dfe9fccf2d6c2275635abd2d0f26b26b4a83e0b61705687d74175ad3c4e4d6f2ab44de2642d47566c6b6113a0d63066e8570c3b8617e30f9f8274c175a6a5d71e682c94a9f6a535053163ab77a5a1e4d4856822741ac61f5d04018300c2c060bad4d5682d85a7899aadb08b9f39c4c96d3cce556c7c74113a0d630fd9821cc18e61dd30be9820cc3ee616f30565822ac15e61fd30495930b4460ef8090adc93bb574ea1fd905ee8350c2d06e8ad48568200c2c06d8f4f456c22741ac61dc305e187cfc13a60bad72ba642b77a5ae0ad85d6b7fc3415b0a155cc8930b42ba60c330ee9828cc2e160b0b146b9c2cc2de2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ad0ad687eb416be0a7753c1821342d3208115fac8dbf41496164b0be9820cc2d960ab33b7d82cc34f070a5904af828542c9a1e252dcf76e0e142a0931052ca0e0c14ee1e250508baaf46dca086b0ee98312c2f1a0cf4c1c1c229546aa0c5504778257c2c9a29310658a6e831b0795836ac17d60e114ad5550ffb7560e1262f982cac1c30042f920a410bd48219dd739f983860085f24142a1fff4f0185d4c152a09951b72821ac14d61dd30419856cc2de60c4b0fe9824ad85060d410bd8876a4134e1f97069b822dc3d6e0a597d41822b4175ab6617a2e7ea0f8e061dd774e682d85f01231330adc876e41aae70b30bab8795d74ea1d8557e670a0f0e0609756f12ad984115a9703052ca520c1ac60c13050987c5c2e6efaf4ca41e920cb53ec018d241c358d3106c8830ff18204c156efaf4cc41c7b5c3c3e0adf717a7220e10020bc9638187ec410e208d70b1badc0c149208a50bc6ab4d4bd72b5dd5bf4a8aa42dd60d070443bdd636e071597108982d232e071fff068b824dd8e07178d43da61c0e3ffea30304ff877fc1a2e09370ec787b7c3efe093f752eb8c0c115afa5cf181edd553799a303852c939ed0a060ce704f38785c3e2e16971ba48779df5badadd05d68769c142e95cd040b82ab5d6b98503844eba40c3eba173747e682cfbd207b103448182eb5e8b98903c3e6820fd18b9b103846b87b5c2c6e0ab70aeb82eb43c9afadd6d6ea0535bba19e038400828543ffeac03054085ec411ae1ed70b1b824dc2e6e0ab7052cb280c2bae1e4d7d6eb8ef43c4a1596e501c285412eab661755e822b413a60a256cca82e543c4a16250acb82d5c12aec4c52f5c6b00e180217c90fffacff41a8215a90ed487e5c1a6e08b70f5b82965fffa097559e2822b413a68003459a87e6c2dd6d5595001b83642fada003851b832b4106d80038f56820dbfffb1dd70f26beb743b2e0bad5626828543c4ae4dd04e98e21d37fa6dad0beb820dd97fa0aad0b75b4794146d9bfd8b2385bac2faecbfd841bb8364155a0a36d9fec22741ac61fff537e85d743eba0c13050987e3c10ba1e5d04ff829654bfa0b3f0f26b8ef4175a0a150f12b5af34bfb097559e2822b413a699fd059285fbb33fb0a1544fe878948562e3bcc4fec33dc8562e3bd050a8290c2c4a17ef04b7a5bf43ed6176b052d903cc8bf6a2a9042d827ac3e8e09fd737e8598b2dfbbe95737ec268d9d79a6fd8be48358c3ffef0fd0636829b43c2e098f056f87dfc2dfe0a59447e825d5678a08ad04e9824743b0e17870fc387dac2dd609eb0bb587e6c153694fd727e85934157d94fd8592857bbc9fbc8fd0bbb85e3481e615c90ee4baf3460cef7e905c28573b91fb1ead0bdf623f778ba1e3ef87ec28543ffedfbd71de82895defa090f0ec7bf374161efadd0f12826dbdefb0a15543e829654efa09e73b738779df5ba1e250ed369df618020a15044eb61f5e8baa8dd0456a0df43baa17d50f0f820fc1abee0610f1285bac2cee088759ca60df62f920a1506b1aa5f43b4a0ba5052f8274c3c4a1625063b87dbc3b5ed97d20798227c195a0a9f04d19d8c3b2fbdcc5054f832b4113da97d850a8274d22fae7e922d0a6ef43f8d917d8be482854113a89650f1285894172a0c55493e832c5e4fae061149885bac2f6e1fb706838221c184eb3a506a6a9c84c8fe09a32dc982e24aca61f9d3b0e821a3e4fb097720798be5c84f1927dfe3e825dc10de16ef6262909e3f8fbe0612efd85bac3f360d0704438309da8fa58674dd0939e3a8fb089d0bdb87edd674aac652dc98268c18faa648ec3ec25d4142a1e255e6e6a1f63ffe1dff068b8267c3dbea75504ba828543ffeffbd0436b8913ff7bc3cd616ebcb73bf7b1fff05c6b0065d57a0a2579dea5ef43bfe099f70ee65ef614b21e4d0b26830fd51ba08ad06af8274d17799bbd8fb5878942ed640f30b7b62ef63b7ef534f9dec7ffc3b1efcdd0f2682c3bc77bbdbd56de82e5c141e1f8f625e6f6f610021f01067387c5d8979adbddade87b5c3c3e0bdf625e6d6f777bae5bd0b9bb6f73cb7b089d06b187ffdd57ae4dd0bae8284c13fe0a5904e9bdaf5037afebd067b903cc15d616eb04df9e81d9d7981bddf5ebfaf63d5a0c7edf5ec33dc114a562105c2a52f42f9dcebd863f832b43afdf6bd859fb9af5ad7b0cf70448b4f13cd7bd3c52a7d82bac2dd609bf3d03831fc155a1d7ef55ef9775b7bab2bd0b2c87e9d15b9b2bd8fffb12f419ce0a0f0b0f8787c133e0a5f726e82965f7ba09d30456b92f4114a60df05c287d3d297b178d7bf4792f618ee1ead044f712f63ffeb0bd0eff8345c3b1e16df0f6fa9d55c9ba09750456a8873617b0a597b9e8335413ce090f041fb9375f7ba09d3045685e35efd20ccf05c2b6b45a0a9f73d844e8358d5a7a15c30ee18593c2fbe0c5d04aeb937413a608ad73f4af4f43e7e933d0452903cc5202be94c99ec5bdc2d5a177f0521876fd3bd27a06de9ed53ec2ed61f6b0fe39fcdb5a7b08016c9e822041902c019726e96a7c12eadadd7d6e8285c3b4e0aad040b764f610021f1d741e82b542daa1ed505ce85c0413a6fe3d045687eb4175a759f053b7f8f73c7a165f3fbda6f333c7b09750bc6b18f43eea6a616b1e9fded82a9d63d85c28efac119e0b834fac718f7b87a0a77050894bec660effe90f018252cd4c20b030f1985e0c119e095f0ef98efadf4ea1db9042a85b64b055dc3d8452a595418aa3beb10f885e0c15566a610ee9833d43e960b6104af82a3565b20aed34dc8a104b0cde83dd3eeaea957a5ad92d7dee8274c2f1affdd7bf485b3c170ac0c1710a7ff76bbf6efdd0524903cd0591efddcde482d85afba0b250fdb87ab43dddd7ddd7a4b9d254e92fa74d3eec25d5f7ba87ddab3daab73f7bb8c5d5deec22b5c9b9dbdd840082f243ffe0a810b40834a42f2e08d70f6b824dc156ee4dd052c8274c115a0bd72efd982f4ebae15d75f12ad7743d5a1fd6daeec565c81e62f972f5c797763ffe0b8d600cae774c6220936dceee67742cb28adccceec7ffd93ba) (ReplayFast.packedGroup 5 0x9ca305ff87a1567859ca3850a87a15dc85aca39238ae70b99470a15067f87a15d785b4a3923887c7412c61fff6f91a228d914615fd0efe82ff43ffa08970f9ba7c8b9147f0a346c16228e19feebc2f851c7ffd2146c0a3069b6428e3ffe80a304ffb028e13a6db22c051c7ffdb64609d35b9177c8e109ee874cf91c2e7c3bbe0bff054e87a75a6861efedb91c77fc3dbeb7c2cb91c26fd3df254fb063f82bade3ca16eb49c076c8e113a0d630fffb788c3eba15fd06098284c192e08b70ef1827fd1b060b7d7c21a748c15fa0b3ece91c28543c4a2693052c879352a461d7f72dc831fb2a47c5230b318268c2fddc5238fe38309c144e1f6b0b75827ac2ed60d1b0f438326c2f0e1dfb2a7d82c742fea27010bf6a4ea43b0a38e91dd47788e113aebc36d1183374132e1eb705ff916851b061fc70fb585dad744609752a7da573374470afd0f9f7688e180217c90fffbbf0c1a821e7104b8835c42b520d370f9b87e042d528d8305be82bf43baef843050a8793414b238870f1289a4c2eaef8230b75ac794146ee5b9041b7e08e2b0e1787069382c750e6a1fc70fb58576c2b7617075fe18268cf88208250fe2821d42bca0cb8dfe1c2074a89a0aa30fe27bf0e3ffec7c30f7f87b7d1b06b7c3857e828543ffe093f0f12a6f338f870c0146e1879050c5a0afd177eab70bd7871fff048b878dc3efe16ff46e16cf0e3e3a09630fff877f417fa1ffd044b87cdc173e0a9d0f4ebf50c3dfdadc3844ba6f3417cd8dc3dce18785c2c6e098f066f82b7c11fe0aff46c182bf511f9b9c38400a7b0c3d0217a705cb8283c121e178f0527bf374161efec304db828543c4a87dcff61c5eb52b9a09d37ac167b0e3e3a09637a6185674158616c30f6182a5c196e0c5f0fefb730c2e7e09d3616182bdc18b21fad045285e35c66a0afd6ff8949e56fd216eb55e287fbb85878d990508984cdef42f3c4ee61c25d413a60bad4ae682964ebe6ea90fa61c200591860c8106738279c2e2e8d83057e8779c13a60bad4ae682964ced6ea90e461c7c7412c6994304ce877f417fa1ffd059b82e7c3bbe0a9d0f4eb4d0c11ee0c596da1825d413a61fad045285e3415fadff1658ca3d656fd216eb55e282fbbb6870d3f0bd6a5734e2fa0aeb0b758349c5802e4f0e9a1ff50c1a7e0bad4ae68793521b21ebefea1c274c12620a590bc682bf414220b435b3082aac2d561eab04568774c2fa608330605827cde412d649682a6650fa28608d70b0f8787d1b060afd756e8347ba287ae4304babb90c10021f1d066a82b542daa09d5057ea210bdc870afd46c16b90e10020bc9412185a043f6208710f6b8575d1b06aa430acb85eb52b9a09d30452b555416adaa439349858ac175a1dd34ae6856cc16c273230f26b6b75b0118243ee218335529ba1e5eee21ee10d0886165f4386822b46d9a0a151349856b43c4a092b0b1fbbae4147d8443cc21bbf33f087c6f513496e10f1b06165f4c21c2eb52b9a1e4d486c8257b1087165f050a8274db706)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1fff5b31a8d8c1986fda30aff68d8e142a1fff6cb187bfc1a2e16df0f42a728d1b06093f1349824ac3b5a086d0419825fc3f7e1f770639878944de2e5b8ecb1c2855af460a1541d1bda8c3f5ace6348b1823dd39459163ce51828543e3a09630efe82ff43ffa0bff054e87a743d0ad342e731c91c51b860bad0f9f6d98e3ffe15fd0aef85ffc13fe9ca305d682cfbf4c7089d0fffbce8d78c6175d0fae823742bfa0c97045b8577c2ffe09ff72d1833dd3946be5d059f6f18f38c6158f66516718f98c6ec6386878793dbe45cc638fffb618c13ae0d370f9b85addcb461d97062ca728c3bae09d32e237618e3ffec0630f7f857fc2dbe1edf72d187ddd39461fff61e682244127dc0638600bde8c3c8215e70f4ba18b51f460afd7d6e82f9b1f47bda305d37de8e142a97a36bd1c5f7dfb4597a3850a8227597460cdd066182ffc3d0a8d83057e87cfdf5ba8ba2e5d1c91c51b858ba3ded185bdbe7470a150fff82a44134e1fa7068b87c5d074716977ed1c7a151b85bda3850a87ffdcb4615e704eb8343c19be16df0aef85f7c3d0ac8c2f2d1ed28c144a095506aab7c8d589a577b6651bab04142a089d06b1a7a8c2eba1f5d0afe8284c3d0a8d83057e82cfdf0861e4d4b9167a8e142af6a34751820fd65458ea3eb51b4a8bed470a15052faca8bad470a15044e8358c12ea95cd2a7d85dac3ed61fc756518570c3b860bff4cd487a151b05b2a38f42ae70ba5470a154151834fc3e7e1e85412160a8e142a) (ReplayFast.packedGroup 3 0x142a1fff57718596410ce1f9706078763c3f1e164f7ed16bb8e17920a150fffbeb8c2f620b290ad385e5c126e1737055bbf68bf5c71fff48718329411ce0ae7066b8583c183e0a1f0b4f87a7c2b3e1d9f0fcf8217d91c6091f04e9b0d6414b298e30f2aacf14115a94e32359b938c10ed94e385c6a74d3c9c784e30f98832c5f66984e3ae3cadfa42dd64cbf058f6638f678a08ad2cbfba69391c7097505d6a5735011a90d9058f6438ff4c608ad407187e9dd8c580e38fffa3d8c2bce0b17044b87a5c175a9ca305f363d8e3ffefb6304eb834dc3e6e16b705d68775c15fab3c4fdb1f328c142a1fff45b187b7c17be083f7ed162d8e142a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124)) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 76, 79, 90, 113, 120, 145, 168, 193, 206, 212, 249] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 212 ||| 2 ^ 249).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h76, h79, h90, h113, h120, h145, h168, h193, h206, h212, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L0Data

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
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b56 b60 b72 b84 b96 b103 b106 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xfde).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3ef07ff41ffa07fc1bfd05fec07f83bfa0dfd045e0f9ee05fc0d3d029e824f027f40c7b011e0e1e820f403f83dfbc0fb83bba05dd0d6e016e83bf606fc00dd0dae80d7039770d2e052e86bf400b8373b01ce00ce82bf40d3805fbe031c1d1d008e8087073f4103b000e0f76833f409f81adb815b019b411fa03ac01ad0556c01f83efa1b2d06960496f0616021680b341ef80efa0f4d80d303534389a1f8c1b8dc0718131a1c8d07860d86c06183a1a0d0d01060e06fc1818001a1ff507fa0dfa82fd61df405f500fa87bd03bd7037a0d7a82bd439e819ea08f5803d07dd40eea0b740375e09740675053a871d031d400eb03da0dda82ed43b68136b87ad03ad4156a1cb40cb5802d07cd40e6a1b341d35f069a0f1a820d41fa837aa03d587750375403aa1ed40ed5c0da805aa0cd5026a046a803560f54075506aa82550395781950695404aa1c540c55022ac10a800aa07950dca05cae03941d9506ca83a506a560a9402950e4a832501257f004a078a81c543628142a0215830501054102a00141fe5c1fc837ca03e506f202f28279601e41ee5077281390239783d901d9416ca0364096500b2c3cc81cca06650d320532e1c640c650232821903e9607a41ba505d280e907697c1b480b4a09a500d2075281a961aa40aa50e528329002970f92079281c943648164a03258749034940a4a01240e25e0a2402250e12810902094004b03e20dbe86f1417881b8b8171027140d8a1ac402c5873101314118a00c41e45f839107114188a0b7c037d0ebec3508150a0d7d02be0f02e0e040a05010287010101412fb04020ffc81fe437f017f3c07f03bf20df902fc00fc87be60ef806f90d7c82be00be70e7c067c803e43ef00ef30dbc00be815e412f03cf3e06780a79003c81ee06ee43b7306dc04dc83ae415700573872e032e4117200b80f39039cc06701c7206390e1c061cf001c0fec80f641bb00bb209d9807607b641db206d81ad9c15b005b204d9046c006cc3eb036b21d5906ac00acff0f2c072c879f434b004b21c598216039f40f321b980b99c07303b320d9900cc0f4c81a661a980a99014c81c606c678046038640c320a180219060cc08301032001907f403f4e1be80be901f4837a017a601e81ee90d7482ba00ba7c39d019d2067d04740074869f60f68076905b4875a029f700b40f34839a40cd034d21c69831a011a410d200681fa9e0fa81ba902d4826a006a41d5303540d5482aa41950095386ca02ca406520d280529824a004a41c520a280c29f810a020a400520fc807c90de4c07903b920dc904e400e4e1fbc1ec9076481b206b241593016406648132411900193c3e9004fa0f4903a40da482d2603481d4906a4871f0252700a40724869240890109300240dc480e243b101b13e058809890f44831f07224091304440e848142402103c13838201824141202080c090204c08f83fe20ff103f80ef8f06f804f887bc40de015e21cf1813c023c40ee20b701d71c3ce01ce21a7105380138c1f600f621bb105d801d8fe01b01eb1075881ac06ac4156301580e58832c409601163802c074c41a6209300e310118c38601862043104180018f07e803e886f4417a007a21dd18374027441da206d00ad1c05a039a20cd102680468c01a03ea20f5103a805a8f80d40354418a2045008510028c1f2017220d9102c804c8e01901e91034882a400a443923064802488224410f83623c16201a2205110f080708818460a101c1106088204000470ff007f081f8437c03bc306f002f087b840dc035c3f057001708738419c01ac205618258079841cc2007c0c61c08c010c200610fd007d081e861ba00ba102d0806807a8786a802a8405421ca00ca10250c114001421f2107900390e0b2003210e90834802486062002210e10810802087c3f801f821bc105e001e08770605c001c10f6083b006b0701600e6083304098001820f4180d00350412821e400e41e06401a4105208090031043f030dc001c0836040b003d0381a001c04160203000101878001804080208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4309228161426f20fb3034284856154604e305e1450560a26056c8c0ac186c16360b2b07558156c17f6124502c2457961f0e17b88cf2c3d0c0a560aab07d582cac1d56046b02ad82c1c1f0e0ffb02c285ee426cb0bc30551811ca2acb0ec5057c8191222cb0f4302f983fcc0aa6064502d982be430cb0bd305e14419616c206808fd2c3c6417d117a587da81694174a0b6e8ed2c2ed40be6052b055582cac1d560f3b058382c6c1f0e1fc90bdc850923e4b0fab034045c961f6a05a505f744c963f8a04008e92c17ac369212c48c92c3bec288a0b2b05f884c62344b0b210340448961d521339026d450961fea05b3022a847223f8b052b09cc81a02378b0469096286fe42b8b061b058d82cac1d56055b055585d12258b05eb020d82cac1756052b026d85d160d0a1b45820083d0c0a0a1fa105e185c640d011e45855483aa408921d388922c3d0c082618788a22c11a41df60bfb059583aac0bd60b1b0dfc4761608020f430330813840d0211e907d58104c0c26046b0c42c3fec1785108582f983bec17f60b2b075582c1c1f0e14c10df4863823c0b04f903404581615460bc28d02c3ed41f1a065705ab83d1c178e1b5902d382bc237f30ee90fe481124155115f9820a82ed233f3040107b682db429f20f4d059686d0239f30f4d0340453e61e860f6d05b682d340a5a0bc28dbcc10c41dd1137987b582bac1656046b02c381a1c20f1167985958186a34f3068507f9858a40ab51479826882e6230f3061305e1441e62f7204728fdcc6964173117b985da817cc17961ba08edcc161c1f0e0b2b07558156c259204f902c244ae6165605468e5cc6fa40b6514b9833482fa41ece0ac70793816c236730bf1075444ce61756041a8e9cc1924081218608c9cc18b40d0111398599818923c730be90758813c2347305830321448e60cae0b5707ab83d1c178e042705b38169c0cee19808eecc19a41f6a05e90758813c40b4e15d105e38536239b30f0303054536616ae0f5507c6443660c0606428facc3ea43f621c408dacc18040cd20b4705b3865661f0204d105f4479661f1a0f350305469660806060a892cc12e41fe91c59823383d1c0b2d185985f9875a422320bfd030546e6627820ba889ccc10041e8605f305ed83bec178613a1034984ea41f891c9987a1817cc1e26049302d947c66083a055c8b8cc2fe40b091b198b58811ca263305eb075447466178e04768a8cc3ff42c91191982ad81a1222330601028783c3c1e8e05c7025383b1c15e21019876883e023fd31561030545fa61e8e050e8df4c154c1fe513e9821081a023bd30b2b0dd4457a61dd20fd507fa447a608021161034045ba6168e0ec707a38171c0b6e0f0f0b60443a62c520ff28fb4c3aac1eb605848db4c3db426d31ab10239475a60c021ee102e383b1c1f020ed105788129c0b4e0f4705e38143c08ee1ae08bd4c3b1c1f011ba982ad816122753062105e2476a60cd20fb505d283f4415e204a7055383d1c158e0b670773874a417d11f2982e383b1a2e530fbb023582b6c0b091d2987fe82e622a531fc90554464a60ab20ff48894c1a041f120ee88b14c2cac0b0d1a298340811241de20ee88a14c2f4417d11829829983d741f651fc9823482ed40a72043907744772608020561057081a022393063307f947b260a260abe8b64c2cac0a5606808964c100415560f5b0c64c7e840d0110c982fe818623e930aa505da45d2617861b49859583bea269304c307f682e8c2e611949826983e2a22930eab0f24c3d6c0d09164982d385744178e0bfd0a24c11dc16851849830086c241ffa1ee105a18171c176e047707638159c158e0bc707738169c17320b0907c08104416e204a105d446c260c02066907da865440b4a10090208814441f020ec70bd88171c09ce0be88804c19a439e213c102a182ea40b6e047707a382f1c16ce05a705f483d6416e11cf18300819a434e20be905b383d9c1e8e0ac702538119c1e4e0b7105d4812840b611a7183348176415b20b7105d483a9c3f6305c702b345ec617e60b47076383d1c0b8e05b7078784c443dc116b185b686ac6090e0eab05dd472c616ea05848a58c161408e60f5b07558121a2e63061d058e46cc63e820be88998c3efc1fa20aee8a98c19a41f6a0bf302738155c1f6e0f0f0f7082fa40a860bd9034183e341716060a89e8c2d0c2f4204168ae8c19a417e604a702d383d1c178e0b670287811dc17d2060b03418150a2ea30b6d034283eec08d60ada8aa8c2ad40c151951833483ed417e61f1105a18150c17fa119105f482d9c15ce0f4702138195c091e0f8d07658182a2323066907da82fcc0d060bd9030583e340a1e0f47032b47c460cd21c1107da46c46322206688988c150c17fa151183418182a32230ea7027383edc1ee20be902ec8150a382305b7023b819dc1e8e0bc7021382d9c0b4e0f5705f483dc41db20f8c8f70c3edc1e1e1ae18f0082d0a25c3062507f383d1c0c2d18e185da817cc29821ba1023946d862f420fd689b0c2fec1d560f868ab0c143c32c30f4702db445861e8605f302958668416560f1302498620230c304010d00811a23f430605034245e86158e0bb68dd0c3f2c1fe513a187a1817cc092611208cd0c2ed41e8605f3029582aac1f560b2b0755811ac160e0f8707fd853041fe60fcb0d6083ecc22430fd305e1478861f0a04c48b10c19a41f6a0ab9075c82fa228430bb5031c814c41f611fc185da82ce408a2047089e0c119c0ace0f4702e38143c1f6e16c18f008150a35830bb507e58114c08e514c185da82f2c0c660fb28fa0c3d1c16cd174185e186d060d020ffb023583eaa2a830f1905a1465061e8e05c705a38159c1f020ac905d4471061e1e1e0109c0461060c020ec702b383e0409920ba889c0c3a9c09ce0fb70cc0c2bc409e2066902a182d0c0bb2069905f4452061e8e0b468c40c2c1c17651081830083b1c0ace0ba907d4813242a03048907c04640617d204b107c0478061f6a180105f9468060d020ee9055583aac163518018215818ac0c15) (ReplayFast.packedGroup 6 0x1cf88ccdc10b41785119b8266864e23d370b2b075582c1c1f0e191a8e4dc2f0c17f6189b875583e1c3e591f1b82dd82eec16560eab02c38121c323717b907d94446e0aa6121b09b54586e27021fb105d44486e0bba0fbe8e0dc10041f660b070595814ac16f61beb834082f0408b91deb85da857ae082a05ae8cf5c2cac1d560efb02c38121c1f661ceb87a1817cc08660bd307f986b0417851b6b8aa083ea226d70fb505d88712c17ca068d077f82ed41f6a0bf302b782cbc1ebe05ff021f82bfc159e066f02d782bbc0c7e0bff058a8144c0a3e0aa502bf870ac0ba20af102538169c1e8e0bc70287811dc28560b4302a18100c0c160f030c15470ae3996142b85be860ae16fe0f5d07e684cc41f7e0af1025382a9c1e8e0ac705eb815dc1fae061d0cd14732e270205c7076382e9c0ace134b0b2483efa26970601027885d541f0205890250816a22c970bf302058100c34711c4b877f82ffc0afe125302b7816bc0c7e158a89c5c19a40a321e2c8ac5c2bbc0c0206690885878040a1e0f0f024783d1c0b8e0427025383b1c15ce04f1057885d540ba219008885c19a41f6a0bf30db9817a40ba20af1025382a9c0b4e0f47056382f1c17ce0ab702878105c1dee0b57023b83e3431e6040b0886463ce17e61333030583e142ba91b738300819a41f6a0bf3086982df437a61133027882bc42eaa0fd10b598182c27660f8d0aa18195a2767066905f983b641d960be90d1682d9a2d67066907da8143c091e0f4702138195c15ce0f8d076c82fa226670fb505f9840342aa21e428899c19a41f6a0bf302538169c1e8e0bc705b38143c16ae18cd05f446f4e17e6040b07df83f4409a60af1025382a9c350612d387a382b1c17ce04170f104434e0cd21c410fac87ad40b8e0be90e2a8159c16ce0ba90b29c3d1c094e18f48929c3ed40b2a0b0d02b782cbc1ebe05ff021f82bfc159e066f02d782bbc0c7e0ad5026a815540a3e196305be82dfc1eba1ec90234819a417e6133105788129c154e05a707a382b1c178e0b6705eb815dc0a1e0fd7025b811dc17d2060b07cc81a0c0c860efd030187d2426c617b90323811ac1e360ee902848670a26c7061d07e6864d4214519638e2087d642ba205c70baa82e9c0b111c63833487d6417520b190c7a85e8e17e605a70ae882f1c171614488cd1c428c2f72058707c382cac1d5605bb05558425433f110a387a18508c0b760bbb07dd82cac1d56046b029583bec090e0adb07d9874b430c914238261867e40cda109502a6851d4163a0b6307a983c8a3387040105da82fd42f72058707c382cac1d56066b024d816ec17f606190a7c8110416a1154387a38650e168e0b670c804790e1f6a144d07c68681416ae0ab105e3844b2208705b70a4086eb22f070eb70ec182b1c098d1d83855b83adc1e8e0ac7025383d9c3de91a8387da82b54289a1c550dd685934094e0f4705b382adc2d5a1a388a81c71042472196d02e383b1c0d2e04d7056b8175c15ee040f033483ed417e6123d0c5e8182c156a0f8d08be86df4176e0477056382f1c1f2e05a702ea8126415e11b7d833482d0c0a86059903418597222fb0601033483ed409860bf30eec82d5417d215d105b383d9c1e8e0ac7079b816dc0a2e0b4302a182b2c0c061f4d023c819e40c4918bd87df819a417fa0b4302db811dc1e8e0bc705b38169c09e20af10758850a2247b060107da8130c17e61b1d082e82b541f72067902bc8697409ca068b02c584f441e891add830083ed409860f330306810ac3c020b0f080682b1c08f2067905918145c17ee11388b2ec51b417d11a5d87da86c7415aa105d0ece83eba20bb1bad0b2682d0c094e1f410b56476760c0204c3079982e040c460b2302b982c4c1fda0bcd05fe86524168617a1034746c761f6a04c305f983ccc0c161eed055a83e3409aa15d1027882bc42c9a1755055883f440c460b2307d782f3416260bad02f647bb60cd20fb505f98182c156a0f0307c68150c09aa05b70ae883d1c09e20b670c06465b60a1e048f07a38109c094e05b705738660228db0b6702ea83d1c172d1fad875582c6c3f911bad82db811dc1e8e0bc705b38169c3de91ead82db82d0a2d5b066905f98100c1716144d05f4462b6165605870f96c10cc1fe5172d87538483417a20af08e96c42540bf205848c96c3be40d01112d82d3813c23c5b0f190eba82bc2345b0f47079b816dc21b1142d8b02816ca305b046902f981a541f4917cd823482ed408b219288ee6c48940b0915cd8fa682a9c2c920ac707fe82f443e1912cd8cb082d9a399b1595024185ba2319b060b075a83e323e9b0601027882bc4156210188ea6c2cac09560f3b059d879360a6a0ff48b26c180409e21755055883e02289b0fb5025a83ac41f1a1d35027846e360aa605b289c6c144408220f808ac6c3c3c331b1a590f70446360cd20fb505a383b1c1e8e05c7032b87b84211b059907c647c361dce0b988b86c19a41f6a0bf302cc83b5439b204428886c100c0c860b4305be8160a241b066907538139c3c71180d875882fa2201b050f07878123c1e8e05c702138129c1d8e0ae70f7ac18040cd204f1057882ac41d6219588c7ac180409e20af10250813041f01137587e882bc23aeb05a70e8c82d0a32eb060105d483ea4169215008d3ac3fcc24eb136105e1471d60c420fb08a3ac3d0c0a560fab0595811ac0b760b0707fd819b408e604a305e147ad60cd20fb50a988171c0ace0ba9056c813640a860f8d033b8109c1ead1d3585ab82f1c0b4d193585da83f940a3d1e35826183bb40bc60fec891ac19a4168e0ec707a38171c08ce05b7027383ea43f4a0b428aeac19a409860bf307998102c1d960643034c83ff4168a04c502b182b4a2eab0ad1057846d561f521fb10f70475560c020f7d07d482ea40a860ac107e482cf41dd91c55833482d1c1d8e0f4702e38129c09ce0af102e882fa22b2b066905f983b1c2dd205c707818139c1e1e1ee10d2c82fa2212b04010770841922e2b0401023083d840d011d158dbc81a022a2b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf43028085c641e8204f907828138c0b66124705a94948636721e449c90c10040c120ea90ee6817ac1df216c89b10c3be40bf23a2183408a886160a0bc29910c10040cc204e103404b08608020ffb0c92811ac0cc204e10f92480865f820fbe9fe0c4524090d2fc182ee854c42c361f590b2485a9a6783066905ee8749c3eb2161b02e383b1c0ace18f50e318129c3d6a1b309b60c2f742a6205c7076383e9c0ace04d7056b8175c1f520ba90b6389d040c0204c307c083a8429bd274183008160415821e35077682eb41e920ec90b9384b343aa929418c33819a26283066905da817cc0bd214ff05e583f2c1dea05f50dff8543c165e0f5f02ff82bfc0cde0acf021f83fcc0b0e0f87059583aac0ab60aab05fd8ea04157e368102b38171c0aae0bdd07da8659c23ce0f8c9b40c3ea417ba138a9d40c3eb4308e0fb5091f86d3c353e290107c68d0040a3e0f0907d48119c0cce0f47056382c5c092e109502c281a1416f21b4507b28643c083d2901833482c640b3204991b004b80616c60bc29b00c3ea40cce056705638171c1dce0fb70b8682e626803040107a1874b4212a0bc3034281614160a192c8dffc3ffc16ba1cff027f457fe1e8611d70ce385c54160a0585097fc17e417851cff8cb387f7a29ff0669089f82c6409320fa902338159c1e8e05c7028783a9c1f6e107f0e3f82f7432cd1c7f87ff816fc30ff0edd0578441fe1ffe1bbf0b86813fa377f150f05da8659c16ba123f05528100408d2043f0b9f83c0409020ae9026784b1c0a9d173f8acb817740bfe046f05978691c0a7d113f88ab86d7c2a1e183f091fc2dfc387f0abf05de815fa307f1a670cef83ed23fbf0fb505ae8439c1f1a11e709c583ea233bf10e707c6819a42ebe0fa9028c87d7c1f7d14df85f683bb408c60bcc8fafc2b743091175f8d338479a36bf0fb507ff850dc369e15ef056486a7c1f1a04ff0acf82c241f520667056383b9c17e6109f0ceb8132c0c15159f85f984ddc309e060b02018493a353f05570abb8171c1612056707d44427e1f6a121f055a84ddc16120fa902338159c1e8e05c7059383a9c2e9d121f85f983ffc0c16184f058483ea40cce0ac707738675c09fd15ef87da82fcc1752046703338159c1e8e0ac702e382d1c0a4e0457021b814dc0c1e0ee707fb81a3c0aae0fb707c682f542a1e11e705ae876bc275e060b0c278100c315d13af8edb82fca3b5f0bf305b98132c0c16050b02018110c0a06053d0857862be161214788857c18041f0205f307af82bfc0bfe16cf0784840bc0ae60f8b07c987d243d9e04730c5682c1a205f0bb507da8130c1f860ef3059a8107c1e4a05330f67c779c0be516cf826182e643e9e0fc3077983b940ce20ba08fa7c453c0985174f826884b5a369f050f0c9383d1c1592194f823382ea2229f0f23057982f8c26ae05b48927c180415920f3d0e6b4613e0c020bf30dbb82ea408ce066702b383d1c158e05c705a382f9c0c2e0b17022b817dc0a1e0497034783a9c1f02060b08878543e1ffe04fe8c87c2cd40cc9110f83008100c381e19370550815c2381f060103348130c1e66051902e882e14326e05ad0550816841e460b330292816d43b4e0465033983e2c0ac60ae48fbbc2f4c085a0b9c8dbbc3b240b3d137785f98132c3ced157783008195c328205568f3bc3ed417e615b705d48119c0ace0f4702e3810dc0a6e055707c6876de1d9613a68adbc18040cd20fb5056483e04168e04c707a382b1c094e0467032b83c9c1f520f8d028c82ad425ad1937830082d1c086e053707c083f7415920ebc8a1bc15dc16ee0f7707a38171c084e0467027383f1c214d19d78201851e223af04010b8a81a041df20584896bc16c40ae11cd787c08110c32c20b46886bc10041e8605f9077c85d0226af0ab105d04755e0be60aab0c4d865ea22af0fb50f0b83ea408ce066702b383d1c158e05c7028783b9c0aae0f8d03378665a2b2f05dd022f4665e1ffe0b2f07af817fc09fe043f08f382d742cce0bb507da82fcc1e4a04a5020f82bbc156a05d10fdc4785e1ffe04ff059783d7c0bfe066f021f85f9c16ba138a8bf3c2ed4154a166709c54779e1f661267087482c1a23cf0bf302338159c27820f4702e383b2c0a1e198c8873c19a40aae0f5702e38109c0ace06770db54659e0cd20b1902cc86d522ccf19a70d33c2b741f7d126787d983d2c25720b068c33c2d1c16ce197505f445e9e32ea0f0905f444e9e1fba0abc8ed3c2ea438b205e48cd3c7a9c157d11a78840864d23d4f0fad0d6345a9e0b8e0ec70c7a44a9e08020ee107b683d040b0910a787d482ea42e4f0601033482b24278d1d2785ee871022a4f0edd09ba4649e0c020669028783c3c091e0f4702e38109c08ce0ec7057383ea4175213c787c083d2416120be88ce3c5c540d0911c7831682db23d8f051502cf45b1e2c9218f48d63c137c258f0acf031f8691a298f040107a187c6c32f60fb307b682db4160e062d059581a041df604cd05e14691e15fe18468923c17cc16160f0b021e4611e0ade0eff05ff815fc380e0b4d0e8383db4310e10950f43c14ac15560b2b075582c1c2bca04728c43c194c360e0fbe8f83c3e1c1ff61cea8d83c17741fc2136a8e83c16ec17761f1b059583aac1df605870243873aa380f0f430bed855ec17860efb05fd83fec16560eab0235816ec160e0f8707d585ee41f6618fb084a82db231f704010dbd83db41e9a19388dbdc17cc3b92111b0f96455ee085a1e7a8cbdc14ac3d360aaa8f3dc3efc38f60b6d05e987c6a38f7173b02ee82f4c080205f30f8d83ecc0cda0b0707a682cac0a56040702c3877240d0205af088d817041f821c5b07f945cee080217b9025982e1c1f0e04470f8d812ac1d560bab033683dec1556057b07a68107437d517db87a184b6c2f72058707c382cac1d560b0705fd86194176512db87a1811cc160e0487059583aac0a56047b077d82eec17861b9b0216819b41e9a041d05e98706a38b7044b02e9861641dc60b7d07b982dfa373704010d8c86da41e5a) (ReplayFast.packedGroup 6 0x58707c382cac1d5605eb02ad82aac721135d9858982bb24bb30aef1d4c813e4302a1fc890ecc100408d21d25055483aa408920b4107788992245b3066905a1875a40b6e047707a382f1c16ce05a71facc13c415e204b10a1449d660802046905da89e641d520aa905f88e1646b4206810c3082cac1f56055902ad83cec160e046b07fa816141ff60445022a82be47b2205b29c2cc100408d2052107c481a141dd2167902ad49e6608020f4302f58106c16560bab029583bec09b6068102c281a1415f22a209f4cc3d74238d2e998200815140a8206449d4cc102409f21dcc994cc14ac15560b2b0755817ac163631189c4cc2db40d3a042d0a63482661eba0fcd0e8382db26e330f0d168c49c661f6a1d2702e38159c6bd221191d844b4661f6a058d0286885a272331fc91c844a4664d122d08988cc7f244a41211987da81a343c021f5905d48594c0a1d2a19833482fcc09ce0fb70b10813f415fa0b829c0ccdda4375a1f4d135485e8a7fd30bf305d486e6408ce0567078183d1c0b8e060b05b38bd826bd30515078f497a61e86052b07d582cac08d6055b058383fec26ca05849d74c19a41f6a0fd105d2861fc50e22f689a74c3cec09760b2b0755814ac1fd60f5b1c844bda656d216489bb4c7d342b9a138b0b244ada60bd2138b0ed448da61efe26891c948171c174e056702eb8f9a47b5121699634818027cd3060107da8aea4174a0aef08428c6a43b0a05af1634c2ea41f52184905e883b441f02058907508a5041dda0f47028e87ab257530bb5020a8eca40b5d3da987da81694083d35a9830082ea430920ac9080c4c6a63b7217b91988898425d5304f1055083e024d530ffd05a14eaa60a82062103404caa60c360b1b078d82cac1d56046b02ad82c1c15560bfb032385ee41f66232902394eca61efe352902e38e4a246530f430c0a84854338d352985f28469c0b3d392987878e0a252533f891344878040a1e0f0f07a38171c1dae0b7716444c8a61dda0ed702eb83d1c0b8e050f1c14c78047e1128298e75865ea605325c91aa4480a60b0e0b8707c382cac09560eab07cd8156c0cb60aab05fd849144a1125c987b58d9c474e129c99a6485ee40b0e0f87032382cac1d56046b07b582aac1e36047119a483ec269933a71023883ec47e92124519888de427e930bfb07fd83aac08d60b1b07d58cd260802046902a8819443a29354987d8811a4284206311d24849142b8a11e90fe083ba24c93181507744e9260802046905fd83fec1d56046b058d83eac1dd21fc103404c1260b5e0f7d055f4fe2615ba2e611f8489a240b8e05d716444ce2616861b61024e4f626080212451d3883bec1ff60fb10595811ac0bd60fab09f4814a24d130ec70b748171c09ce0f0f1cb087b8259130601026183fb417da0ecd02e6885841e453f09827383edc1e1e2b310f704ec2617ba23e119e04cc261fc2051309b4850525a132da103004d42667c215309284cf8240b093909991081a14441205849084c540c083d3e09820083d0c08e215ff1c708150415860ff89104c100415520ea9029082d040d0138098c1681592501317e902534c02615520ea90200811a40be20ff108944efc6080204690324868a247e3040107a1883c466e20b2b02ad82c1c1f66182905e982f0c0bf60ffb0255811ac0cb60fab084a83db416da062d1c78c1a041e0a0f410242483c65ee2109513b84bdc63aae04530f4349dc608020f6d08cd82db266e30f4305bd83bec42e20bc29ab8cfac41e8634b11e8882f0a62e331411010485c617a6042d022e4b9c6628236c09b38c2cac0b0e17b89d38c3dac09d60aeb059583aac08d60efb07ad81a1c2a292871830083ed409aa0ad50d88857440b8e35b09dd8c18041e1e100d02e382c440c2217a89ad8c3b1c1ee20af107908fc826363055b0cf583d6a7d630f431958811cc36d2048702d187da265630f43025182a8c2e520f6c9a58c3d0c61620f63027185d4261630f4307d987c6c090e0b6d075582b8c3c912b319cb08150a6663047307d98d1440aa6064b0d3a494c608d20f4302f98bf4415d204cf1918811cc1f66345102a98726a64630f4305838121c16560eab05bd83bec1eb60bc303428138c6fc12fd19ba8817fc57a127d18be68152277a3138d03004af465ba233d187a182c1c5922174896e8c3ecc17a6040107a182f0c1df605fb05fd83fec165604ab0755811ac0ab60f7b033d83eac0d0a0585020e813e44e2206809068c3ed40b3e0615028f4dd46080204690274814bc16023651077d817ec210a0b2b02558156c160e065b03428d1441e09365187a182f0c68a20b070595811ec16f6041d0fbb4d1461e8605f3023983ecc0aa604e302e9869e25f23067d033f4de461e860bc31648811cc1f6605531ec8c11a4176a0f4302f982f0c0ba604e303428156c1eb60b2b07558161c09760ff3078a812541fe92c91820082c1c090e0b2b0755814ac1eb6068502c282c143c09271182008188416420f9c9988c194c15f214b09e88c10041df60ffb0595811ac0ab605bb07d58f8460d0a0b6d0953868924c230f4309d082f0c1f6605051fe04f04608d20bb5077d82fec16560eab079d82c6c3f9215e897f0c2f7415bd37e18200811a409220691032e4cf862b1a0bf291f0c4e2c3eb13de185bf83dfc0b5e25e18da78780273c30f17034b8199409c921e18f008147c0a1e0f0f024783d1c0b8e0427023383b1c15ce0fa90bd3819a271c304010ce385c5438ea0f049fb0c3ce40a512f61833486e643dc20483020182fa266c30f4302b283a8c16c92d6185da82ca415ea04a89cb0c19a470c20bf298b0cc5045f812161875683e027cc30bb907da4b9860cd20bf302bb82ddc1e8e05c702db8139c1e1e1ee102a18e1861ffa0bfd0a8882fa240c30bb502f9861841f2a0ff5021a83fcc22ca05530762816ca5b4306111f904d6860802052b022d8161c0d0217b9020483aa43b9a0beb07f58106c3a4a04ab075582eac15f6050702438136c0d0a20a182048bc827e430b1107c04bc860802))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58d110687802785b0bb5055282f741f6a0f43079982cbc1f7e292913448eba45cc2392902bf82bbc0b8e062705d38159c0bae0637059b82bdc596a0fdd028683c340b4a2d19020f816bc49aa0fbd05bf814cc571a05b305898194c569a2e009fa6c83445e9b05850342810046c420f4295a6c3d0c1df605fb05fd83fec165604ab0755811ac0bd6055b079d8181c1dd60b1b07d587f246442068502c282a8c080205f302998929446f21fa102d982d0416a60529024589f42571b0601026182fcc1f460ba302318198c1dda0aad07c083b4467120ec105fe83ff42ba2068905b88e78429720483194a8150c09e61fe89446cfd841769308d87da81a344bc13f0d8ce38bbd40b09370d87da8d9d40b1a1e01028783c3c1e8e05c7076b813dc1d8e05ff17068f0545fc22df49706c15bc541a2d09100a82afa541b3c15055f8883617ba350507df4b03615ba32289a06c10040a56061b19ba81a02601b066905a3848d42dd20f47056c8653a77eb0bb5032a8432267eb0bb5031a82c0c16b12df583008130c1e66044d03268108c0a4635d9056f4bbd6080204711d5483ec275eb052b055583eac32f60b2b0755811ac160e1f069c7ac155c1f6e1ee102a1819a41f6a0bf31a84854c41d96108c99bac11a41dd204dd0fe04b5d61ef205850ee6860540ab60ff1059589e640a5630089b3acf0540ade0b2f03008130c0bfe2bb50226819340846052317f082b7c1e663bb502e38175c15ee35d89ddace4a41dbd2bb587da894d417ca0f0d055f82f74566a0aff07af8e2d44d6a2d09078889a24155d26b58e938171c1d8e05d7165a89c64155d2cb58300883e4722a22d89c5ac2ed4154a2f65139a885545e6b041f1a0a83efa4e6b2d09134483efa566b0bb502fa82bfc1ebe0fb50f6389b524a6b0bb5170a82a944fa931359d4c89d62426b0bb5029582aac1f561da5059583aac08d60475076283b6c1f0e0ffb08b24e0d6160e0487059583aac1df60f5b0ba24df56662233d093eac2afc17ba34d507d083c445a120ec71344873340b8e0aff022f89b5475aa0aaf1cdc82dfa4dab283902d74eb561f6a05ef02d28167c2a620b3508c64d3561ebe2754926ac2c1c090e28d5859583aac0a560efb07ad8dd566442174493aac8d5415fe28391d4a816ba46ab0fb5057f8ea540b5e2f6510aa8107c0b4a210890aac2ed41e8605f30299816cc1f7e3ae902bf82bbc0aa60653134a8c8840cc204e1029583cac15560fab0595812ac1d56046b076d83cec1fb60b1b07c383fec3f920ff305e188184086a05050598810924d2b25d9115c4ea565ce22a95998a83efa652b04c302a182af4097a05b705db82f240b9205e3027683d1c158e1b59079182f5c1fae1348998ac9a24725205c705d38159c0bae2d189c8ac3ff40a3a0ed10b248baa41dd92e1585da810540b5e0abf05ee83c4476520fbe9e0ac17fc40292c1582ee8e4a2682b05dd13448e062702b05dd07e8883e2602b05dd0b9648056176a0f4302f98aa941e26049307a7818bc1d8605c305528f9945dca1095029582cac160e0f5d05d94bb96176a3365077a87264160e0487059583aac0a56045b07ad82eec1eba1b691f4c8e3c408012f6585838121c16560eab02958c0e266cb040107ae82ecc160e0487059583aac0a560f5b05dd8f8427ccb0bb51432815d41dea0f5d05d982c1c090e0b2b075584c941eb60bbb09534a19639320b07024382cac1d56052b07ad82eec212a0bb507ae83db4534a0675099283d3408fd29a5895384b22634b0bb51b5284b240cea13249b52c2ed409f21cb1174c4aa961ffe2b2505a7810bc0cbe1f491792492961e860505030282f0c54f21de9077d4bc96176a2305077a83d744c492b2587da82ee4544a0b5d02ee82b3c1f9e045f05da8f894154a3f049f12c2ed409ea0ef51312c741c500a22849512c3efc176a208505f2813d4159e0f2f026f83bfc17fe0fb51e62816340856062b031f818040cd20bf307bf8182c1e1e05c707638fb140b220b911d1c4fb16176a3ac50af5815bc77a13ac59a828173c175e360513024f3161efe1deb05da83f940afe04010300819a4408a059105c883e440b1e064f022783e3c7c8a0b8f07ae8741c7ff2280507b68fa6439f13e4587da82fcc174a055507b88129c154e05a707a382b1c178e050f07eb82d5c4e0a1e589022c85e40c7e3e8507af815bc53f20fb51c9489a2462c205c702868159c309235a907688610461093e858208814441ebe056f030083e0453f226889142c2db4085a14c702ce8a014713223f09442c3b4c37193085904c8127a410b0acf15824fc16700a0bb505528dbe24e0b0bfd026983c72560b0bb505528f412460b24051b7c4f4161ebe34049682c1454163d350583348143c091e111907a38109c094e0ae71fac4d8160b9e24049302c3d743a0e0b6d021688fe4083e0bff0d6e4d0167cf233f89202c3d74700b1d071402c3d0c212a20f11bfc4ffe63aae05530f434dfe61f56197b023582f4c310933f985978dbe247f30f43029984584298e2771093a85ee253f30b7d103c4c7e60d0a05850fd08141454f136f987a18cde42f72058707c382cac1d5605bb055582fec1eba0b6d13b88666a41f30af10a8c88b625ef305b7023b83d1c178e05a7163c4cde61eba357091bcc10041df60ffb0595811ac0ab60fab0c644c5e61f0e1cb890bcc3d7c7cf30b2f14dc842526cf30fb502d285d141ddd2a79820083d0c09f20af90ba04b1e609e20af1076882f440c0219430334481e641320b7e9fdcc1924160a068502ad8136c16560bab030d8106c2a512db987da81694083e39b99e1c8b2e25373052b055583eac16560eab023582c1c1f0e0ffb07ae8a0a2457312c90fd689d625973046905da83d0c25921d25075582c6c097604870fe482aa41d5204491df883ba40a560fab020c82cac08d60ff502ad83fec0d0a058502828171428593a3987da816343c02280907b84f0e6176a21d907ba814e478221bc4941ccbf6417693039830d83fac1eb6391897ecc2fd42f72) (ReplayFast.packedGroup 6 0x52b02d582cac1756063b021d8e0225c67066907da82fcc09aa0ad505f48182c1f320eb103418112c1fb20b8917e987f2458423dd297e9c186c16360b2b0755817ac1556322116b04f74e7fba2c3d1ae9cc8845e9925d3823482ed4158a39b9165e8c88409c20661029583cac155605ab07d582cac09560eab05d5811ac0cd605eb024d83b6c0c760607034d82c6c1f0e043b07fd87f24305a2253029989e4c0a3e05b305a8818241e520449077482e5477ea336105a94894e1f6a0fbf0299816cc1f262793057784cc40aaa1527025384b4c154d27939030892f44bf92b9387da8b6e4174a05a505778107c64422f65165e8e84c09c206610ec2814ac1e560aab07d582acc165604ab0755811ac4bfa0edb034d82c6c1f0e0ffb0fe4892f440c12713959282cfc1f5e054f1189c984c7a2705bd15b14b44e176a0f3918614944e4c260b3f1f098b84c51fa0ebe9f09cd84c5c270add075f4d84e5e7a32e29309c137c49c53a13926a816cc0c662135191089d0c5fc5341387ff82e7c0bbe0bdf07da8bf8417722ee297f1c2ed40be624d5165e876e463f205b302ad82d6c0c660b2b025583fcc1df605db022a8abf25dc70edf160a8171c0bae0af716fa4cb8e0cd20bf3027e82bf4617934e38fd682fea49c70bff031f83bfc46c530e396a1815fa41c70bff031f83bfc157e0b7f02be8f58a56c70abf0f648805246c73e611eb1c2ed458c60fad05528e68c17ba2e1517318f18c67b92e63878889f740b5e0b7f02bf83ef46e1a3c6387f18b68a58c70abf0fa48e68c7f461ec91b868a20c5eb93fa385da87b246e1a2b9d05f2810541fca1deb10f08c3725b470bdd11118a4a41f7d39a385da83ed40b960ef50bdc8161c1f0e0b2b07558156c0b760aab05fd83bfc17fe063f189182ee4248a2f23146182afa5e470bdd1e918ac8c63053b2387d08fd3256473f4d07da8c8844ab93d2387da814341e1a342307d088da41f7d312387da82d741d660bb91b868a08c68463c231dce8888e7a7a0fbe9e11c3d744f860abe9a11c3ed40b4a1745020f4a08e1f6a0fa1023682afc7b860f0d13e1c749c0b8e0ec702eb8ccf41f7d3dc397818c884552a05ae92e1c3ed42e8a2f4d02c281a141fde069f030f82de4080a24c3059a813bc1d4a0555097083d1249870401111e83d0a5187109512c14c30e082a05e11ba1813746a853743826e8c0a24e870bb507ba87f240a723c110922857125a8728bd09224d50e08d205e112e4811c41f6229c9101485ee460861245077d82fec16560eab0335817ac163631dd0fe083fa47b1130438200811a465522eed1f868156c16b604db0595812ac1756056b020d8bbf24b07068502c28d2b46a7931839781815bc176a043f033782b3c0c7e0aff02ff82a9461060abf0f648c3746e1a2883833e815fa61070bdd168487ca471e92f0382b7819bc6c06063f021f82ed4159e0aff02ff82afc154a28dd0f648dc347eda121b1a7683efa6c070fad15fe8d00c55ba05af18b883f8c7f120fbe9a01c2ed40852043f056782cbc0c7e041f079282f743bd6247d07df4aff6158a2add179a48ff60cd213330a268592c17d125fd82f9814ac15560b2b075582c1c62f12efd98ee815a41fd229dd1a064abf6176a05f307fa810d41fe6055302d985594274128fd913e8137c4efa0fb50ef5816e45751277d935e83ed452fa0f0d024683dfc75ba268902e38175c6679297d87da83dfc0b5e3add02dc8171c601a0ba702b38175c7679227d8afc8137c1f6a0bb9123ec3ed41efe0f5f057f817fc4d12392914948171c1fc605d71b868b8b42f72058707c382cac1d56055b055582fec667a05a51baa8107a4d7b0fb502e582e341efe292907f18cf72597b0f3b146a812ea497b0b3102248cfd2517b0fbd16104c2f61f6a0f8305c682e0a5e7b05b71b9ec3d1c168e2d089d9ec3ed46e32333d9a828780459693d3d87da82ee45231353d82c382e1c1f0e0b2b025583aac0ab6065b05fd816140d0a1b4511ee83c12447b0af9027c8e882587b0bb502ad83d6c16560eab029d812ec3c993fdd85da814ac3a9a0f2a93eec3ed417721ccd16844cf765c5a370c91eec10041e860b210582815b40b460bc294eec1084511931dd8200811a41dd20f51032c8190451193add950c8e4a255bb06010261811340c9a05df07ef83b7c581a0ade946ec144c61bb3c1511ae83bfc5ebb056f02d78ef441d8e05c7160a83efa46bb056f122e8e5741f6a255d8f63816ba72bb0eff07ae83ed4573a0b2f02d783d7c62e217b91d7a81694174a1095020f876e415dd245d85f2877ac0b3e0eff1a948171c1e1e121b1976848fa773b0f5d055f4ae76165e046902f988bb4623a0f15024a8157c16be0b6907b483e7c095e3bed148e8ac741762271d0595814ac1df6209d05d58136c6cf23161022f48276176a0fff05cd82aec24b1271d85da83ffc4a392b1d85da83ffc212a0be1029582cac4a3b059b079d84962523b2d0507da4c4760bfe0f4302f982afc57da0f13034983b0c0b861c9907578f4b4160e0f07024382cac09560eab02958176c212a236d1df6cc234247d2bed9b7683d7475ea109515768e7b42f4a2f349cf6c3d0c0be637d519888ccc44a612eed939683d0a6ddb0fb50346870fc7bc12aed9c1a860a265db0ec91ff448bb67c5a376d07f082afa69db0bf30cb68bde445b2054305fe873627edb0abf023e82dfa6edb0abf033e82bfc1ebe0f5d1f3648db64ada172505f78d054177d256d87da8c6941ede0ba51c0a82efa7cdb31b102c281a141e8634ad12f48a6b4475a0bc3077d817ec165604ab075d816ec0cb637ad1dd6815b26f5b040107a082b32775b04010590814cc1e0923ad820083d0c154605a305fc86894661129ad820083d0c1f661f1b0583893541656045b077d83c1417860b2102d1815b2695b040107a18138c15c60b050cbd87c6c0ada0f41034049cb60a56197b0cf282cac09c619189e96c3d0c0ab60f5b059583aac1df604870e4c82f0a7c5b2f91025f4b8b60bfe0aff07af83ed4785a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xbff0567810fc4396066f1e898938a43970fad03378832c0b7a2aa5056782cbc0ade0f2f07ff83dfc09fe04df12718ed2c609130cb98248938a4197341312894fd2e1ffe0f3f059f82f3c46253b4b87ff8b44c50722f651e39813fc4e260fad026f8f98441c6057f031e8543c1e5e0bff13898d12c73720fa1077f8ae4c4ba5344b90c587f245842271305ee8ae4c1dfe063f020f8eec43c02200b07d08ca6462323135020d82eac09b62f4d1d918b82a43170f43026182fcc0c36051b058d82cac09560eab07cd8156c09f60607032d82aac17f632210c0a8bd340d0a20d110508930c1ff217a50551811cc0b660b5d076982ffc5c16059305c98970a5c170fb51389818fc083e059f028f82bbc77620b3502aa878041f1a1e431b9e8195a4017178308218decc73e61fc9030d82c6c16560eab10688156c15560bfb1ae94e7ce1e8634e916108abcc41a206091c90877347f7212fe9579c11a4176a05f31910819840a560f2b0555816ac165604ab075582eac0bd6063b05b583dec1636067b021d860b441a206090794811241dd20f3105ca83fd40aca3fdd05a58152c21ae04ad0f8c4f1ce0b0e0f87032382cac1d56046b02f58156c15560f1b1c8c4dece0cd20fb502f982fcc1f7e301502e383b1c3e9a04a707a382d9c0bce0be7030b88ff40b2a040d17998147c0aaa0f5505aa82bbc170a060b05f48112c1d620ff3144282c925e670609171982bbc1ef22d330fe48bf4c0c5218149699cb5d46442) (ReplayFast.packedGroup 2 0x7af815bc1d9e0f2f07ff813fc3e920f7f0337817fc159e0aff1195810fc0a263a2a9195c2cbc4c560abf021f8984c0afa0f7d02d782dfc5f9630e31a71849124c57043f1d15c3b3c165e0f2f07bf8ef2c0cde150f05678ff2c7e962aa502de8984a7f970fad17e5c137c176a041518654ef2e1dfe0b2f02b78137c2a1e))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| pos 103 ||| pos 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| pos 103 ||| pos 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| pos 103 ||| pos 106 ||| pos 124)) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b103 : f 103 = false) (b106 : f 106 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 76, 79, 90, 113, 120, 145, 168, 206, 212, 248] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| pos 103 ||| pos 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 54 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 206 ||| 2 ^ 212 ||| 2 ^ 248).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h54, h76, h79, h90, h113, h120, h145, h168, h206, h212, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b56 b60 b72 b84 b103 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)
