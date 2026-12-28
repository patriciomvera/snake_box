import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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


namespace Packed32Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,true,true),(41,false,false),(3,false,false),(37,false,true),(35,true,false),(47,true,true),(38,true,true),(37,true,false),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(11,true,false),(41,false,false),(3,false,false),(37,false,true),(35,true,false),(47,true,true),(38,true,true),(37,true,false),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 738254851) (leaf 1275158531)))) (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))))) (.fork (.fork (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 955748349207967563039883952259) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37935634227203)))))) (.fork (.fork (.fork (.fork (leaf 20342374506501) (.fork (leaf 78582687194285503361908741) (leaf 90719172731011))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 21442020368391) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 96217938911367))) (.fork (leaf 1187857) (.fork (leaf 44531361898505) (leaf 44533509398543)))) (.fork (.fork (leaf 44531361882121) (.fork (leaf 44533509398541) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 85222151577731) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 13745439023113)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 1015176725534081272640691126410))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 105014032031895) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293657))) (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785)))) (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))))) (.fork (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942)))))) (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 33538124898341) (leaf 24741897609229)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 131404458746027) (leaf 129968307114532419996565670))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713))) (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))) (.fork (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 33538661720085))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477))) (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702322458773))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 135801968418983) (.fork (leaf 135802505322663) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))))) (.fork (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565))) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 139101174472885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372703))) (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 64))))) (.fork (.fork (.fork (leaf 192) (.fork (leaf 4362592305) (leaf 8657575999))) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953526449))) (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 1613893) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 1630279))) (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 119310502125765) (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 139035177109791426989342916) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 100949364644900102929465414))) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412305) (leaf 132505178579145))) (.fork (leaf 132505178546321) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))))) (.fork (.fork (.fork (.fork (leaf 64327672045589) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 1761367)))) (.fork (.fork (leaf 52232641470487) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804653084887) (leaf 142057860602720521998090390))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348761))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769369)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903761928345))) (.fork (leaf 142662397308512430458568904) (.fork (leaf 142662397308512430458568856) (leaf 1794139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))))) (.fork (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 144476007398866557538582734))) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 70925010329693)))))) (.fork (.fork (.fork (.fork (leaf 70925010329681) (.fork (leaf 70925010313297) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328209031205) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630988))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 1957999) (leaf 110621361578709332567834670))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507191877809) (leaf 149916247450678124873580752))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 64328208916533) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025714356761367576756) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8255332459)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 69827243729007) (leaf 69827243728991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 140204578889967)) (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4243773) (leaf 4211007)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))) (.fork (leaf 4260183) (.fork (leaf 4243805) (leaf 4227425)))) (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585))) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4243829) (leaf 4227449))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4424089) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424097) (leaf 4489633)))) (.fork (.fork (leaf 4522401) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4555181))) (.fork (leaf 4407727) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4407775) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))))) (.fork (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14228217940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 12080021523)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 11274772520) (leaf 12550733864))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732))) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 116559910174766) (.fork (leaf 11677687854) (leaf 11677818926))))) (.fork (.fork (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 12080341044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))))) (.fork (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))) (.fork (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))))) (.fork (.fork (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))))) (.fork (.fork (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526))) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 16107044955) (leaf 16107921520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113)))) (.fork (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203))) (.fork (leaf 4496334851) (.fork (leaf 1275125763) (leaf 2348867587)))))) (.fork (.fork (.fork (.fork (leaf 4496351235) (.fork (leaf 4496449539) (leaf 10939834499))) (.fork (leaf 10939850883) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 20341569134595) (.fork (leaf 37934560485379) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 117273036364967636236304517))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 39033669476355)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 79187223900077411688054791) (leaf 83022725570691))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 85221748859011) (leaf 112710479093893)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119690002524450360552145028) (leaf 43433863667727)) (.fork (leaf 9346855575561) (.fork (leaf 44531361898509) (leaf 45631544647683)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))))) (.fork (.fork (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 47830836371463) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 119307817394325))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 10671595675) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))) (.fork (.fork (.fork (leaf 14698373275) (.fork (leaf 1286173) (leaf 51131384569883))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186381) (leaf 1302559)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 54429248413699) (.fork (leaf 55528357404677) (leaf 88255274378863047984037892))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 31338833174537) (leaf 31338833158153))))) (.fork (.fork (.fork (leaf 57727649128457) (.fork (leaf 57728185999369) (leaf 128154696997156145060937864))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90673421184014633310388236))) (.fork (leaf 130304812884133) (.fork (leaf 1433647) (leaf 61026184060943)))))) (.fork (.fork (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 34637770711055))) (.fork (leaf 61026049777679) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 106114751783085) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 64324987412517) (leaf 103915996995749))) (.fork (leaf 134702859460757) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424767508503) (leaf 65424633258023))) (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 105015642841239)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 35737953558581) (leaf 1548349)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117023))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362575929)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575585) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 97926090784102505085681668) (leaf 136617030286623793684693124))) (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 56630687883271)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 128107668906183) (leaf 128107668906181))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 130306960662733) (.fork (leaf 130306155323533) (leaf 139035177109789777520525452))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929432590) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 51132995625029) (.fork (leaf 51132995624981) (leaf 64327135158341))) (.fork (leaf 51133264076869) (.fork (leaf 64327672078421) (leaf 64327403610133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 48934106488855))) (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 65426781003847)))) (.fork (.fork (leaf 65426781003799) (.fork (leaf 65426780905495) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804116066455) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602721072089448598) (leaf 66526963769431))) (.fork (leaf 103972048106303450790821912) (.fork (leaf 136903762043033) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 1826911) (leaf 140202699579551))) (.fork (leaf 70925010280529) (.fork (leaf 106390194929471084095471648) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 16309313731) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 56631493189671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 136905372803303) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 136904835899593))) (.fork (leaf 128108474212521) (.fork (leaf 68726792429613) (leaf 110016824881924623630434348)))) (.fork (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 141303419363561))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419347177) (leaf 132507057660081)) (.fork (leaf 141303419314385) (.fork (leaf 132506789224625) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 151124878140404171691163828) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 66528440148023))) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672183))) (.fork (leaf 140204310323415) (.fork (leaf 66528440393833) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905641107641))) (.fork (leaf 16980599003) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 2072701) (leaf 68727732019261))))) (.fork (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180221) (leaf 2089087))) (.fork (leaf 69827243728959) (.fork (leaf 115457138711701987074490430) (leaf 140204578889919)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 4309251) (leaf 4276485))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292877) (leaf 4276501)) (.fork (leaf 4276503) (.fork (leaf 4325659) (leaf 4325661)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4358447) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4292925))) (.fork (leaf 4292927) (.fork (leaf 4227397) (leaf 4276549)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4309323) (leaf 4292943))) (.fork (leaf 4342095) (.fork (leaf 4276563) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (leaf 4276565) (.fork (leaf 4276567) (leaf 4227417))) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243811)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4276597) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4260217) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4440451) (.fork (leaf 4505987) (leaf 4440453)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4440461) (leaf 4456855))) (.fork (leaf 4456857) (.fork (leaf 4538777) (leaf 4440475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4456871) (leaf 4489643)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4424125) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4456903) (.fork (leaf 4456927) (leaf 4407783))) (.fork (leaf 4456951) (.fork (leaf 4555257) (leaf 4424189)))) (.fork (.fork (leaf 4407807) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 1335435) (.fork (leaf 11678081070) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 14362435670) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335443) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11677319203) (leaf 100067101294636))) (.fork (leaf 117659287601196) (.fork (leaf 98967723868206) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 13087703092))) (.fork (leaf 117659824472116) (.fork (leaf 12214362166) (leaf 1925307)))) (.fork (.fork (leaf 1990843) (.fork (leaf 117661166649416) (leaf 136353804124246))) (.fork (leaf 1925339) (.fork (leaf 38387613732) (leaf 38924746820)))))) (.fork (.fork (.fork (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))) (.fork (leaf 39595999320) (.fork (leaf 40401535092) (leaf 5374525)))) (.fork (.fork (leaf 5456529) (.fork (leaf 5538459) (leaf 5620389))) (.fork (leaf 5702319) (.fork (leaf 46847615557) (leaf 5784249))))) (.fork (.fork (.fork (leaf 5800635) (.fork (leaf 48189956681) (leaf 5882565))) (.fork (leaf 48995361355) (.fork (leaf 49800766029) (leaf 50606170703)))) (.fork (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6423303))) (.fork (leaf 6505233) (.fork (leaf 6587163) (leaf 6595163))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩, ⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scStep1C 5 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scIncC 9 1 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 10 1 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scPropC 11 1 (by decide))⟩⟩, ⟨(sz.scIncC 12 2 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scIncC 14 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 4 (by decide))⟩⟩, ⟨(sz.scPropC 18 4 (by decide)), ⟨(sz.scPropC 19 4 (by decide)), (sz.scCapC 20 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x75d035d40aea19740975805d079d41ce80ceb869d029d404ea1c740c75811d061d410e800ebc3f681f6a07b50dda05dac07683b6a0db405b5c3368136a01b41eb583ad01ad43568156be02b41cb5065a812d062d608b400b50f9a079ae07341b35059a019ac3a681a6a05341935e093401350f1a838d018d61a340a35011a0e1ae0c340435041a001ac3fa81faa07d41bd5f82f500f543baa0dd405d586750275403a83dab83b501b5435aa0ad402d587350335409a831abc11a801aa1f5507aa03aac36a816aa03541d55c1aa80aaa195409558055079541ca80cabe1a540a55012a87150315604540855002a0fcae0f9407950dca05cac07283b2a0d940595e1994099500ca87a503a5606941a95054a014ae1c940c95024a0c4ac1128012a1f140f15fc0e28362a0b15018a0e8ac1a280a2a19140915c02283c2a0e15030a0d0ac1428042a1c140c15e04140815000a87f903f9607e41be505f201f2e1de40de502f20cf2c13c803ca1ee40ee5f03720d7282b9405c839cb0672027286390239700720fb283d901d961b640b6501b20eb2f06b202b28659412c802cb0f320732819906997053201328719031960464186504320032fc3f481f4a07a50dd205d2c07483b4a0da405a5c3348134a01a50f520752c0d48354a0aa402a5e1ca40ca5025286290229600a41f2507920392e1b240b2501920e92c1a480a4a19240925f00920f12838940c48344b0512011287090309702120412800907f160fc407c50de205e2f01e20ee2837140b88338b04e200e287b103b1703620d6282b100b161cc40cc502620c62ff0462006287d141e880e8b0da205a280d10751706a202a2865141288028b0f220722819106917829100914388a0c4404458211001143f081f0b81e106e141708070b0ec206c2816106617c1308030a1e8507420342c3508150a02841c85c1908090a18840885802107c141e080e0bc3608160a03050e820682c0a08320a09040105c3c081c0a06041a058281008143808180bf02020402800143ff01ff303fc0dfc82fe00fe70efc06fc817e433f013f300fc0f7c83be01be786be02be405f21cf80cf9813e063e411f001f387de03de40ef036f305bc01bc875e035e7c0af032f2097900bc0f3cc1cf00cf21a780a79c04f038f20c780479861e021e400f03f73c1f700f721bb905dc01dcc3b701b7205b819b9c137003721eb80eb981ae06ae415700573f872e032e4097218b808b9802e07ce41e700e7386ce02ce406721d380d39814e064e412700273c3c701c7206390d1c051cc047038720c380439c107000721fd80fd981f606f6417b007b3e1dd80dd902ec86760276601d81ed9076c036ce1ad80ad9016c0e6cc19b009b218d808d9e00d81f5907ac81d606d660b5803590eac06ace0558195904ac00acc3cb01cb206581a59f82960096438b20c5804598216001643f301f3381e606e64173203981d9983660166433301333c03303d320e99034c0d4cc153005321c980c99c093031320898009987c603c640e303633e0b1803190e8c83460146619180919008c0f0ce0e1806190d0c050cc043038320c180419e081800190ff483fa01fa61be80be901f40ef4e0de805e90cf404f4c03d03dd20ee806e9ff0d74057480ba439d019d302740c74823a003a70fb407b481da436d016d301b40eb4835a015a7865a025a402d21e680e69819a069a414d004d3871a031a408d030d30434003487ea03ea7c0f5037520ba901d40ed4c1b500b5219a809a9c03503d520ea806a986aa02aa405503953c1950095218a904540054c3e501e5207281b29c165006521d280d29814a064a412500253f0f140714818a43450145301140e14830a010a70414001487f241f900f930de405e480f207727837201724339209c801c987b203b240d90359382b200b243990199302640c64823200327c3e901e9207490da405a4c06903a920d480549c3290129201481e4983920192434901493c049038920c4902240424c00903f120f880789c3710171203881d8983620162433101313f806207a241d1206881a8982a200a2439101913812206224111200881f0983c201c2436101613c06103a120d0902840c84c121002121e080e09c0c1034120a08020987020302408101013e00081ff107f881fc06fc60bf003f10ef806f8e05f019f104f800f8c3de01de206f01af1e0af002f10e78833c013c618f008f100780fb8e0f7007710db805b8c06e03ae20d700571f865c025c402e21e700e71819c069c414e004e3871c031c408e218700871801c07ec41f600f63c3760176203b10ed806d8c0b60336209b001b1c3d601d6206b01ab182ac00ac439601963e04b018b10458802c07cc60f3007310d980598e03301d3106980298c3260126201301e31e0e3006310d18828c008c61c300c3102180418e00301fd107e803e8c37a017a203d01dd1fe0dd005d10ce88274007461ed00ed103680d68e0ad002d10e6883340134618d008d100680fa8f07a803a886d4416a006a30ea806a881540654704a800a887940394606501a5105280128f87140314408a20850005187e403e440f20372382e400e443b201b2302c80cc882640064787a403a440d221a900a9180a4072441920092386240224401203e230788038886c402c47e03101d110688814406446091001110f080708e06101a1105088084070460c10041104080008f0ff007f081f8437c017c301f00ef08378017870cf004f0807807b860ee006e10d700570f80b80738419c204e018e18238003843ec01ec381d806d8416c006c30eb006b08158065878258005843cc20e60066186980298404c038c383180118430c010c300300fd083e801e87f0dd005d080e843b401b4302d00cd08268006870f50075081a843540154301500e5083280128786280228401421f200f2181c806c84164006438748034840a40324304900090878803887c0c4034420a2101100e10c1840084208200021c3f801f8207c01bc182f000f043b801b83c0b80338209c100e00f60c1d800d821ac00ac1c058039820cc004c186300230401803e83f07a003a086d04168006830ea006a081500650704a000a0879041c800c830d200520809007107831001104108200401f8183e001e043700170380e0076041b000b030cc004c0806007a07c1d000d021a8105400140c3900190204801881c110001021f000f0181c006c0416000603c3a001a0205010c800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x312985c5834b242530beb16584f8a616e20bd307198ba2414113a2984a98932413261fe305f983c5258530de5058982a4c1e260e93077985f2c7c913fc9850c8230c1d0937c9873e83bf42f76087b071582cac14562dc9859d837ac596125c99918821ea73930f33045983c4c19260e7305b98db262f720d789364c3c4c1de53ac9878982c4a55931f630fd14cb263efa0b7d068c4f3261bca0ce904b28cd2249930de506918314c12a60f1304c98372c17e62c31055182d941e29334986f283a94195208991aa4c3ccc19660f1307498372c1be63e49961883c525c931fff152482ddc3fba1fb69524c7ffc107a0a3d066f4f12618020f2d0bd5821ac1c560f2b051582fac6cc208591bc4c3064143222309dc4cf8042ff92b898bcb8330c15ad2389964485dea7b130f2b05f58d7426b13084504b283c5273130c9305694a6261b720bb9055b486261dd608ab1ae84ba261d9a0b489b44c200415420da106404aa2617420c7119888264279130cdd1d044b2261656087a9a44c3cb412da0b23075185ef4621120898637820341cdd2f098600835c412e20ad1079885e0266130f2d069a824d43faa17d51a3082fb41a3a17fc9884c23f41df921098715822c445812e09870685f7a6c130e0d0537498261e561f7a9d04c23741cd92a0985b8837941a460ba50bd28dd8268130ba5078a4902616e20de5069183894124a0f149ff8c3aa41cd92ff1863a8efc26fe3090d0706824fa77e30f2d069a824d415aa37309ef8c296c1ab60e2b0795823ec3ef6382098f8c3a4c1da521f18554832027de30ba50470823626de30b2d0691834f4167a17b49978c383416cd22f186918398c14c60cd89a78c328413420c809c78c3cd42f760e2b07ad483c618a60e53078983a4c17a60ed311884adc616e20d230626829344ce20a09195882f4c19c60f1306698332c14e20d750be1499c616e20d2305248273418e20aa31638cc88419a53471840082dc41d160d8b05c583c4c1d260993058982f4c1da609530638829c414920a09072882c2441a139b1847d821ec450131b18fff8392c15963ab09758c7ffc14960ccb1d58c3b7417852ab1844e82fb265630b7114988348a7963092b070d4b2c66cc22831042c492c610020de5064087f8415220991045c833826e6317d505f649cc6189a0b7106918293414120833056682e4c10560aa29c98c3b542f0129318626829346ec1213185c9820ca7c630a5b04ad8d8c61c560b2b047d8b50254630a3106404c8c61656095a9118c2fb412d217809618c37941a4617e30ff182a8a50630c010796831a410d22fd185f6838642f0127d186298254c1e26099306e582e2c72220d2c9ae8c30046cc20859060c829a42f0121d18bb882f9416460bcd0792822941c1209090fe485e5279a3080106c88264418820bc106404a34618a60cd31ff04834619020bc105484bd463f6e083d04ef49d461e2e0c3d06ab4ad4610020de5059682d14197239911ac883c4c1626245107698274c1d260993072982acc13220d91074c826642f820a4118484914610020b710596829c418e2271105248394c14120e930728832cc1d320a290fe0832026b230c53066989c4273230801059682f4c3fa60f1307498314c19a60f330549826441b220a71063883a6413320c2105a08c24614520c809048c37943f620a710622824c24e230de505a2832e47fc133119d6083b4a46230b710538831c411120a4905044e44616e20d23076682b347c230a09072682a8a6c230de5069185f8c3fc60915068a82a8c58230dcb041583c4c17260c530669820cc7fc30a71063882dc413220d91042482c24141123e1900085e027bc30b71069182f4c1b960a090551829341e0622209f70cb08416e92ee1840882384141126e187668282275c30ae3078a4ab861e260e9305e98f3861ca60d8b1a70c34b449c3092d05b8826441b2209490644828225ec30d7b07114dd8614120aa3041982e4c1055336186e48379246c30c63067182a8a5ac30f2d077585eec2ffa0bfd1b3082164163a095d05f64d98617ca0bb90fcc4e986126a0d3505fe85ff41cba0d1d05f64d186180217bb043d838ac16560a2b063587eac12b631a093d0c300411f60afb04fd838ac16560cab0bd58296c1a560e6b18d0c34d42f023cc11b504ba861c5617ba9b50c33041ae126a1860087eac12b609710690824d2794317bb043d838ac16560b3b047d85dec518120a187a6826d27e430a2b0695822ac1c560b2b0655835ec15f60abb14604b4861af60afb055d8e08272430a4d06268c486141209cd05514f8861a460e0b06e5826d474430acd05514a88618ea17fc9910c3c4c1b95222185ba834b458430f0b06498262a48430c9307854e0861e5a31c105914c08618021771059d822ec15760e2b0595832ac2f560a6b0455825c41ae2178105988e30253830e2b047d4c70612460e2305a183d0c3f460b8305f64eb061d260e529560cf5043f4532c18595834aa458317ab04b84f3062ee20be505e485f241a1138c185688342251833f4105914c30616861fa29060c3d0c17d93f41871189d046e830ee30fd149d061e5a0923071182e0c14ba0bec9ea0c350c17d92d41843d8d5062ffa3f8105fe4e506119a0aa294a0c29342ee93141878983a2a42830f1306294f9063f7a0bec9720c324c14a536418bb882f941e5a0b230684826241da217950fdc8378c11fa09e5052e825741b093f81879682c8c3f7a0c7d14404ee06199a0a0895c0c5ff44b020bfc91c0c34c41a113d81874583c4c1c153581863e87e8a4b030f2d059185df43efa0bed0bde87e8a5d03177d05f64da061bca0d3910404ea061e5a0bdd04ee82fb245030f2d059185ff417fa087d053e8a20617da0b7d0fd1482061bca0965067485f626e03080105b887ffc19de0d9f0bdf8e4027a030c010796821a418d238009c80c320414120a931080c3a4c3fa53e0185f282c8c142609130fd14e80618020f2d042c87e6410d20c690ff48206470030bed1400c5e0460030abb1000c32ac1155) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdb07358323413fa0f35164a82d3413c22a9584ec837641cb20b6917404b256180217710796822d4156a0ad5076a8278417da08430bc0834241ba20a5d04ae82fe4156226049a8ac30042ee20be5079682f347c8a33b90bdd87eec10f60c7b0715824ac16560f2b0555831ac16360f5b05ed85f6c167608fb04d5825ac1c360a9b076d838ec1bf6095b041d8316c12ea0c8d0bca8cd94186a0ad5076a82fb42f023b6518728a3941a120ac91c54833242fea0b5d07904a39613c21f889872c2c8c1ba209e106ec881941df22ac89db2cd9941ba22d6499b2c300442d20e349eb2c3cd411692d658bb882f9416460bcd1b3283424169a0ae505b1887a26ccb0b2304f08353440ca1fa29932cf8047c892265857d82cac4d4227a09a32caa2414220ca69c32c2764530a17fc9832ce64450092065908c8e6941256081b070d89fe2774b0a1104c84ae961d260acb041148e9616e20d23060482bc411462ca49cd2c2f9416461f9b0fdd85e541bc60efc9b52c2e844d4b0875146283642554b0c0107968255416aa0cb49652c902413e617f3064982e4c1516178b04a6834b25e4b099305594dc961b9a0ec89392ca5141bf13b2585f283cb416460cbd075e83b3c1dfa0c650fd48ed12524b0be51e608df2410b209eb06f58cd1412560b2b070d8216c15b20c390bca4d09618020f2d0591831a47a020bed059d83cec11760cbb1be4838ac12560b2b079585eac1dd6179b05b58366c17360bbb05358226c6cc23a011e608288412420e71047e8d9041bc609e307644e316132228c586298254c1e26099305e982e2c4fa2092c9da2c7eec79620ad899a2c3bac13d60e2b049587fac1c360e59056c4a5161536092b04f5821627c8b0e7d15104b916164617bb043d831ec1c560b2b0795823ec2ef608eb062d8388c43a230c09822c5d84141120458400829c4770a0c41054849e161e9a092c9dc2c2dc414e20c7107288212414112d8585b882c2419c1258587298362c49c129859e5887eea630b080105b8829c418e228f905e089262750b0d2d1a42824b2650b0b2d06918200c180617c29a42c2934189a3eb89c42c30441411288585268ee02610b0b13054983c4c1d261fd3146849c1611120a089d82c2cec11760e2b059585eec15f63e0106fe4941617ca0b1b04cd82e142f0a0cc50fdc4b8161ad20ee106ec49816170a08789d02c20c414112a05859683a7c10be0e6c9e02c2c4c15260f13074987f4c7ff1280595a889c447d52092c9ffcc334c1d162279069649fe61cb209d89dfcc394414112bf986188320267f30cd3053848fe64bf23df986f283ce419523f6892fcc3ccc15660f1304c982c4c7df30bd304e98a3e26df308011fbc8379275f30f130fc54abe62f720978997cc332c13960f1305c982c4c17a60dd3147cc29c47b320c70907cc23141bc93f79874c82a641282327893bcc20041bca0dcb0be5820ac1e260e9305c98334c1a660f330549820cc14e20c71074c82a6412823d99193cc3ce42f5122799188824b278f31fc304118d1e614860f0305514e1e612e22f0911c04c1e616760abb0715832ac431137b9879682c8c117a0cbd04fe4cee614560d2b0455838ac16560cab0bdd82bec1576228090dcc238c1af93eb985b88348c17a60dcb18904eae612c60aa2955cc2c4c152622b9878983a4c18a60e8b0fe98d382717330d904cd4a2e66cb20de4985cc32e41bc920b99f3482fb27e731fff07998292c11320e9906d482b7266731fd3050448ce617ca0c2504914b4e61bca0813068a82fbc17fe0cff1234484e65e523e009f1cc7f94182a0d15131ccb0c458520dcb041583c4c17260cd304198df6248730e8b06c583c4c1d260b1305e983b4c6fb3080105b8829c418e20d5107a88e6627bb30c11148c4b766167608bb071582cac1af60afb1af448766123a0bec9f6cc34b4125a0ecd139849b6613220c110ff08c1a41a5a273104964b36612a63aa904c98c4a271b30c1107668dbc261b30e2b06bd483665cb20d789facc3ccc14963f69056e8266276b31fc1074c4ad661cda0add0fc583c4c14952d5986f28269412a20f150bd8825e4100a17b89f2cc2b4c5cb30c9305b94d9661d4a0f58932cc36a444b208990ffc85ee244b30b2d06d4835e4103a0998922cc200416e20d2305518b0a41b96082b064083c4c17260c5304198bfa413213d99840082dc416a209511cccc32042fa20a0898ccc2cb467d209989f4cc200416e20c81066887f041e120b09046c8dc6279330a711e68831c26933090d07134926615220b0906684a266168a0de4984cc7f8419012099840082cb414522d189b8cc2cb41d320899050e85ea266330e93056548c661bca0cb9053b4b46610020b2d0614822641e2d29198ff08c1a2623329a9065a4846617ca1f7d077283bf42f2a0c7b07958316a64330e650fd14886611260a93064983a4c12160a0b059a826d260330e2b059d8f8c27fd3081905f64bfa617c20a089bf4c390c154527e9851585e0277d31fff061f4afa61e260bd299f4cfda47bd123e99d648c7a27bd30cdd07364b7a6121a0a5e9af4c2c8c12460e230bc18c30263d334f10400487a610f20bf89f74c296c1ab60e2b0795828ac18d6086b1e60830042ee2097106b882cc411620d09056885e027ed3396905964bda6165a1fff05d0826441ca60e9306598392c133208990bce82b7272d309990bce8226262d317cb1618485a63faa35a89f34c38ac16752e6994e08f8026cd30b13054983c4c1d260e8b0fe985f2c58d32c311754834b248d30de5048a8b04458613069840082dc41d160b8b07898264c16260bd304a9832041412176106c84d6a62f020f350770832d2535317fd18d4c3b6c12561fba9f54cc7c41b152ea99c88824b26d530f1306e58b0c27553095310788264c45530b8b04964f2a6169208e505514d2a62eee0ca906e74e2a62ee20be507a4823242f293f2990a0821ca5e530b2b057d4dca61bca08b9059c833da56530f4105388e6242f253d2986bd87dec1c560f2b051582cec4251) (ReplayFast.packedGroup 6 0xd9d06824ed0e3ffe2543056e8292c12960f1304c98fbe24a870801074c8266413d209a906404f90e176617b307898324c16260bd305698a3e244870f1304394f10e100208a110214d10e145608ab0715832ac15762d609021c3a8419013f83840087ffc17a61fd3078983a4c1e660a4b10ee82a4c15ba09411dac832025307080105b882f9451f20c71053885f3c198a0eaf061887f4477f20c809641c20c418e134838666827d249070c010796829a41cd22fd09041c36741cd93f038796823ec15f60e2b059585eec11763e410bfe4f40e165a0dcb0be583c4c1d260f3304258800c1d320999058383ba47fe13a0387288a8c2540708751c624c80e13320ea9040082cb413320e99055483ba415d23bfc9001c2a4c1966084b04cc83aa447f93bfd95be839b257fb1f7d051c4cff66a920de491fec2cb476fa0e6c96fec39b41546084b074985f2a53fb340905044c7f61002094106a0823d25dfb0c6b1750829ac1cd60b2b0655822ec13f638fc967ec5dc418d6238112824e3f675023540947ec28ac11560e2b065585eec15763a810bfe4edf642fa080095bec312c19020b9306c94f5f61e660ab307898264c1626297d85e98274c6fb1217d84cc83a6415520be90640499f6165a176f0777890241de60df3078983a4c3f160cb30565839b47d7a0e989fdec2dc41a460e8d04c682f7c1c5a0c8311decae941b153dbd86418208c6b7b0ccb04e583c4c17260b1305e98af727d7b0c5d0fe14baf616e20b2d069183a34131a09bf043f838b41cda3af90745492f6165a353d07898334c1996328507368212c18960e9305c98f4f2667b0b2d0fff8ad627a7b1fd306c98df626a7b0b2d058982f4c3f1637d907368374c650a0b9304e5498f61ea22b289d1ec2cb443ba0f13058982f4c3f1637d907368274c5e4a3f68981ec2dc41bca0bd30439828242eca0811041c4af761ba637d899eec5dc4179a08b5065a82e24169925dd85b88348c164a0f59057b487763ffe3f589f6ec3d6c19b60e2b079585eec1df63b88996eca26441f208f69e6ec300417ca0f2d06dc8319476ba0929059482f5c186e0f371c9a82b6276bb177106f282f9416462bb51f4e82a342f1a1f8d07a38339c1dce0d6f044f82efc14fe0e7f0bef822d415b60edb06ed838ac12560cab051587fac167609eb0fdd8246c7c8a09fd05f18344c132a315506bf8b2c416c20a0d073b832e41b9236a49f4ec30041e5a2c2d158e8355416aa0c5f1b1a82784493a0e2b138e4927617ca0bcd056d828ec2f7608b51f228244c1699271d847d8f80455692b1d860082f941e5a0b231c7682f147bda1ffd048182c0c122e0d370fcf87dfc13460e3f17168f9141a2617ff05068e7d4503a3f2d05fc4a07618020bcd04e885e0414560d2b071582cac15b60a3b046d899d27bdb0c011ad688bb45c5a3e451f00823ec15f60efb071582cac1e560adb06958336c6b5122ed860085dc417ca08510628889b271db0c010bb88379417ca39ad05c88214418a20bfb05d382b9c17ce0e17048b82d9c13920e0d1ad68c9b41b8a17c5161a8229c162e0b6104098ef5264db0be51136c2fe413f20b6917d6838ac2f760a7b1f228344c1226084297d6c3d6c11f63e011f2287eec12560edb071d83cd454e935ad864d8c4d4153539ad860082f941e5a0b2317168f9141a26099505ca8dfc4725a1ffd048182c0c1a6e1f9f0fbf85ffc73ea3b2d1f96c326c506a0e2b077089fa2765b0c011496837e41ad2178106e8828ac1c560eaa9c96c85546da9292d879682c8c12060b0305fc4b8b6180217bb0fdd838ac12560a2b070d8b8142f012c2d860082f9413020d8105408ed34132a0bc50662837142f8a3e450bdd87eec10f60e2b049582cac14560b1b07ad82cec13560a9b076d838ec12b632cd04f08bb52659b0b2305e6837441e6a2a75045a8c33413460b4c9866cb0d410f20b610bfc8cd8416d22cb49da6c2f9469ea3e4504fe82f8c1a260c9505ca8244c1426097d14268f80411f60afb077d838ac16560f2b052d82b6c14760ebb045d8336c74e9284d86f283cb416461ffd048182c0c104e0a17069b827bc3f3e0c7f0fbf838fc2ffe0a0d1cfa8983416c20dc919468276c701a0b2b074d82fe2651b0bcd18468326c1d360e2b059583d6c127626749846c37941bf21fa90fbb832e4721a0e3504ea87f541d7e0f4d043a89a94443231e89c86c2f3414b60e5b0715824ac1eb60e3b133a49836179a283505fc8e0341d6a0b4d051d838ac1eb62ed49c06c5dc415b60edb04ed838ac12560b2b0635835ac1a760e5b06d5834241ba226a105868e75273eb0de504f08a0d41bf21fa9107c87ddc13920cb905d082fe41bf20a51045489f5269eb1771079682c8c2f761fbb043d838ac12560b2b07ad82cec15360edb071d826ec12b63a75048182c0c13460bf91b3a827841b120eb49b3ac2f344ceb0b4d1eb24e9d658ea0e34953ac2c8c179a0cb513da822d258eb0f2d059182f34106a0bed079a82da4196a08b5054e89ed613c20b6305a64aed61e5a0b2305e682af41d7a17a306d18dee43f76092b070d83b6c1c7609d9045a8278416992ab59f22821ec1656095b071a4b2d61bca0f2d05f68b4d417220bfb05d382b9c17ce0e17045382c5c19720ba10409824344d492d35860085e04106a0e349c9ac286c1c3631358715824ac11f61fbb19324d8d618020f2d05aa8317c554a3119173482b6a586b0be504ca8f91471e23118941ac326c1d360e2b059583d6c13b62ed493eacaf5414e13bd5865c8da9257ab0cd304e983c4c13261f8b05598c6624bab0b6113524e7561c6a0c0105e6834841c423724976ac3cd4196936d585f283cb4179a09131f00823ec15f60efb071582cac1e560a1b052d82b6c147617bb045d8306c19b609fd079a8c55413c20b4d045a82b5417da0e5d049a4c556552a0f2c90aac2f941e5a0bcd1a8a8325412263e01047d833ec15f60efb04fd838ac12560b2b0795832ac1d560a1b064d82b6c3fb60a3b0bdd829ec1b360d2b078d822ec1836))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35db9618896141a5939db86298daa4518931db85b8837941a460c09051283894124a0d2505928261c134e0ba70fcb826bc1ade176f0fb783bbc13de0af105a282f94165a381b134d82fbc1a262b9b075c836e41e1e0af7162d82c4c11260f13064983ccc17660c7310c58ccf42f3a3b4a962dc21d410022f9b06408c02c3ec217b31720836425f370ae90bf0826447e5217d895cdc7ebc18ea2bcb158d8b08c18de299b144d839ba53370d0d164d823ec7e060e2b07a18bd824d370de504098f32c1e2a26c90fc54f26e60320a5a964dc34347826382111c48e3f251370de515a5881cc1da60e9306f983c544a9625d2958dc379417ca0b2d05898224c1b260f13064982e4c18a60ef306398312c1e2a3ccb05f182fbc58463fab199e85e74133a1fd91d754e06e1bca0be505968af2c54560bef06898b08c3f5e0c75103588bac16260d93078982e4c18a60f3307798312c1d320f15073683ba475d70f0f075c8e6ac6ac522eb86f28b9ac7cd60999074c8bdac3f160f13066983bcc76552f6b840082cb41e5a0e6d11fe83a7417d20af70640839f47c8a09a9140585eec15aa20b89f35cc2ac1bc92e6b840082f941d720db9078782bdc40060e930fd9829cc60160c81057485f842fb1206b843a886aa7f570be5062983ccc17660d7310c58896415ee0e4f06dc839f4702639ab8637834344a960e6e90d5ccf2c49560b13078987e4c18a60f3305d98266443160ba91a55c33841b2124ab86f28b4ac133230ab865982acc1d26099306f98274c76570f1506378d58c1a1a207307374b4ae10020be506d482ea41d520e4f064082bdc18ca0ec1073e8b8b47c892a2b86f28204c1e2a0ef306f983c4c1d261f8b065982b2c599631989fe5c31c414e21fc104a08320277970a4106404af2e1c1a0c6e99e5c200417ca0eb906dc83c3c15ee2003190183a4c1e660e530fd983c4c1322300b05898cb2e2fc20c809165c370c6fe13ccb9e4482cb259970b2d133e83874104538cb98e182cb251970e8b11a58362a41970801062983ccc132217c1074c4ed2e133a1fd895a5c314c1ca6234b878983a4c16260ed310394952e4e160b1306c983c4c17261f930669834cc1e660bb30625829c418e208d107a882f441c9e0b2d13458862c1cda0e9d11c582ff412fa0f4d043a837544431238b879685eec3f760e2b049582cec13763c3305f64862e165a0ea904cc87fb41eb1268b85f282bdc6e322d85073e8f91418ca08e906488a02c2f762e2d06f0830d41c560aab079049c2e40e60ad307698324c1d2608530bd98362c7fe617bb0fdd838ac12560f5b076d83cd41e9a08750516836444962084d05b087d84156a0e7d057b4a02e79ba0e4e9805c2aa43ec20b589ff9c5ff4137a3e45057b8977415520875125848fce16e20f4d043a828b46de20a4d1c424a7ce5de6093f045b82ffc4c712ef385f282cb41a461fff06868a4cc14da080306018280c1c060c27070b837bc195a0dad051f82afc5ae62d331f3982b74104a2ab30bbb4b5ce16e20b13054983c4c1d260cd30fe9898ca7ce71fff169982b745566177713d9881ca64e70a2b0695822ac1c560b2b065585eec15f60abb1aa0481ce10020a71063883d44546127b3866982b4c1e260c930fb982dcc43660caf18d98373c11a20b7898d9cc1e4706521b3871882c127d6717bb043d838ac16560b3b13e94aace10023333066982b4c13a60f1306498264c11160f0b055983a64133231fd0640828c410420df49999cdf6414e23f8306384b4ce1496094b07898264c52f9293396188372c10560f1305c9820cc482526338538831c410620d510504488ce1d120dd09e19c2b543f7a1f831ee9490ce3ec20cd89c19cd10c5ac20e2b047d8d50410f60b2b13e9c37ac77a7366112418216267a70c011bc483cb27ba717ed054e822a443b925d3840082dc47c263ad317a985e4417e209e7060b8938a75a70b7105f287fc4158e1fc707238389c586217c506e583c1c1e2608d119fc4bd4e16e20be506918d54c1a4a1f970bb783bbc44460bee9aa9c2f9462a608b7041289b8a62a70be505968914c115a09ad067f87f7c138a08250be282cbc12ee3d9305674914e17ca0b2d104982714104a17c511718a64c195a0dad051f85ddc1b9e3d938468897e414e23b431d648334a53272c2916188372c10560f1305c98334c106632929549cf24c7c8932939f618df641e9d3c93860083cb42f76087b071582cac14563d129049c2ffc58522c3106e5820ac1e260b930669820cc53053d13859d8256c1a6a0935056a83b5417da08350bc04f84e6ac6093f05f78389c1a2e08b705ff833fc4c713c1393d182c8a58270c7d1ba04d04e10ea36109209c21d451a138138bfe85eec10f63ca1071582cac760a08fb0bbd8dc8a57c7304506404cf8e53c60d9091f1c2f947c8a0e7d063287eec796209d894f1c7d8411c2245890f1c200416e21f911a3283c9a4dc717d7049b8cff4413132e39f2c82de245c70a4f0657838bc11a224e396188b1c414e128e3963183cb261c70f2d0515822ac51fa0e2b065585eec1af60abb05fe8248c48c60e229ab1cbe8c144a0e8706d38215c11de0def131c829ba6cc70f2d04918388c4146095b0595821ec58c70bfd0bfe8918e14ba21d89c31c30046cc20859053482c842f012fa385918868c4f470b3b045d838ac165617bb06bd82bec6b470bfd0bfe8248c1c460d631ba04868e1e5a33230715823ec6946177b0fbd82cac1e56087b06ad8e9826947092307118a304414625c905fe4828e1e5a0d351491824d26e470f2d05918248c42460e229991c3cb414b60d7b069a824d412460e231491c3c741aba0bec9091c7e0c2f062ac09711c2cb419523cc910ee829643fda28b89111c2094136e2c2385f282cb4138a17c50fe78393c75863ec3066982b4c13a60f1306498264c3ee61f8b05b982acc44b2254307368c70e1b3a179d06824fb0e10020a71063882d4457f13ac3859682c4c11260d9307898324c17260f3306b9823cc189622590736837a41d32) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdad1dc78de3c17fe0c75051f8379453360abf1a2b881cc195e094518d98373a6f1f2eb115708c6c2771f0be50fc2820941b8a0bff06e78cbe42f85258f8bfe8c6a41569298f86298254c1e26099305c58ea126d1f0965101349a3e59b23c989d47c334c55c20ed29947c2004165a3f0f0614838a41aae388f92fb8325c611f0c751047cc9cc7fed3f0f95fb8e76c13220d91063a8c9cc7fee08010ff083044190230690fb08fb642fed310f84008e76c4d4a09910ff083044190233c71834880ec18820f13049685f4c19a60f4d06498234c41213ff79f2285eec10f60e2b05958b72257ef39db04c887f84182230691f6c8257a4bef0b711ced89a94132208e11c4282dc41a460bd304198cadc1e260b9304a482ecc1d16082b069682b3415462a09053183d625eef0991102b836424eef1f8b115c8212a56ef0c0f1ebb8363a46ef203b184c4f5de1bca213b1a938314c14a60f1306498c0f42f663ef0973bc3ccc55c20cb2933bc216449061f98953bc3794128a0c4519434f1de7d860cd30789891de17a60dcb16344a1de1a5a092d062682934720d2fb786f282454786e17de9ddbc2a4c42023f3a99dbc286417d923b7859182cec11760e2b059585eec15f635810bfe486de19a60ed3078983a4c1b960d8b16188ea12656f0bd3041983c4c17260e8b04158b0c4125928b785b88334c15a60f13064982f4c1a160f0b0504839d44575233785b88234414e20cd3056983c4c19260bd3068583c2c14120e7514a0498de1bca094506228293a646f0eeb1b18837aa786f3e3906f24b0de1e260e9305e98372c6b2d2837866582b2c13960f13074982e4c17a60d8b06e98d35c46223cd69eebc200416e20f33065982acc1e260e9304c982f4c1b1609d319ed8d35c79ae0a710bc888c4279af0de51c6b824b269af0de506968e35e67b60813068b8b4e241af0de50bf187f8c3fca0c15048a8b49c67c5335790228c61419013d5786f287f94182a0915068a8b0c458520dcb041583c4c17260cd304198a95e18e2259705384895e3f020c809e2bcd9a478852c5787528d61a68af0de50622838c418e1285784b28b0a4788520578fb08c2627f2f09e90574833926f2f0bd9052c49e5e165a3ccb18cc8b91c3f860e9916cbc38746a0d359786c58b1a24b2f080105b88b20c74060a0890cbcb0c47a753e978400837946c4e33fd16148cc5c1e260cd306b983bcc682e0f1505a88b0c419020bcb04f48324c11323f390479829e4719533178400837943ee60dcb16188f91c1e2a09f306f98324c1d260b7307698d05c16a20bb10640827a411320a7904824d05e100217b1061883204135208990602825e25fcf0801059682f4c2fa61fd307898324c1d260cd30799835cc11e60a9304b98939c4cb2333d10ee85e741b3a09a90640830c42f620a7907824d39e1c1a095e9273c2cb413320e9912a1836a4484d3f6785b8837941a46096506748f3246c4e0e9904d2836941e660f1305e983acc10e61f7306e58282418b20aa30fe887f6411c608849133c379468ce0a1510334d19e6172087514334e19e73b63ba49433cae9c12bd3067966c8c19240cf0de504af8372417420de505a28c69a574f0de50706890e4714e0c150696824b4189a267113984c69e10ea080106f283834487238a7060a834b4125a3c051a4283c4c5d762cbb06404e29e1bca0d231193834b4125a0c4d1a42899c41e2632b107798eb82464f0de50ff2898e25a4f3a2706f24d49e10020d9104c887d846595312787968248c1c461f8310604d89e67fa2c2912a14e89e18a6095307898264c1b960bf31f244d09e198630469213c364c1bd20b930625839b2404f3a2906f24ff1e18020f2d0fcc8216410321fe911184cf1e10020b71058982f4c57c535c784918388c16ba2ab094e3cb0c4638f0d230696824b4189a3a209b63c31ec1e5608eb062d88742658f176b0bcd88742798f0e7d05708e192698f09730bb98db22718f0de50ff28305458622c2906e5820ac1e260b9306698cd1e106628f891a3c3cb4164608bd045f83cbc15fa0cc3043d8a6ec1c453e479bc3837925c8f084b05658f32c10453a478695884e467713247860083cb412aa0d55071a4d11e165a0d230fc58372c750d3047860083a14130a0921048c4de1e1e2a2c290779837cc1e260e9305e983b4c51f1358786f2824e41bca096516434c61e17ca0a650bc182fe25d0f0be50689820f414453a8785518290c1cd9328785578d744179d3c87856087da2590f0f151614837cc63e23ec29443c3cb41bba17dd05f64fc1e17ca2c0705914dc1e165a0d23041187f0c1506088307218250c5bf93507862e839b24a0f0d3107644e41e16e2360706914c41e16e20bd3071982d24141136078466833346ec13a07875283c52540f0cd3079983a644f7609989603c384c18261fa29203c2dc418920e4906a48e1ec1c593ffb85b88348c400632031bbd83a4c1e6608b31ce487ecc1e260c930431833641ce60b7305848abe25df71771059182f342f12176305a64cbee79820e70917dc7e2c10960c4b078983a4c17260cd30fe98364c51f13f7b85d2829341511377b85b8837941a4620031e8183a4c15461fd306f987d9453f9397b85b8837941a461fff07168292414120d5104a883c2416120d83078a82d6415c60bbd1d5c4e1ee16e20de5069185f34149a0c4d1e54828224f773fcb04004eeee1b7a0f5895ddc82641e660cb3078983a4c17a60dcb06c58d76a53770b2b0bbd4c6ee1d26333890ddccb8c14e13ebb84188d20a5d77080106298334c1b220c4105384caee48420ad2915dc29341aa21f74965dc200418a60cd304c882f0418e130bb84918a38c1c453f3b858982a4c1e260e93074585f2c1a5a3bdb04964f4ee1a5a092d05b88348c119a0ccd1f084c4ee195228b8909dc2dc416260a93078983a4c18a61fd306c88bb8413213c3b8bfe8fb74109a1fbb079a824ac1db60ab4901dc2dc41b2209910bb08e2124fb70e9318b44ef6e16e2392106914cf6e16e20d230746826341459) (ReplayFast.packedGroup 6 0x5a20a310c38347afa5a219f2195102d44352210537838348e81522185f283cb4164652c1057683bb413da08bd065e82af41d7a17a306e385f9c1ada0da3057f8344c11be1fdd077e85eec3f76087b0715824ac16560a2b076d838ec1cf6177b063a9f70487830e0d041f5f70610020c0105f2897e47c86544105078c3fc152a72c10686820fc67ba2efb045f823441eaa0ed512c78b5cc14e2178105b082b4c1d820c93064085e4c930172c186218248aa5830be5079682c8cee820903068185ffc1a260edf0fee9a3043fea4741071f5a3061846177b0595821ecfe8240c18706838fafe8325f91f21951047c8a0d0ebba0ded045c1217df23a0c90e44fbd7b4185f292d041a266b00a5a0c200416e20b2d3d2083d7468ce1fdd1bf888bec4bf20999074c836a413520e6d05f48320416260a93078983a4c19a61fd30538831c412a20e790504831247c8d7a41860083cb4d6027181049482ca416ae604112fc8f90ca8820a9712ea88bbaa8830de5059683a9419523df91f239fe0413324f01199e581061c1a08d6a020ced142ff97f8185b8837947d2e2fe706b28282412a25581044c83ccc11660cb3055983c4c19260e9304c9839cc16e60df304e98b562ab031ff90702825e47cb217b0acc0c31d440bd6981863a8be7a930309a907a05c606fd026080a8c0c37941d4a0ca92d405fa061bca081f063a9a2041bee0ea5065496a041c1a0a1ead40c2cb445f625f91f2188fe47c8e2a0504cc82074617e0eb304d983c4c1d260cd305498fb0c698d68819f22821ec1656095b192358206fe0234e71ebf5fc0618ea3d7f3780c7fd440bd4f01840e8d31c617e0e9304d951c06780a231ebd80c383448723ed8b580cdfc410ea6e00b980c372c2f96082b078983a4c17260cd305498cd1aea03090d2f005540619860d5b13048388af2031fa50544564063ffe0d7d05ea82ed2e203208304115440617426600b080c379469324000bf00d8804176d5e01917d88dfadc030de5065c8ed7c50bd560187698cdfacc03080105b8837942f220c17068b829c4197226feb100c3794170e1fa716f49b00617420cb9129f5d0061bca0ba1065c8226288030ac704f3825dc19fe090d1fff5c006150e09b705d08fbfa80030cb91daf4fffe17423bfe97ffc2dc417a638851f144effe1bca0cb9162f4cffe1a460d2d11b0824b25bff3e01047d82bec1c560b2b0775822ec77a53eff86f2826dc197231da937fc334c13a60dd315ea83c4c13260b930fc582acc13963ccb145f4c3fe18020ceb070d8276415b208c10bb44edfe46ee099095bfcffec1411337f86068a95a46ff3ccb1abf4f5fe10ea333e96bfc21d460cd357f85968348c65f222fb0fe18208c150608830736831741486277905514c9fe16320de505f288efc3f0a082505628371413be0a2f05a78204c10ea39db1e028c6fc78ed33bf84708f37a477f08751b088e76c797e3c0518df89f7c12bd31bf84008262c1b163471121c8324c1d2632b705a983b4c66ad3cbf86f282854118a2ab917a88fc3a517f3d3f074c4c2fe165a0a1d10c58de5c1131373f8fda8ecfa4e7f0c75040f4ecfe18ea0d5715fb4ccfe55723a8f180f4f4fe165a082316cb87f0a4a7f08010596821541caa0d1f064f85e7c6c7f3413151f888fc183d2a3f9a6f8307a647f0edd0411488fe587e0c1115014b0fe16e20a0905e983c4c1d1627de981fc348c10461fc307818dfa26fbf08d51d1e49f7e10ea3ed89defc31341e063ee1071648f7e165a0d23058982a4c1b260f13074982e4c199617cb06258f32c10461fc3064183c0c750d22df8641839b279bf0de506a88fdea69bf0d510526829c465761774986fc22642fb20d5904ac8b49c1921275f8fb0898f276bf080105b8837941a020b010fd082184158e1fc707138281c10260ba106488314c1ca60f13074987e2c769d225f843a8e19a78bf3085118f4b17e55723a8f1a0f4917e10ea21e3142fcaae4751e30ce902fcaa7c4a3e2f9f95cf8f26c64e63e9e9dcfcda7c18012b9f85f283a54653e2d1f1f4f4b67e3f5a086d148f4967e165a0cad04878d2a414222f689f4fc300465e2369f849a834d43faa3930954fc3834128d329f8515834ac11560e2b0595832ac5a42251e944fc243c42761f8e904fc37945572091518424dc7e4eee2e771e578b07c1d26381e918fcd844751e268e968fc296c7cd23df0928fc3834181a0dde948fcb87c17c9311f85ff8835c161d3e1f94f98974a5c3f0eb906dc8e87a4c3f34af05b84e87e165a0d23049e834f41e7a2b76960fc7f4c79c1341f86f2823144d1d381f86f283d144f2d301f9ff7837bc729d3fef93f7831d46fdf0adf15fb49fbe4bde1ffd1ced826443fc20c1118348fb641c7d25ef860083cb469de0929059482cdc16ae36ef9ced89a94785e0b61054b88bbe1cfa0ed914c28f91269df0c0107968cdbc12aa089f042f8e76c4d4a3c2f05b0837dc1cfa363499b7ca6bc7f5e0adf1b378e76c4d4a09911e1782d843fc20c111a9782fda6cdf0c010bb8839841ac239db04c88f0bc3fc20c1106838c1a41cfa0d2d04268963a7f5f0c010bb883794585e0e6104b08309c73b6268f04a28f0bc110e23e306834a6be2ee20b230bc687e3414fe39db13528f0bc16c2080f073e8963a795f0ccb157082b2a695f0c5304a983c4c13260bd305c5834b4510a092c9b97ca4bc13220d911e1787f8418220b6106078d4be60d20e7d1e1d834b2525f0b7106298254c1e26099305e98382c171638d906968293414113c2f97bb82002585f0de5176789f3c17ce268f04a2831143f0a0acf18d982cba4f9f0de511a78385c4d1e39db0fc28231413220b170ff0830445336306913c287d9a5d9f0de517a78833c4d1e1f8505a28cb7453360c771ced83d3413223dd904964c33e65ba268e9067c3794669e097697a7c3794669e177693a7c3a0c2f853b4f865982b2c4f2d334f85a289a3a469f0b191ea7cc53c4a9e1f8513474953e651e394f85378a53e531e26d898a7c2cb41a4608030601837bc195a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd57065c8dfbc3fca0c15048a8b0c458522d2704c8820ac3fc20b930640820cc40757d09b70487ed4ea116d09853487fa42f017509863a91e4473b66490a284dc4244cee0eeb05f5838acede171098515834ac1c560b2b06bd82bec6e456e0985f287ffcf7e20cb7072f835fc124e08f706ff85fbc15fe0b170bff830f4177264090fc2826546fe25409a20492182c81350092c04510261bca09153f70560266fe20875106b8aae44a9d50099f00823ec15f60e2b059583bac1a5608bb1fe38313c6fe2225ebdf8c2f943ffe2e4921b8827fc2f8e0817071b82bbc173e1fbf0bbf82ddc104a48f105f1836547e0e08fb057d838ac16560eeb0695822ec3ffe0c3f070695bc2ede32609207055bc61bca1fff042c87e644cee3fc719e98273c115e2637162b85e3af9e30c0107758296c664608590fcc834d4126a0abb056082c8447c148f18fff91dc410ea6491106b8e76caee20cbf168f8ca7c773d57718fff9c384187d47718fff87fd41a1a0cbf3118830fae6e308590fcc98dc61cd233b6a1b8c300417ca0f2d05918344ce8e20929069482ca414ae0bd7061b83cdc112e0bb9041282e641dd60deb05f5838ac16560f2b068d823ec10f61f7b0bfe82ff418fa1fa307718378c57fa0e23074b87fd444bd7471860082f941e5a533104238299c2f5e089f04cf8317c1d020d810bb6833b42f6e0bb904129f6c2af630b23051a8296c12b60d5b071582cac1e5608fb043d87dec6b457db199238296c1cb6095b06ad82d6c1c56092b059583cac19560bab063582bac1336097b047d826ac19d60a9b042d821ec10d61f7b0bf582ff46cc208590fb49b2c41e1a3cc106b883be446716cb18591902c43f460ee306f18cb241c460a230686823e415f209851c5483ac28163177105f282c8c1d460a650bc18ba1c12460d0d04e183214150a3187111985e52a6630be5079682c8c846208bd065e8371c2fce0d6d06bb82bf4177208250bdd87eec10f60e2b049582cac14560ceb06f58256cb4620858ab18c3004126a0d351c318f21ab4634bd10ffa83434107e08bf3118cf55ce1c1423185f283cb4164643d104818340c144e091705b687ddc177208251743835ec16f61f7b0715824ac1e560a2b067582fac1ab60859153b92f443fea6311243052f46126a0d351c3183b543ed143d186f299d443f0a091504a28311489a265d185f29474417720eb906db83adcde02225ea8e8d53443fea0e0d05379454410ed6ed18bb882c8c1e4a08a506528253c105e0f2d1a218c1e47d662d610bfe838ac13363fc905f682474163a2724aa68c21d4413e310ea268c2f94198e0ee7073b8333c1a5e0bb90bef95d441a1a0cc318718388c7b121f7aaba8dc384167d675185f29a544198e0ee7073b82ee4104a17df07068f0dc48727551068699544167d7551987191544caa30875143b51546167e7e512d488333ad2a376e120a89bc0490c1515185f2820945f4541519b0492182fca3080105b8837941d4a730104688f91c714e0a71066982b4c1e260c9305e9838cc14661ff312038a2dc1412233704c18f37c1c820cd4bc28c37943ffe0b192fc882bbc168a77111b049a84490c15f9186f292e4417c67b9105a2921848f231fff34305ee4617ca0d13144c9ac0297230de50fff9da44196e0e5f06bf837fc15fe17ff144c8277cd6021fe5060a8b0c42f960e93100183d74bd225f611bf88f87abd230be5075c94f84189d769186f297244168a17df07069f242b5233b9f052d8356c1c560f2b059d87dec624d7c919e1b91d02b9231fff298896c44e1226860aa48c31e482c1649184c88364418221fe10fb0823846e017091a06090f04fe221fdd1a735fc46c082226707068287cb301771186f2831e41d4a7061065495d82b6230de505a292184718e6a10a988c7fd4da2163119e1b8f55c9a217d11921c91844ea216d11843a9ef829a235a1104af5d44610020b7116b9881cc19020cd30569828c41e260c9305e9838cc1b960a3319df82824480e0ccd05f08c41a8c230aa91bef89d7ab4230d0d06ef5a8461bca1fff0ff187f94182a3c3716188b0a467fa0dcb05e587f2c1e260c9304c98354c19a60d3305d98352c540e0c7306d9829c418e242e1052c8c02c43160dbd1f4c5ef8641ae2ab91d4792f86669e0de4b9f0c7ffc19bd53e186f282454a3c143e18bb882f9418d60d6b068482b944a0d55e185f282e545dfa3cc0bcf0c2f943ffe0e370689832dae3c30c751939547861bca1fe5060a95b82fdc30de50ff2830547c3d4ee19e4982ff2edc30875106b55b86586233fd16148372c17963d0307898324c17660c732170c2004165a78e1077482ba41e32333d064087fb4486578e184008c37c113217e110f85c38610ea6f60a870c88fc11c226a4a070c2cec11f63722afb0c7ed441ad6f6184068eedc4c3e3c2eabb0c37943fca2c3119fe8372c2f961fcb1efc826641e260e9304c98ccf417660d7304b9836cc44b22e230bdc5e58617ca099505ca889947c0171618bb882f941d8a3878a0b0c2cb41a46646104018280c1c060cad3530599863ffe2d7315598b4cc15b96a61851f8383411a20a7105698324c16e61ff3078585de411ea09a9066a591863ffe7501383092184d0c30e0d061f5218610ea4700b830c2f94d4420d95044a83a541d720db933d087ed418ea2866b3d0c30041e5a76213a909e6848d42095506aa8397c1bee0c8f28c08f3243fea0c0d0617828d4aa02091ebcd0c2dc41bca0f5d0fee8313c161e32031fb383a941952200319fe83a4c2eca1fd315bf51a861e5a0b23265099c84197a0aff050782e3c799266210ffa83034468d4ca1879682c8c12060d030581823b42ffe0d0f04278288c7992662106bd82abc181a0e2b075f82bac13363426b390d6c846fe26621058756c86e64266212590c897c19ed73218ffa83834181a2a9f0bef8377c14de6980a690c7dec1c457521860083cb41a520f29065b82a5c1d2e1fdd1e64998842f2e1ff506068ae241d0a38b907115d88617ee462104af598864bf2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb904a3831d414de0b67043b82f94104a17f7301c83a3a85731fdf06f2922e4168a0a3f3c288f17c3f6a0be52a04836e41d724b20a45cc251c18ea0a3f2dac9102416ce4939043b5bce617ca0b2d06919d564b4720c6d04018300c14060e0306518309c1c2e0cad06d682afc18ea61393c9c85ddc17724409349c5e4e61bca0b4533305a4e62eee4939843a8ea3c55723d4eb09cc379417ca0e390bf282054142a0cb916b985ddc40e6082513d9568e6165a5dd90fd68271c17ce08ad04d683cfcf7b20c7506f282f94bfb20977041282ee4807208b9059c8303c1b1e6039adc48e8028073087533f48dcbabfb30de50fff832e4168a2d73169982b745afd7bd986f28245448722d7310398334c1e260bd3070588fcabbb30de505f2831d4c6b25ad90fc38319c83b20bb705dc98764122a0d15129f5876664e66ed8a0ecc379419720b45129f5bb661bca0be505db820947fee09f7045c94382b5b30de51eab98b64142a0b4532e858b6648726550a16cc2dc41bca0b192a489f44491b21f7106668901c1c5a0f1506268219291b30b7106f28348c14120a4d06a89f164119a0aa30fd283c54151217612b648cf1ab6b30be506dc9efc4e5d17359844882c448b316359870f9f2441bca0a15048a821d4529d755986c385e9c175e08ef06f79256418ea5e58a4acc379417ca1f850412836dc197251a8af2cc379417ca5a5906db832e4f4920db91b638f912b4b30de505f282c6417725859340c822e4d2a17c599eab838b41d160d8b078983a4c16260bd32b005e16610ea4698ac2cc3794188a094537685c1661aa20870a82cc20041b820db1057a8320410821774a7ccc34441e220b2d06918f10c16260893054983c4c19260e93061983a2c12661fd30be59166410060c030501978628b330b7106f28348c58626e99071683334119a0a09055183544f2016e99ab4c82dc29d330eeb1f348c8daad330a4d1d028e1ea8d33080105969646418aa0a55072a87e1c18ce0c9f0bcf82eb41c3e0c0d060f82dc41bca0be507a68cadc18ea0ba105db82094177234431ffb827dcfa320f13061983a2c677e092d1634828243fca0bcb0418830441926093317445f4661a461fff07058222c1e960db5105083bd4142221b8ac8cc2cb41a466fe904018300c14060abf06069786616e23c4305898224c15260f13064983a4c16160c8b0fe98faec141222bb051f5086616e20de5050485d94620d4c198400828b46562083105a4821c413822256b40cc2f941b0e17a706db83bdc104a0c751a218ffdadfd35de9128f95fa2efd370891e2155fa6788667e985898224c1526708907898324c1d260f3f07458242c3fa623f2aef4c2e8478860b13054983c4c1d260e8b0fe985f2c18ea41e90ffa934443fbe2196a0f4c2f94add217a706db8209417724ae8ab74c2f94f5d20825043b5eba617ca2fa305dc821da95d30d872bb45cba653120be4a974c5dc417ca0b23067a83434ad520a25079282a941d0e0d8706d385e9c10ae0baf05b7823bc1bde0ba322b49d5a417420db705dc95da618ea6769879698a2461c64469042c82dec3ef63d29049583cac19d60d5b2b18832741a69756985f28209417420db6a2b4c379417ca0f2d2c3483094b8d20e39059c832e41172088f06db83bdc74023d290775827ac1c460e2b049583d0c16760e1b05f6821f418d20ad8ae34dd1a41dee7a493e845d1a617ca0db9063a8aa4a88d37cf11f348d98ab0d30be526d4836dc104a0bb92dd49eea4a75232c7071582cec89120b2b0fb58216c43a17ba9be8483bdab7530de539d4822e41ded73a9bb5494ea614ea7cf131448c38c1c560b3b1658536a61bca0b1905a2832e417ca7a4906dc946a4ed520a751e63546a61bca0be504e285f14105e094f2ae499182ed532e451f2255aa617ca62c9058c9b7241c720db9075c821d4895217a10bfd8301c130e1f8704638271c184e70490683512a610020b7106f29c004174253293c9487e8410c20c610700827c4160e0d9105a28314c1e260f5304398da0412626981154454ca610020b7106f285e443f220ca705a285ec41da60e9307298ee92f2536629076b8347c131e1ff7063a8817c67b60e8b05c583c4c13260b1304a98d49acc530de5059682d145b3e7229049b90f22e45308010596930a410aa0e550bcf966046c7d4c29859687ffca7920cad06d687e3c121e289f063a8817c6a4e0a5307298967c19260e930508831e416660ed306598392c5ed20a71056e89eec6df153c9863a8817c78bd43c9b4c08aeeafb930a4b161b8392adb930be52aa485f148b9155c98ff2830547d2d45c9863a82c8c79362ff1069a82cec476e0ad5071583a8c16860a7b06bd8310c184556c99fcb8dc62cd930de50ff28305458622c291693820ac42626388b164c2f94ee9278c9074a82ee419fa2d1f1f908229c1c0e3b9ebc64c2f94da9275490453831d4793671e11dcf5032616160f0b07898324c13162476bba4c2f94c6920e9505dc8b47c114e0e07063a8bfc460023b9eb1a4c2f94da9259493aa48229ada930be507039d526104a5549863a8a66aca9370891e218f0dcf6015949863a93b82d2936a4904af525261bca0f3906f28348c1d4a60490654941243ef20b65052c82a8c10c6313abd24de1441ded5a49879c9e142d4930edf292452926125a0c4d1ca05492617ca7d89071c836e417721fef06ab83d7c3f5e0d5f06238399c15be1fb705fb9c12617427850a824cd6241bc9604986f283914740d7f89bdc48f10abf130c6b0535838ac16560eeb0695822ec59617b89843a9c222b7130eeb06f5838ac16560b3b1cd858e2676fe0800a1c4cc86452497d8986af821d415be0e0d05af8291c1cce6e89062383d7ca3121fef0fd798222a3131faf384487fbc3f6e0d571b445ba2612ce0e6707af8311c3f5e708904379ca243fde0d571e215ca263fde0d57193f58a261dd60deb05f5838ac16560f2b059d821ec3ef630baa244c37ac2ef63661042c8d71c1e597089854989f6c776d60898400837943f6e) (ReplayFast.packedGroup 6 0x8d6b9aac37ac17d60b2b0795934841646087b057d82ff4582617fcb2aac37941b9260413af256556b72a6955863a82d5a92ab08752df25c5561bca09c9070682d5c3fba0d0d362a82e64112e0b4506f282f9417420cb91e1b9ce546e7e5491054b8365c18ca0e7d20205b15616460eeb04f5837ac17d60e2b049582cac1e5608fb073d821ec3ef609231af48365c18860d630bfe87ed4e11221b71e219c852b72b33613af25ae5617ca0ab91fe35ce56b4920de4a9cac2f943ffe0c3f070690c541c720e953b4a83d74f32a0ba117245e6561bca51950fda9cf94168a5414a8cac3794436e7089354a82d146fb22be915035da561bca7c9538448f10cd52a0b451e2f5aa5617ca1fff05bb826e41c1e7d0939f05f2563ffe1fb52b8a8337c3ffe6c15065f9125678860d11078882c4c11260a9307898324c1d260c330745824cc3fa617cb22cc55c561bca1fff39f282d14786e24391ebe8337cd82a5815065f50c5617ca1fff248a87e14104a17c505bb8273c1bca0ba11e1b832e4a92149158fff9085416ee2e49043a837943ffe21b738448f10ce42a09cf22848b764197e2073050a92f92e42b0de504688251414e1421586f282d1417427c90b60acb47c773e30011df8550561bca0ba1065c8f0dc5afd581596b995d1419a60ad3076983c4c19260e9305e9838cc15e60dcb051982ccc19e60df3216c56f96e11231e925f2d0b94529d73e585f287ffc16ee09b907079b82419bd6de5859d88424604175e5860082f941e5a0d1324b287e5412aa0d550bc38219c1cae0daf0bd783c7c113e0e9f04cf8217c18be08753172838e41b720bb906fb9c1242f6d62e5939f9b39285cb0de5048a83454cd916ce585f291d942f6e083d04129e39289cb08b91e175e396d1ca57b1040f5a3963fea6765040f96594123e0a1f10db83794788636111039828544fdd6765b8448287a8ecb6965040f9cd943fea0d0d2ab25cd96146a095b0595821ec2ffa0de5065c9c1241cfa0df6aab2c287c123e708910db95d12b2cb0d0d2bd85a5963fba081ea4b2c2f941e5a0b232a5282bb41c7a08bd065e83af41d8e0dc706f385f9c3fae1f6f054f836fc11fe0d6d06d1981941d2a0a95041285f141aee0de5046f87f741dfa1fbb04958c3fc141e0f39382458196ff4a1fdd046f5fe96eb4a1ff5043a8237c1bca0be50686822fc107e6c4538448f10cae8a207306bb82854128a0bb91d929f424141d75a585f2926941c720db905dc8283ce0920d76a4d2c3bf42f761fbb043d838ac12560b2b0515839ec1bd6095b0bbd8248c11be0875041f831d4773e0e0d3844824d4188608bf10db8e18cae8a0d76aa52da5243fba6fc5054683d1c198e0ce707738275c1ade0b1f05df829fc1cfe74253392831d4e649672585f2838e41b720bb904079c1241ced73258bef83834ca4a0ba11e21839dce1127fc527cc83434167d652597db83794b84a0b191a219ff141a1a0b3f371282854e1c23ff704075b89648722d7310398a1dc19a60ad307898324c17a60e3306e5828cc7fee735929988203ab84b0de5073b82d148e81742586f282f943f0a082504e285f141cee0d2f0667832e4174255c92a485ff1617ca082533b45bf161e5a0b232da287ff412060d0304138289c142e0917069b827bc3f3e0c7f0fbf82db481820c75043a82f94d98a0c2306bd82dec2ef61f7b0715824ac16560f2b0515833ac10f60beb06ad838fce11221b71e218d844f98a1f77041282ee410b23e452b185f3161bca0cb925f05b31617ca0d0d075f838fcd88a70892ba287ddc104a0bb90511835ec3ef63c43071583cac40e60a2b05f58a9daae8b0de505a28da2440e57b45850a8c6fab68b080105b894ba48b0a0f0105c885e443f220df105f885fc42ff60da704f38305c140208f10bb394514101a0d66a8a2c31d4908a08753d228334c1da60f1307498372c1b162c3113c25e9161bca0be5043882d14188a0945079383a9c154e0bb918d95b1161a460cd3076983c4c1d260dcb06c58b0c494920d2ca422c379417ca1f850412827142f8a0f27075382a9c10e20cd3056983b4c1e260c93074983acc1b9608530bd982dcc1ca60df316189252417420cb9043a8d2aa8b0b080105b882f94ce0a17a10fd0821843fe2080905fd83a1c158e1fc706a383034d10a0a07041282ee418ea0e472a42821d41d220c5304a983c4c13260dcb05c58a71aa90b0de5045c82ce4120e603905835a21617420de5065c8324418a6095307898264c1b960b8b1618821d44f096705a2028231c15ce0ed705b78347c1a7e0c0d3e829d412860b3ac91e215f4167886087505898c50467b57505843a820041bca0be519ed83a2c1b160b8b078983a4c13260b1307698254c68ae092f04e29881414ee0b450638829c414620c81062088c641b21620585f282ee4d80a28cb05ef5b0161bca0a15063a8f0bc411e1ff6a202c2dc41a4662f9051283894164a098705d387e5c135e0e6f10448379417ca7001041282ee418ea3273274c8ffdc10b21f99057b822a418de08b907a6821d483f23c43058983c4c17660e8b07ac82d64145a09bd05b08f0ea83f35af91e178264416260a11078983c3c19a617e91a2b87f3ab5f30de504a98ad2c13260915115458be610020b2d22dc8220418520a2907148301c164e08570beb824dc1d5a17ad066b9c9e417420be5078b8209417720c0d2bbc5dde612fa0bfcabbcc37943ffe0c7519398ffdc192e0f4d043a83d5c117232b73cbc89f7c48ee1fe3060a83c4c17660d4b1ddd5e5e616e20de50fff83a2c13160f1306498302c1c160f4b051982cd4677e0a090608820c42f6a2fff210c823941af9727985f29a1e41e2e082505dc83794181a0c7519398ffdc192e08b9043a91024711d687986f282d14181a0b7106f29d00419720f330459832cc15660f13064983a4c13260bd306e585ecc169608cb0615837cc1b1609d31618831c459060a7113828e5ea8b73785904d8946e43fea0c0d04b796602a3730911379c8307c1bca42b9071c822e41672))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78753c0693a641e1e37290fcc828441e2a08e92a9a85f62a9db0de535369e5b47c0208b91ffb82bda91db0b7105f28348c3f8a472d0712824941a4a0b2523d6947341bca0be50591911b41c9e6a6d1f009e5b411720b39057b83c3c1cfa37c92fc485df43efa342521c45e5b61bca0b2d0fff83c54474a09f306f983a0c19260e9305b98392c15960d790be18208c143a0d9d076e5a9b61bca08fb2dc6838ac1e1e0eeb059c821641e2a23a50454827cc1d0620d8a236d61b4f0db6bb51f00561b61bca1faf063a948347d663ff73c0682ff41e1e372904be828441e2a5535041c51eb61802177106f283cb416460d4505228393c3f9e5cad36ba9f2d460f20eeb06f5838ac16560a2b0635836ec11f6087b16ff8f304e2c23541063a939d4196232fb345a827441da20bf5076182b0c2f020d0921f082fb43f460e111a44572b61802177105f282f34187a2887059d822ec15760e2b0595832ac2f560eeb0bcd87f6c14d60afb04558f304e2c23e0133e651cb610020b7106f2987343f4208612296828541d220c5304a983c4c13260dcb05c58c71c1c8d452dad16837941eba0c47063a957848eea683506a38f8041e9a5b8d049682c1c17160b3904c98254c1d215a2d86f29e0b41d2208b9059c8241c160e742d1f008311c187a308eba16c2becb71a0b2b045d8a21af05b0c5307298254c1e260e9304c98372c9399402d840082dc42f221f9105f885fc413ce5dccb3e6c2234196232fb04e883b442f020d09060c82b941b320cf90bca577361bca08c504388334c1da60f1307498372c1b1631c706b35273615960b8b37ba54736187a1faeb0e6c3794959a085705d7823bc1bde6b7504099eb34141a0a6ebd66c3794118a76f5053752b361bca78cd04eb82c7c177e0a7f253a8204c899a0de504629dbd42fbd44cd850685f7af19b080106f282cb48c9a0855062a829541caa0c9f0bcf82ab4175a537506e18204c3fde0c3d16f482f94ba9a0dc506a78307c1d0608d13726575361bca08c5060f87ffc18ea520d3ee48fb641dba0e8b369a83c4c1a9e4e4d1f108b7fc7d667778b726d032411e94e4d869183c8c77be0ecd1ef051936d49a22cb3af28dfc2d49b0de5297a9213410261fe5060a824541a2a6a7531ba8b49c58522c31041582e4c10663c4331c452136fb1a6a7531ba9d79473b63669049f8fb641d160f1305e98379478867b4531c456e3611f60afb071582cac1dd60d2b045d9ae52fb1b0b2d06e198a342fae0ead0bd68355c4ea20c75290683794118a0f5705f287ffcfb923ed9076e83a2c1b166d35078983a4c132e0dcb056583714607e2dff18d982e5ac51b0b2d06919a434127a0d3d079e822b4135a0f5f061e831d41bca08c50fef82dc417ca7d0d074182b3c1b8a78753c068303c1b1e372905088f5dc525e7b751e2183a441d9a0a9304708c6eafa1b1fff328682c4c1e260a4b06658c8faca1b1fff1e218a0dc5a66323eb486c2f94b81a1f8506e29dbd46cd23c43166c8c6fc1a5a0b71123b83c4c3f260cd305388222449620b5107a7548361a560b2b057d8f804e3c15c0d86f29d034118a580cba06c30f4510e40f5109c822eaf01b69b5213a560361bca76f53efa903d47c0208fb057d838ac16560eeb0695822ec10b21f99133b8b2c4d72a33d305a782fdc6e520a8f257a828bafbeb0c7505b88379473b636691e218f17c637e08b9123b834b41e261f930669829c4111224b105a883d3cf0ea17f6bb7aceedc436e3c431bec890e4656e2b71069652bd61d4a2857238054bd61bca0b2d0691829b410060c030656836b4b4ea0dc304098bac41e260b1306f282314788628371942503d615be0d571e2b8c9fadeeb6cd5041153dd619962c37056555dd6199623e91e5751dd6161a4534bdbac24b47b0236f0b5badd7942fdd4b75baf28345ae6eb1fff38ba54dd6ebca0a5eb1bac7ffc10520a373af2822dadaeb17ab0435838ac1e560b3b05f592cd2f2eb0b2d04ce82e741769497587528da3ae2eb0c5706779d79417dd4175860087ffc170251350be3539d61bca0d4505228393c9d6a1fcebd3add79412fd5a75baf282ffad4eb75e5067f529d6ebca0d7eb93ac2f94ebca0bb9047b509d6cb6a0eeb06f5838ac16560a2b047d821ec5bfe2b80bc3ac7ea489695875860082f941e5a1fff0494834a416520a57061b838dc1e6e1f6d056b832dcf3c20897041291352d76b0afb19608b7fae76b3c79069154ed61a461fd3041983a4c17267a35172395f5410563478b2dac3cb410b21f9907348ffa2d36b0c01059d82aec1c560cab0775822ac3f326d09042c53ad6179a3079259a8f1241dd60beb071583cac14560c6b061d8f304111a7160be5ac30043f320859325a8306414d22800b25adcdc41e5944b59d23821645bfe5b88b45ac30042ee20be5183c8f1241ce20ed104e892cd41dd60e2b0515831ac2f020d09060c82b9459f94b3587968d984c6e20858b19ac320c1e060e8b07898d11ada6b0e8311de8fb62ea6b331906c5554d644860ef2b29add79415fd4535b6f29a4d475027960b49acfba4dbca3a811984544d6ebca0926b09acc7a4703d4135baf285ffafc6b0de50ff283054122a0d1516148235c6d122326bd1ac212cf0695a35985c92552d46b6b5506f2528d63ffe6c35066f548d63ffe4ed505e3508d61bca0cb918f48dc7ad86b75e504ef530d61d160d8b078983a4c3f16783585658f32c3f856835840082dc41bca0d01058087e8410c20cf1276a8204c10ea7bd4abeac2cb4109622df17235ef56fdaa0a07266a8314c14a6095307898324c13260dcb0bd982a2c17160d2d06238c9cc9d323ff704839521410b208a918e388bc412997ed586f283d14ddab76d506f253b56ebca0e26bb6ac32e41d220c5307298254c1e260e9304c987e2c1b960acb172382e2c79966cd599ff87f0a99ab548507485d3561b86595532aa9e35289ab7155046b5e35618020de5079696e541052092906948201c1a4e0c5704ab8375c106e0b3706e49cd541732089735aac32e492aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeef04f79708c1b92087505f2883e48f7a09b705dc92074158a0dc50fe78393c1d0608d1348e90c1443755c23adca82fbad8470b71069187ffcc6860a8d0746826341b1a0b4704638239c15ce0ed706eb82dbc1a3e0f1f04df836fc2f7e087f063f9c70c8d860de505f2837241c5a0e8b04c58362c1e260c93074982c4c3f160f0b065982b2ce6865ac306e28233ae3870de52e6191b0c1b920e2d04c58362c19260e93078582b2cb58546c386f283724f4e95ac386f282cb41a8a0e830be182dd410460c1d26be5730e119e0de506e49e9d41c5a0dc307458362c1e260e93058987e2c19660acb2fa1831d41abd5f4385f2821d4e6860bb906af83794ad7a0c3d052295ef4f96a092eb9a1c29dc46326134b1a1c37943ffe6f030fc2828541c2a5783077f827fc178e17c70ff38205c146e0e3705778367c173e1fbf05bf85dfc41f20dff232182d1416ed464386f287ffc188a094504578273c54920be50fff9cf84b0860d95055c94e542f1e0d0d112f9de0c197d58438fff9f2d41dd60e2b047d8fc1ca72a0d0d065f9de0c10ea4be4bbc1d1254efd15783879696e0c1bda20f9209a56e0e1bca0be53d4199a0cf3060e3d05638271c13ce0be7074f833fc1e8a097705dc951f2f3076983068b9c60ad3077183060b9ac0ae30720f905ff905d4c6ea5afd057f8297c1cbe0b1724aa99bf2cd070de50462832daf5070c0105f283cb41b860d1331ba96bf4ebca092905948349c12ae0837059b82d5c3fba087538449c20c788636eeb841c2f9417720db9044b82a5c63d27394b781c37941b921fff25818349c3fce0c1725ba9ac0e10ea402ca581c2dc43ffe697d308187f1c166e0eff2d3a8ca1419960acb078983a4c17a60d8b043a834b4125a0a4d13705840e10020be5059687ffcf8060c29051487fec2fae1fd7051b98dd41b866203078b82ee4acf96203858c821d4f2b97c038fff9abf482ea5afd3c018367c16fe087532a45e00e18020f2d20fe824a41a520a5704ab82f5c106e0c37065b9e784d2aa6a3506f282f941646089705dc820f4104a0b990775837ac1c560b2b047d821ec17fa17fd073e831f4152e1fa30fbe83a5c12720b573fc490dc283fb6a75329a9d794a6ea53bd072f968d4cdfb0875237edc9d4c39a08f6ad7ec201ca4696afd85f282cb43ffe0dc3307e87eb41c7a0ac704e382f9c106e08ef074f82efc16fe50fd058c82ee410ea464ca87ec21d4880160fd843a87ffc8efa0b8704ab82a7c1b3e1fef2b5e9f8028efb0be50fff975f4edea0ec705e38281c17726e9d061e8311abafb0b193080991f29afb0b2d07458362c1e260e930fc582b2ce201697d879687ffc1bda1ffd0413834dc3f3e1f7f04ff904d410ea76f4ab3ec3794f0fa0f5d13a8832e419320f33065982acc1e260e9304c98372c1b160ecb043a9bdd2a8fb087530e6591f647be53b52c3e5e1f610ea50bcac3ecda246b7a37d9066983c4c3f160dcb1e659ced47b7a24bca7dec21d4fb7977bd843a97af2af7b0eeb173493a628f7b0de5065c890244d362a2b11f483bcaa77b75e5058b58ef61e5a0ded209a5f6f61bca0be528de8371c8b7a0bb9375e8381a8b7b0de50462904f4148e0c3d20ae8381aa37b0de5275e82314edea083eaf5ec3794dd7b0f4520ae53af641f27abd315e55af617ca0bb9061e904f2f57b0be520ae8229c1772413d061e8259ac57b0be53a5e838e417720eb91e2b8917ae97b413d24ee83d7482ba4f75041187f0c10ee63351f6c542f618020f2d374e904f41052092906948349c14ae095706eb82f5c967a6955399e52cf6d46a0896b99ec3794164617990775837ac1c560b2b047d821ec6cd23e010bfe82ff41cfa0c7d054b87e8c3efa403d074b504f618020f2d2fee87e5412aa0d5504338395c2f5e0f1f044f837941646273f040f838d414b6095b071582cac11f6087b1f0085ff417fa3e45063e837dc6cd21fa30fbe8323c807b09391e218897abfbb47dd0bfd8301c3f0e08c73b7a8251a8fbb53dd05c882c9c18ce0ae73b7a82d9aa7bb75dd06d38215c175e0b6f20ae987341b6d75ddb8ee82a3419ce09d7058f9277482ba0e76a4eec2c64959971ddb5ae9bb741abe1fef3eae82c6483396edd85f29e37416327e9d20ce8239c1dae33db046783a2c17160dc507898264c162609533c3683794a41a3ff70ffb8f10c89c978dd85b88348ca6ba4d5d04c682e341dae0a7719ed83a2c986a0f13070587e2c79965b5d1fde8baf2b6bb7f9d05965ad76df3a525d26ae94d763f4e0bb7360083792fabb0e6706ab905743f6d4d5dbcae99574a2020f26b2aed0574edea0876bcaec2004165a0c29051483c5c17423dd73a00505761bca0cb92bba908d416260a9306c983c4c1d260b93074585f2c18963ccb37ba5497616e20b2d069182634171a0ed7068f829dc67b64c3507458362c1e260e93070587e2c5c8e0a8307369fe7610ba1f9d04da5be7616e20b193f4e9067411ce0ed707788cf6c1d16098b06c582e2c1e260c9307498264c1626085307698254c10020de51e218f26418e20a71045c82d4419c220d0a0ced00b4f1997e9d8fd38347c95996e9d840082dc417ca0901068082c042f421fa104308298410120bfb040383a1c2f0e0f470700833c4ddaa0a07240e837141e0e0de505f282f34163248ed06239207418ea099505628321c8c3a0e91040a822e41672090715498f91410f60b2b041d8391c1d0608d10646833d4d23a0f1306e59f874638e75351b835a47619a60d730665821c416f20a050be15f87610160e0b07a59e5d417aa59010566836d28c3b0c5305298394c12a60f13064983a4c13260dcb054582b2c1716092d069691074189a0e46a20ec348c1546094d067189d3a903b080105b8947b4c39a1fa104308311c187a0c752cf69a0d47c020de5047d82becb71a0e2b059582c1c1dd60d2b045d82ce410b21f99165883a4467a6090724ba8321ab3db0f073c369a0d418ea0c46a8f6c2dc41bca0d230712824941a4a0b250fd7830f418ea520d2a768393c5bfe) (ReplayFast.packedGroup 4 0x11d8c121a636307ab98d8c183e6363063798d8c3fbe6363051f98d8c17be336131b199d8c1c8e6ae333719db8cc6c63be8bb71d8d8c14de4ae2b371c7ffc14ae0bd73e71838dad5c76363071f52b8e1bca476306e18204caec64fbcbe71c300417ca0f2d23b1824a41a520c37079b82434e1c60bb92fb18225ae1c74b3d05ab831d4187a0875399e57d8e1bca4763040982434ef795763b1b18287acec7636306b351d8e3ffe6363061f94d8cc6c65b95049f54d8e11ae636387068379417ca1fff3d9182f8c2fc61fe3040987f94182a0915068a82c5482ea63752d7e9cdd4ef460d27052b8255c1bae0bd7041b830dc1c6e0b37079b832dc58522c3106e582f2c1e260c93066982c2c1d160933384192cf4df460825041e820b4185a74d505ab8343415ae77833e2c5be8efc6a5f232c3a5de8e3ffe67233dd19a9d416fd7ba3843a91a8cc77a4b753af29e9d494ea53bd2d3a94dd4e1120e5f19fe8b49c586246fd06e583c4c946a41a305f2836e463d2311ea0d1c200418ea31e93f70836441eba099910658ef2a8d471fff077f827fc3fce081705778367c173e17bf0fdf837fce1122c3110db94e541b960bcb07898324c16160e8b0499928d43ffe0d0d065f97c8e7aae4c190fe694164e0b23906b391c7ffcca6a177ebd91c2dc41bca0d230fff9b08c18120a250712824941a4a0a8704c38269c174e1f97062b826bc1b5e0d6f0bb787dbc19de)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106)) (b8 : f 8 = true) (b12 : f 12 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = false) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 72, 76, 79, 97, 136, 205, 206, 212] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 136 ||| 2 ^ 205 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h72, h76, h79, h97, h136, h205, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed32Bank.L0Data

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
theorem Packed32Bank.L0Proof : Packed32Bank.R0.H1 := by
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
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b38 b39 b48 b68 b102 b103 b106


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3ae83ffa0ffd03fe0dfe82ff603fc1dfd06fe817f067f413fb807f07bf41dfa06fc1afd057ec05f839fa0cfd027e0c7ef047e007e87df41ef81aea0575865d025d402ea1e740e75c0ce834ea0a75013a0e3a831d604741875043a801d07ed7c1f680efa07b50dda05da86df603b41db506da816d066d704da00da87ad41d680d6a1ab582ad00ad4396a0cb404b5e18b408b5005a87cd03cd40e6b0d9a059a82df406683a6b834d014d4326a093401350f1ac1c680c6a1a35051a011afc3868186a0435041a001a87f560fd407d50dea82f500f543bab80df037540baa19d409d500eac3af83daa0ed5036a0d6af056a016a8735419a809aa18d58235003543eaa0f540755c36a816aa03550eaa06aa86556095401550f2a8395035f7c0ca834aa0a55012a0e2a8315604540855002a87e5015f707ca03ca865f43728172a0395836506654132a01941e95e097c0e9500be81a506a54152b0f3e014a872541cf8192b862502254012a1f140f15038ac0cf8362a0b15018a0e8afe0d1405150d3e864502454022b0f0a070a818543428142a0215c3828182a0415040a000a87f960fe407e50df282f900f978779037940bca19e409e500f2c3dc81dca06e50d720572e02e41ce5067281390639411cb00720fb283d940ec836cbe0b6403650eb283590159432cb04b200b28799414f81ccb81990699414ca027c1c7d063ec08f830fa087d003e0fdef07de03de86ef41778077a1dbd836f016f4337a09bc01bdc3d781d7a06bd01320e3283196046418650432801907e97e0fa407a50dd282e900e943b4b06d202d2866941348034b87a903a940d4a1aa40aa50152c3948194a04a50c520452f0d5e005282af43e48057a0f25872f01c94364a0cbc0b25c0648097a18bd045e0e9283496052419250492804907897c1c480c4a1a2505120112870960c2404250412802f000970fe207e281f143788178a03c58771037140b8a19c409c5e01c41f3d076283cf06b14158b01620e62833140e78098b863102314367a0b3c00c50fa2c06781e8a1d3d03a20da2ff05a201a2875141a781a8a05458651025140a7a01441e450722e06441a450522809107114188b0c9e02228211400883f0bc1f080f0a1b85049e05c280e161d840d8502c286610261700c20f4283a140d08350a0a8580a107214190a04841885f0442004287c1402783c7a0e3d83c101c14360a0b040305c0c78347a0a3d0e82068281416190409050082878103817808f01814340a0a0402050e02c3878180a040504020002e1ff80ff903fc830f06fe417f3021e041e817e433f013f3f001e00fc87be43fb81df20fdd81be06be40fba0af81bdd017ce1cf80cf9027c82f700f7431f30eee047c803e43ef01bbbc1ef00ef21b7902ee05bc80de619dc09dd00ee875e07b7706bc02bc865e412f002f20e79819e03b7434f206dc1addf056e013c871e418f030f2087980b7001e43f721cdc0fb9c0f7037720bb901dc0edc836e60cdc04dd0c6e8237016e7866e00374137201b81f5d07aec3d700eba1b5d075c035ce0b5c1ab9055c80d707574397306ae065c812e431701173f802e015743e72195c0f3904aec02b80e721b39059c019c874e70f2e069c814e41cb832720939804e078e41c7206381a39e0a3802390e1c830e010e41073032e0d2e8297404b8007387f603f640fb21c5c1bd905ecc07b018ba1dd906ec02ecf811706b6410ba0ad802d90e6cc19b009b218d9002e046ce00d81f9d07ce81e706e743eb307ac03ac86d64173816b3c06b03ab20d5902ac0cac8256601581e59072c819606967052c012c87164073818b204598767021641b3a0058059df87e603e64333a07981b9904cec0338173203990ecc06cce1e9c05990ccc826603a740333034e0d4e87a641538053bc3938193a0e99024e034c86a660a980299064c812606267044c004c87c641e300e32189d82270027436320b180319f0f8e0e8c83c741a300a321919824601c7402321e180e19c36380c321a19058e018e874760d1c051d0c8e82860247780860047438321e1c0c19070ec0830103200190ff4030ee1a1c0a1d0df482fa00fa43bd306f4010e870740bd033d3fe09e801e90f7483ba01ba435d305740174873a419d009d218e9c1838083a081d000e047487fb60fec07ed007487da03da781da06da437da0bec03ed05b4c06d03ad20d6902b40cb4e09681ded00b4879a037b41cd303340d34829a404d018d3e04680869003487ea03ea40f5302f60cf686ea4175013db807b07bb407521da80eed06d4c0b50335209a900d40376f0d760f5483aa40d5035520aa982bb00aa4395202ec1cedc1950095218a90454005487ca60f2807290d9482ca00ca7e1d280d290676813b014a431db04760c94824a402503c520e29c0c50345200ed01140614810a6082800290fe483f201f2786f202f2407920dc805c90ce4c139003921ec907640364e1f6c0ac901648732033241edb02640c6481db43e900e93e1b481b6d05a480d2075241a9302a40ca482db4129002938792039240c921a480a490124c06d83ada1c4906240224f0424002487e241f100f121b89835b02e240712056c0589c32d8131201890f4404b6805b61e6c0e6d0744819b01a27f0d440d3682a2414d804da1c6d831b011b430da1c88086d0036e0c8804890c44822207eb41f5b03d60dd682eb407583e13c1e103b5a1b0905840184836b61d080d0902848642016b704840cd6804243c101c1209ad806b07ab40c121a080a09f01040756870240d5818121aad82ab01024055a08080009c3fe01fe21cad0656025681fc61bf018ad05f880fc077c7822b017c433e209f001f10f78c1de00de21af105780178e1cf00cf10056813c07cb431e30796039686cb411e001e3f05960fb880cb41ee00ee21b7182dc00dc43ae20d700571c3a5832e2097106960296805c61e700e710c96819c024b7804b069c43c5a0a7002710e38c18e008e2187104380716e062c1a2d0038828b07ec4045b07d803d886ec417600763e1db00db102d8870b066c4136300d80f5883ac40d60356382ac00ac439620cb004b10c58c116001621f3107980398f0d980198834c4326012621e31830b038c40c621a300a31c04603862042d04160618800b604301fcd0418800c07f47f83f401f441f9a07cc1bcd06e8c1798079a1dcd02e806e68674704e800e887b440b981da206d186b40673415a202d01cd1e0cd004d10c688273003443ea307a803a8807343d9836a382d400d443aa20d500ecd02a8c32a012a201510f280728f819401b34359a1a500acd0528c0598399a025106660e28e0c5004cd0c6682330033408a30fa607a68214400a03f23c1f200e9a07910dc80da682e4603900b4d01a687530764706c806a6816440a9833220991806407a44329a0e900691f86a402a4405220c90049104a6c02983c9a0e4d0c480448e00901f110326869302934049b0788038886c4416200623c3a20389a0c4d02260426834460510191104888044078470708030880134142004221c11830401044102200101fe1f07f00fc683e340fc037c20be180f8077841bc205e019e1c13c003c21ee103c6077081b861ae00ae10e7083380138786e302e3411c200e01f6107b0c07180ec21b6105b001b0e1d6005610cb087630258402c30f3006c6839840cc00b1bf869802984331a02601c610230c131830c2018d0f46074681a370d4604308018415183f420fa181e802e8407421da0028de19a009a100d087a803a840d430d500550872341918091b80a806234111a0720008d0d90c164006421d2106900290f87c303c340e1a1b0c0b0d0186c3a181a1a0a2102860110e1c200c210210864302434021b0f060706818343418141bc07803b82020d06e00e068170619c009c100e087b003b0703600d6080b041818081a04c1863002034118200c01f41f83d001d0436820b40000d01a0c3a803fea05410ca004a0e01401e410720819003fd4348301200e208310408800febc3f00370203810ec006c081606198009810dfa82fd07a0701fa0740877d40d0035020df5817d02a0405021c8019f5f06400240827d403e83dea088187c003bd41e021b000b01c06000dea1d010d7a057a8340602f41cf5067a814006407813d02404020218f41e010700c11e834020a0101000e00e00f41f7507ba830001dd436eb020005ba80dd410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010ad88799412ca08a3059c855f43d1e084911748258c67d2094104d585eac2b561fab0e7582fac2d621eb1061887e4459c216f099f4c56c448820a55041a82f6c2fb6083b0ad582eac18d615eb0a9d87bac3e6a16b10466830c42de122e98f9182f8c142216b504458322c3b2617930aa5874ac72c21d2c9bb4c89a472d127698600856c43af6177b0ad587eac135615eb0b758a72272d30c0105da823f43af6177b0ad587eac13561fdb04a0829541069226984b285cb4114621a9059c822e416fa0abd045e8258c3eda16c30faa87f5417b6083b0ad5831ac2a361e7b0f75821742d621e3105b4486a62e5a0bb5045e85bf43eda177b0faa87eac3fb61fd49e54c764c2a552ca984518584c1226090c9c54c294c125528a98eba874b441530b8b0bc98752a5e531665044a4dca6180215b10fa885d446de133298b968a62411453d298600856c417f61ffb0603856ac3f56166b0e7585eac2fd629c89314c30042b6216fb0efd856ac2cd609ab0af5827ac539138298b9685c8c1646174304618bb243ed937c98600856c417761fbb063d856ac3f56166b0e7582fac14d629c98b5887ac412820c3118b84bb262e5a08a3060e8320c12c60bfb0ad5873ac17b616b10b0685f527193172d045182c3475123d890b7785c34111a09ef0f8f873bc77120bb50b9182c8c7f12174304618c9243eda0c1d0641820d412c60bdb1524c56ac17f53249860082eec3f760c7b0ad587eac2cd61ceb05f5829ac53e13f898b18823542d623f810fea4ee263bf62bf119c4c59ac2c6237809ec4c2594162a2a889ac4c259414ca17cd05c44a6262e460b230ba18230c5d130963064187db24d13393104b14ea26791209649544c259454e22c891e44c264c4b612c8986008ec2417761fbb063d856ac3f56166b0e7582fac14d63f709d84cbbc45a122e090a7e48c262b5615eb1ab84b42618021d7b0bbd856ac3f5609ab0af585bac7ee12e0999048d5c42bd615ab0ebd8c7c264130c010b77822343e3e2bf11cd882fec3ff60c070ad587eac2cd61ceb0bd585fac53e12bf1860085bec3bf615ab0b35826ac2bd609eb14f8cddc4128131f19a5887bf243e31de50f52855c25de322f112d84dbc62de2094105f58abc63f5617aa9978c73ac2d6122f18600885c42df61dfb0ad5859ac135615eb04f58fdc6128235711bb8c56c42d621eb105a885bc42dde0c310b86827ba6ae315b104b283124149216f098b8c2d442de121718b9685c8c164617ed0fb68230c68612a718ad882594114629b10624829243e2a16f10af582fac2fd615ab0fd5859ac3af616fb0fdd8301c5b6230b11d984b6c629fa39b112d8cc2c43e3d39b192588228a53631e6504248b2c2436308a30ebd85dec2b561fab05dd82fec13f62b309158c5d0c12c53cb1846187db2596329311a58c2ed439dd24b18591882c45163161304b14c2c6111a16ee9058c5cb42e460b230641826743ed93b318f8f8acc62e463d3105718258a7a63172d0b9182c8c2fda393185a187db2526322d11f008b0c42d621ceb0b75856ac3f560bbb1918c5dec44631efd14a085bf2586316311a18c27bc2e1a16ee9c18c7c8c3f16152b05fa8ff463d9a16a297e8c26c43cca1f230f7885d443a9e0b85058187dd43b160b8b0ec985e4c1066152b0ea5858ac2ae2082304e685e0c72c21e2c9168c259417f617fb0ffd8201c180e15ab05d587eac18d6166b0e7582c6c19b60bdb0ebd8286c3f361d5b046d876ec2af60c5b0fdd8266c2fd63c910f7e873f416260a9304c982054137a1f1f0eda830042b621e650b968dc442d621f31183082c343f2216f10e848a78417121de10b50878442d6a16190f47829f42d161577051c826743ca60c850eb98ae04105d3c9184b28d2842dfa0b1304c9820543e3e1db514b08a4446e230ad10518858c4105e09ef052185b343e1a080d0a968a1843f1529118ad885ac43e620b0d0fc88b3842de21d0914f082e243c221e8f05de8bf843b26154b0a9685b3439de168d04f74bf8613621f230419854ac2ae216a30ba6874b43a9616ef0bc982e2c16e929e184d882b342a5a154b0ea585bbc3b261793041982e2c2ae20b4d05ba4b38613621f230f7885d443a9e16ef058187dd43b160b8b0ec985e4c1066152b0ea5855c42a5a1d2d05e68e5863a9a16a294b0c30042b6237a10b7887bc460c20aa10b188268413de17d90b6687c343d1e152d1a608a1863b26154a9830c5ac43e620b0d0fc88e6826f43172d0e848a4843d1e1e110bec82f642ad21d19065e87db2734309b10f7885d443a9e16ef058187dd43b161d9304198222c2ae216b50444832d26943172d04de859f45f8216b10f98876d45042096504168742452421e8f063e8784410ca0b890fe685a3439dd292184d88799414720a110b5a8222c19161d930bc982b4c186608910ab8833843d7a080e9c10c764c15a528219060821f4404308bd0fb64ff062f2616d297e0c300415a20a310b1885684105e09ef0e7785cb43faa098d05ea82c343e3e1fed052187db4101a087d062587a3c10a61db5050882a2c2d6934c184d8820cc111615710b0885ad2418315b104b285cb4114616f1060485d44112a1eb90a89829f42cca099d0ece822125283172d0451822f4157a28809720c27342ae136418f7e8f6042df93a418f988a906106216f09920c552c3b26088a9e20c25043d6217c1041a49106180215c10ee087ac4106a3f818f75831ac1075378184f585ac24f0317510b784ee06157a096295c0c7994194a08a90b6c4f6062e5a08a3043e831f43eda1f3d04b14c6063cca0bc5056482e625d03087d0fb64da063cca0c3910404ea062e5a0cdd0eae87db24503172d045187bf42dfa0cbd0b5e8a2063eda1fbd04b1482063cca0ca5045487d626e03080104d887ffc12de1e1f0fef8e4027a030c010b96830a4145238009c80c26042ae21f931080c214c14653e0184b28228c15261e9304b14e8061802172d0f0c8586418520a290434831a470031f6d1400c250460030c7b1000c59ac14d5) (ReplayFast.packedGroup 6 0x9809686c209419c21d989286c90d42e9a08e310f84c436165a1f230fee820f43d69360d8600856c43b220b270f58827ac2cd61dfb1c148745c111a08e69406cffd4601b0ae70b868239a7feb27f50f868dfd6111a085e93facb294476a08c706738237c175e175f0b6f827bc2a6e1e0f05c78277c3f2e1f2304518217c14221db51caa82ed44b6a0c211b6c87eac17d6161b0b1d874ec3ff60a351e3a8a9546cea29e50496855343a9a16a3121a82f8c3b260963056982af411221761059a4d9d610020b2b195a8214c11c21f9304c04f1d6180209b10ad882b343b9a15710f7885bc43fa216b105c487bac3d420c6b041d87f52476b170d0aaf8317c2b5e3f3492dac228c54f223d91cd88e5a4157a2764975ac7c8c11c6176305cc4ead613a60a530ba54cad61002152b05958764c10a60ad30fc982244152217e11bca4fcd62d9a165f0400879943c6e160f0ec785bbc2e8e1f670508876d454aa3955131a87c4c53ca243510aa82caa4c6b092d1bea890d43b260ad30f258224419c21f4c921ac7c8c1616088b0a95830d42d460bbd0f5a4df5613621e650f9185d3411c6176305b1855c43d4a26d50ec982ccc1616088b0544830d415ea0ab4936ac20043cca0b2d056987fcc3c161ecb0648877942f421fa104f485ba415d209810fca82e4c2ca60bed0bc98794c12e616cb0b6c876f43f5939558400820cc146621558ec98214c15a61f9306488e9562f423794952ac20042a96174b0ec98294c2b260b0b04458274c186a0c91055a824846f2b1fa104c049e5612ee16a705da8c6542bee1f171cca87ddc2e1a17769ccace0a47f12262898cac22342eed219585fd85dec45012e958fff8572c3c5622949d4ac7ffc13960a2b114ac25742f853c958f0c8b25614521f6c9a4ac28743ed9249584d8880543e45289585d58766a612b3025104acbb943c313f1584008799413021fe10f88832443c720ae0918ac5b0410a93d158faa87db25a2b3de50bbd4d456144a0ce2928ac2004165a09950fda4c4562d9a085e908ac753413621f2305a6898562ae21e330ae68794c3e5616a29e0ac295412812c15860085cb4166a15350ee08587455c920158ea682d3455492fe58f29878ca6fcb0bdb0fed8ef962b561fab05fd8c8c247cb1fab0fed4f7963f561f1a96f2c79943c7231a492f2c7db41252094094f2c79943e4617130f8985a8a5dcb0c010b96828a418522ae58fb6879a4128122e585698274c3b260a530a9585d2c6cca1d2c9872c3004604a1e190534858a4128127659e988258a76cb08010548832441182152104c04b596165a1f230b5687ab42d45296585bb857743f3d216585ab87774146d2e65856487ee26ccb09b10f91877342b9a32658ab885d342d453c65846e855743ed9346590008250248cb09b10f91820cc2a5615710b5182d343c0628a893d2c82a43ae93ba584088ae9619c2157099d2c77342ae123a58ec98214c106635a58f6982d2c734b1d2d0a968c69613620c910548822243be215709352c5bec16453aa58ad5857aa554b15710b51878cc3ca61f2a9652c21243cc934a584b285cb4117230250f0c85bf412523c249792c2d8c6e4b1fe30b5149c962de21fd104a04ac962e5a0b1b0ebd898927a4b0c0105dd831ec2b56166b0e7582c6c14d61eb10f0c8d896178209409312c7bf42dfa30250f0c82074784b1d9d0fb64b09618021ceb058d85ac41342302584b2822e42c313fc58fb6878a419a137c584d8879943e461fff0b668c6e42a5a154b0fa58764c3ca617d304198222c3f1617cb0a958582c156a17f505fa82c242fc615d10ab885a8c2f7a0ca50f7c828943cb21de497a2c799410920bb5060087efc610a364505dd87eec6a8b15ab0fd5873ac17b60beb0fea8d5c42b4216b09b22c25942e5a2f85058a8d5c42bd615ab05ed875ec488b1fd5041a85bf43dfa159d0ff687db25f0b26591b6c827bc3f560beb0bbd87fec537215b10b968228c11fa08bd055e87db412c60cd50fea820ec18d61eeb0afd85ac43d623d310fe887e443e3e2fd10b784c2161802096504518a9e46af22d791fbc823f42dfa1f39045c82c54142a080f0abb8996447b209ef045e82af412c63d310f8f8a7e42b560b6b0e758786c2cb60bdb047d85ac43d6208350f4187e442f822fd104a0833441652086b0fbc8dca418d60831052d826e253f30c0104d585cec12820875052a821fc106a17db041d82eac18d614fb0f7587a0c3d620bc10fa88bae43a9d3f798600875ec2ef615ab0fd5826ac2bd616eb0fed8fee25af309bd13dc4d5e618020bbb0fdd831ec2b561fab0b35873ac17b60beb05358fee254f30c0105fd87fec180e15ab0fd5859ac39d60bdb0bd585fac7f73083504a08d5c45db127b994a0825944b720b151ab887bf42bd635b98ad5875ea4b73265918dc827ba537309bd18dcc5b3461b232410a964bae616060ac9053f876fc2ffe167f05ff879fc3bfe097f0aff855fc13fe1d7f0f7f85dfc2dfe0aff0e7f853fc11fe1f7f0bdf82dfc2c6a0bbe9a9cc79943e4617130f898224c2d461f1f0a95874ac3b2617930ec58212c5fb21dfb0b35827ac2d621eb1056887e442fea0c2d05ba4bf662e460b2305018760c3aea0c2d05fa48f66180216fb0afd877ec2b560c6b0b35826ac107609eb1e204bb662f821eb09b6cc30042dd61fdb156cc5ac42b421fd4916cc75ec2ef615ab0fd582eec17f609fb1cd84c3662d9a0cb4906cc26ac2f560a6b0ad587eac2cd616fb0ffd831ec73613d598b7d87fec18f6332892acc2d343a9a29598ab882f342d45215984d8879942f121f890ab8499663cca3f190b1885ac439d616eb04f5856ac3f56166b0b9d87cec17760bfb0bbd877ec10ea33290f8f8224c6332299912cc886a439dd259985be8fe2439dd29999a58823f263331e650451826f4595209630ab1873bc11aa1e0d056682124493228610a96492663e46088b0a95832d4413315cd0b514fc663cca37c913148f4a466521f1f0449873bc4ed2376904de8a5046232291985da87bf26233)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29a38f32824e416ad21a384c0827242bd12ea38ef28da8e3e961e530b054ea8e10020b2d0f24857a416ad3ca38ff0895f25947347d0e9a4d28e12ca0c7d0632853f4112a1f7b063587b6a5e470a350b9a4dc8e164a09629391c7d3412593b238b358301a56470b930fc985e4c10a60c8b0b85830d4196939238ad582eec6fc9312384b282ac42a2a08b09711c3004176a34231246820d43faa0c7b052a8235468c934239c118259248471d190eec4e08e17b62a830ad587454177625ac97e1c25942a8a2a8293e1c2f6c2b560bbb05fd8f8046fc93dc3859687c8c3fc20c9105698764c111608cb0a9587eb42d461d550ae6856f4136932c3840082a44144208909661c7ffc107e14f70eee87a7a5187172d18128786418d22c9497a1c259411460bbb0bdd87eec2b560bab0fd58566c3f361ffb14768258c18fa345c90a1c31a43ed93e4385828b10c39d536438614825024c870be10ab84e90e3f0616a29521c26ac128132438fff8257a448715ab058d4f10e16362c438ad58556a688708010ba082d0418f1284384008260410c215930ec982d4a6f071d93041949e0e5c0623829dc1cf17443052b8385488e1742fd123838b2e87eb27b0708a30b9182c8c150622b09cc1c25943c8a3c6d1c414860e74aa08009f41c26e411f12e83840085e842bd23a838e908324255070bdb041d856ac18d609ab0af587bac7107357119814a20e135617ab0ad587eac39d60beb1ab885ac2760717770446857da66070c010ad885ac43d620c310b1885bc416a209409881c5bec4612328c9f01c74642bb12e03859685fa42e3a15e89d01c2cac53c92a038400825943ffe1fa1062b8255c132e0b970acb8295c162e08970b8b8765c2cae1e570aab826043e7215930fc98764c10a6154b051982cac53ca357d058687af4176a22fd167e8264c711922fd84ee8e23279fb08d5113e4b3f63dfa1d7b0ad582eec4b5a30fd8fcb85c342f2d3f7d8ad582eea5efb2a491f004ddf62b261f931dbec764c10a6154b051982cac5afb29e51abeca1f43a59257d8400826c42a96174b0ec98294c2b26083304e9826042ae21f610548489f612820a350f70874d268fb1efd123ec54ec70fb0bab05bd4a1f66cca152c983ec2a44756a152c9fdec764c2a5629e49bdec5af43bc527bd8f32824e43c720a7699dec56c412ca168904c4822526b7b38210f39496f653ca1d2c9cdec7eac3ff529bd8f32878e414721df69f5ec5bec2bf615ab0635826ac1776263c995ec7994165a1f230afe877f42ffa164f05978573c3e1e0ca50f4282f143ff21fb905798764c11e5233d8419855c27a7b09b10f3287c8c3f260853051982cac2ae216a30be285a944fb9263d844d8c252747b09b1041982ccc49da15709e1ec20044fba3a9d04c083244507b1d4104484c0f613a63a9d052987c4c14161de493eec79942b261f930ec98214c3fe60b2b168e4d7762cd20cc30b824e7763d7a14fd0ebd85dec2b561fab04d589b7617761f1b184a4ab762e5a1e1b058d875ec3c3214fd040e85ca271bb0bb504d74a376180217bb063d82eac2cd61f9b05358cd7412812b5d91f285dea66bb0c0105ec85a843bb12d5d840082b2463020c7305398764c2f2615930ad9826042f4216a90af44a9762d721fb8992ec779444bb1d930ff94f1763b261592962ec7f143bc9345d863282f6248bb1f4304b14e1763da608530ed94c1763bc60962902ec338c3a96179306554de762e5a16691e4a4ee766ada1f6c95cec31f43f7a1f6891cec5a8c7952154a96cec799414f208f30a798764c2f26152b04058b4725d3b1e6504548329441393a9d8f3287c8c15a609d30ec98294c2a560a0b14f285a8c2d4a1de4904ec7994178a0ac90af489c7613661db30ec98214c2a560c0b168eca7943bc9351d85dd8f4942b562c24948ec7ffc5c3a16f704ee82dda5c3b1fff0aee82f743b3d3a1d860085cb439d61eeb0ad5831ac1356089b181287864603b0a690b34897927fdb0b450f2282f3a6fdb3e010f7e49fb62bae0ac30e9b4afb646da09fa99f6c2594168a15450afb4b7b63c521f6c9af6c2cb4177a0a1304da85b643bea2aec9f76c74cc1556348d0bf849bb6130a0ca50ef24abb617f21e9d0aa148bb63e7208b9053b4b3b616360a6b1872493b63b9a0a889c76c3084130128ed97b68259261db1e650454832942ff12f6d8b5e82c9418b1276d84c0832a43eb12b6d8b2e8a53266db0bab057548db63f56177a9eb6c5cb410da356d845187a8c3e7a26ac94b6cdfd413bd316d8b6f85c342abd3e6d860087ac42d620b5105188250254db1509057582eac10353c6d8600856c43b220b9105584e1b63da20a889436c57ac2fd615ab0b3585bec180e332893d6c5cb4106a1fd5046a87d547ef21f6d0ff687bf24b5b0bb51bf289232535b0cc70b8687d1a435b0a5f0b8687d7a5d5b1daf0b8685eba4d5b0a7d0a7e4eab62b56163119784cab6754a16fa9156c26c43cca1f231286824b2495b15b104b287f6416721f39045c82c542e2a17e5048a8a4b429e21cf10fa385c34111a0cc716468549a525b172d045188f342bce17a305da8315c14be170d044687d7c2a7e248d1fc482f6c3fb623d90ad587eac1646097b0bbd8230c3eda0a7d045e823f2479b15b1045189e546a9a166705b882e8c1802172d041682ed4132e1daf0b86822342f5e14ef12468fe2417b617db11ec856ac17560b2304d5854ec3d7608c304a0833343eda2441052a822f43e69354d94068d8346b1a3c8c94a6c29743f59314d84d8879943e46082506128aa924c9b08250ef24e93613621e650f9187d14118a1de49626c20042b260b3305858222c13020a89061a87c841569378d8596824b4486a1eb5055a8bad4113a2d8d8f6487eb26b1b0c010ad882ed4491a3f8905ed820ec2b560c6b04d5857ac3dd629c89946c77ec671226289e46ce234591b370d12464d2362aea0ce29246c2ed46119388d8bcb822343aad308d8b96820d43faa0c551e8a4dc3617b6083b0ad5831ac17f615fb19944f4362d92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1304c9820543e2a1e930549826f47bb63e0105fd87fec100e15ab0fd5831ac17b6093b0b5d829ec3f761e3b150d4f76e3cca172d0451827f43ffa0c0305138585c176e0b6f0e8f828fc2e7e1d5f0adf822344536305b0bb0821245eb61d3b11cd87eac12b608f897adc20b45ab6165b04ad856ac3f560a3b04dd8e86a5ab71e650fbc820a413ee0939112d82f543caa08d50f6f85b343b6a2ef315918860a44b7082d05ed85f6c2b560bab051d87aec7435305b84168f9ac11f2239b0f9a833342d7615ab051d891aa473715b1049d854ec3a7615ab05d587eac2bd60c1b0add85f6c3ed616f104688db642d1a326a914dc27847cd608f90ba88555a493715b10b968228c3af60b7b0bbd856ac17561fab051d82eec3cb6153b0f5d859ec3fb62a1b0ffe8300c134608f9130d8278414121f34930dc20b474370ccd1b454a86e68360bd4990dc228c105a1d351df5854d26837172d0451820b419aa1f6d051a874a43a6a15350f0e8efae13c223ea95f5c228c105a23eb8b71833327bd7172d0451820b42c7a1e3d05318568c4ca60b7b05d58766c2a761ebb062c854d413c20ccc9e75c20a415f12ceb939985dec3f561fdb05ea4a3ae2e5a1f6d05938300412820cd505ea49dae2b361d9b15b5c56ac17560bfb05bd8b42a5ad70c010b9682e542e3e26f316518bdf412753e6b8b2d8256c2b561fab051d874ec48d5326b85ea83004105a15a10f50883ca48d70a350e9a4e1ae12ca172d041687a4c7c020bfb0ffd8201c2b561fab06358566c17b6093b0b5d875ec3f76099b0f1d873f4146a3cab04f0833342a6a0c550fb6856743fa93cab901585cb2595709650b96820b4759608150f498f80417f617fb0ffd8201c180e15ab05d587eac18d6166b05b58566c2cb6093b045d85aec3af608fb0ead85eac18b61fbb04cd878ec2fd61d8d0e7e828d44f960ccd04f0880ae18b20a59058c874a45d0127cb8600856c42e5a1535059a8315414aa09e10fb687a0c128216f10468826743b3a08f904988c74a75970c010ad8825942e5a082d13998894c3af60b7b0bbd87dec2b560bab0fd5831ac12d615eb042d828ec2e761f3b05dd82fec2ed6081b0ecd8796c2a761ebb0b0387f6c19761edb043a87634112a3e8b0b6a8315414aa1f6d04a08c62c7b16238b0b7887624677a15890e8685e741741238b84f0854227b1708a304688278414b2240b05bc8c1726317388b046889a2a7d170c011e7e82f526d170a350a9a49a2e2b6209650451820b4711616f1066685e942dc63e829c45c228c13c208cd12058258a7e17159310c1895f26e17260b1a8549c2e39d616eb0ad587eac17f6177b1685cf8044e65350b9c858f8044215390b8ffd87eac6db22a789085c9ccc2ef61fab1b05cdb647ef1260b84b287c544e661d7b0ad5857ac711a0a5f1ab84902e694635f305d585a6c3b363cd29ff9c28e45fe70a1106484dfce10a61e2b05114efce13621f2304b887ec4154622f296f9c5e942de135f384b28228c15b60b7b044a8544c29f93ef39c5482eca5de71db5175982a424de70c010b9685654172a1d349179ce9341016160b0bc98794c12961f4b1879c7d343a5920f38fe682e227ee709651ab88e7743c32171b0f8d8e2cc17561fab0ecd85b6c3f3209d9044a4a5ce1802172d0451828a47a021f6d05dd85eec3f76087b1cee856ac17561fab0635873ac16360cdb050d8756c11b6157b05f58296c604a3a011ab885a8413421f31053e883042a26091305c4486ce5d660c909f59c7f443e612eb385698274c3b260a53041985d2c45ca152c9e59c2dec512a1f989a59c56ac3af61efc9c59c2c6c2e3615ab05d582a6c3b360b190fcc49cce3d7a29189d99c7d842ae12b3384d8827c415c12333944a82dea7a671d2d1899854b26a670b2d0f91857f43bfa08229899c2d343a9a27929f19c30442ae12e3385a68b9026c671d7b05bd85dec2b560bab0fd58216c3cb609fb047c8748c198609b89819c7db440670bbb0fdd856ac3f561d7b0ffd8f80415f933d384b28216c2ab60c85054287e143d7139d38a9487b8414b131d38642826e243a70c0104d582a6c2f3609410e8c8cd7255a70a9b0bcd8746417b13cd3858c8316259a70a9b0bcd8f80a49a71e650b1c82b245c0530d38ba68338a41a7151b0aad85da4190937538ec98232a4ea716b90bdc4ed4e3cca17850f8b4cd4e18460a2305c18b54e3c0616a29aa9c5ac47cda2a409ca9c56f4142529538b668255417e9215385dd831ec2b56166b16764994e2e5a08a3061e828f439f9225384d585eac14d615ab0fd5859ac3af61ffb063d88a027f271f230fff8de4e2fc617bc93c9c26c43e4608330a958a5624727224304d54f64e19c616a296c9c308c2b261d9305154e64e2b261f9318c9c764c10a60ad30aa5828cc7349269384b282eec3f7615ab0fd58336c17d634939ab88225249270bfb0603856ac2cd61ceb0bf58d5c41961371395718556a4e2737630f324ec4e12721e649589cfdf43ed933138fff826cc139615e905f4857243cb939138519855c25227096505a285c8a42270965045182d14566136138b9682fec3ff615ab0fd5875ec3f762e810b7e4d04e737a3e009209c780c19c53813858187f2250273dc304c04c04e17761fbb0ad587eac2df61ffb1ec14ef8e2fda1f6c95f1c2a4419220cc11fd14f78e3a5a152d0ee6884524bc70c91060887f844afa1d2d108a854b25dc7257d0e964db8e18221dcd18864eb8e3e762ae38ad585bea65c72f630fdc48b8e136609cb1701879742fd124e38eaa826a4194128e38fd68797441c708cb0ec98272a5ec717930a794dd8e178a099893b1c55c42d46162519b1c56943bc923638ae48958c2bd209f90b5c4958e165a15c90fdc873b42fd121638400826c43e4616a313ee854ac3e5609810ec98794c15a61e3313218324270c70b2d13c185fa260c7151904cc4818e3c5608229fd1c7f8413012fa3840082cb412923aa29dd1c2cb417d215e90b7687f227b471e65048187f1419c525a38f32824e411ed) (ReplayFast.packedGroup 6 0x805058485c4252df1f230bd48b9bc2fc620a69737c849c142617d10bac82a2254df0a230b15824ac2f260a530ee982e2c176617e905648f39a40df080104d882cb4435e30d705f489d5c2d3a0a610b308893c184535af8f3287c8c2d461da5061287792435f080104d882cb43e4624e70fd685fa417d208cb066582b2c15921d930bc98214c145616b304b982cac18460a230f0185a8c102617e30fc18ec5c2cc21e610e8082b642f51312f859682eb42f5a0c27050b87ab449ce17e905648ec5a445f0801059687c8c5dee24cf05d6857f417fa0c27050b822b43d5a35331273828ac2c561e2b0bf482fa43b26179304298564c106608d3045982e2c3da60c0b05a5884dc726e0b4d04c082b843a4217109267c200413620b2d1f2787a043d2215910f008c13c2c56092b0bc98294c1166090b05c582ecc2fd2284f0fba877b410a93e4f8400826c47f1e0a610b3085804609e224f8f158214c5d4d2c4f8f3287c8c2d461da5162e4a13e2a0638129827c288c2a0623b69fc7c2cb466ee2d8f0ec9826cc14560be9061185a74486d2d8f8f918564c10661e8b0465854ac741e268f0511887dc5aa5268f840082cb42c561e2b049585e4c10a60a53046982e2c3da60b4b05d9878b42fd20be91c878260413521d210fd68540c3bda14f5159985c42721f08010f9182b043d820b750a7a87ed43c063fd09d07c200413621e65059687c8c169a1d4d0ab885a8c2b4a21f70b15878ac1256179304298294c2be60c0b05d9877942fd20be90b1285724139231670fd6487de18460b83121b4bbde3cca1f230edb8be8c136615b30ed982ecc3b26179304298294c2a5615f3060582d2c12560c2305118780c1606333699bbc200413621e65059687c8c152a09950a8f85404195a23b70515858ac3c56092b0ec985e4c10a60a530419854ac11660b8b060582ecc2fd21fc9058187dd43aea15f105dc8753463ad23b78f3287c8c18460a230f0182c0c696e1fc90bf4826cc2b661db30ec985e4c10a6152b0af98302c169633369a5bc79943e461f330459832cc3b2617930429854ac10161d4b0ef98ccde2d4608130ff1877943c5a0b4d0b124e4de10020ac10f6087dd2426f080104d8879943c5a17750eba85b043f920a5105dc855c419121de4921bc26c43cca0b2d0f918288c7dae15030f0182c0c169a1fad046582b2c3b26085304f987fcc14660b2b13b14c75e2ae233630b514fb5e165a1f2306118288c2a061e030fd68232c15961d9304298552c165637250f164c35e1766235705298780c12560a2293abc2cb417d223670b4e8b64a46af1f2304d982ecc3b260a530a95824ac2d460b8306114f95e2bd635b905f585fac3f56166b0fdd8301c692d3c5793498ea044f2e35710af585fac2b56166b0ebd8be5e180e22309bcbc20442ae1279784b289a4c112a3a81066d87b6c2b560c6b05fd87dec446129978ad8857ac548233d29f4bc78c42d1a33d30642856ac3ab61ceb05d5876ac3bd639829a4bcea0444612497854d85e6c4845289784d5829ac2b56166b0ebd831ec75021efc9d8bc200413621e65059687c8c49ce17e905f485b244bce1d930ff98552c1456353306118288c3f5a1e03066582b2c2d96179304298794c2e660a3305958594c2d460981040987f8c2e421d210ef2878b415120bf10ab84979e165a1f23046587eb42bfa0bfd1a99858ac2f261dd3048582e2c10aa3ce78eba87dd4169a1e509273c2cb413660bb30ec98294c1196092b1a9987eb24ecf15030f648288c7de617e891b3c959c10013d678b65826043ca6165292b3c5fa417d216c918b3c26a4130121678596831bc3ade3a4d0ff98302c54cf1d9304298232c3b661e2b0fd68ee9c17d1386784d887c8c2f1a1f8d062f878b42a0627a79bf982d2a774f169d06114ae9e13620b2d0f9185e343f1a15df061f878b43f5a37530aa54869e165a1fff14714ba9e3da617109b53c25cc19b126a784d88799417261f930bc98214c12e60a330ab8820443d4a16d89853cc0cc2e5920a784d88799410661e730ab887a9410220ad89993c7c8c2a5616ab050985a8a6a4f15b10416854d43a6a1e0906664849e1002362705964b89e3ffe22e29b13c5a54132a08af0ef78e0c2644f1ecd16b24889e2ab215989e13c28ec3c7615ab0635875ec100e37ec9813c300412ca172d0b8c87ce43c4a25c705a487d24116e1eb70fdb89dac3f3125c78600856c43cca096504518f7ac5b0e0b8d0526825342d8e1ee70af385cdc3f5e0bef0ff782f7c2c7e1e3f052f854d41276153b059d856ac1756166b04d582a6c1776171b0bed82dec173627330e7e82c4c13261d1504de8f2ac2a7e30950bb087b84111a14f70eda825041272084906108bbcc5406218305ea820d42d1a1e550faf85b3456452d87860085cb47b7630870eca82e542e3e2d6b04f08ea1c2b5638869d43c2594105a093b0b5d875ec2a6a27330f4983332710f0bfb1f008b3aa610f0c0104b285cb4114625fb0f228881c3ffa0c03048b8268c4536390710bd823e2720f0c01041687d44128209ab0bd5856ac3f56093b0b5d858ec743522078600883ec67f63fbb13998f80417f61ffb0403856ac3f560c6b049d85eac3c76227c99fdc30042b6209650ec885e4473f525fb85938bdea73f708f90bbc874a465f615ab0ebd823ec4e6609930f4987a0a65f70a3b05fd8f8044e660b7b05d5854ec3d760a35190d483ee2cb62b6b0f2d4bdee180209650b968228c7f76273304c9874543e2a247b0ffe8300c4536267b10bdc596c7cd615ab0f708a90a4cf70c011c3d87de42a5209410468826ac2b560b6a923dcb2ac70d5387b8b968228c3ffa0c03047c4feee18021d7b05bd856ac175609ab0ecd8e74c12813dbb8600825942f0208410ac0884ec3a2a1e450fc289ccc3af60b7b0bbd856ac17561fab04d58216c14760bbb0bb58796c2a761ebb0fed89cec13c2246a939dc228c105a08d1051a8c86c2a6a253b04d1833324a7709b90e7c874a451d5313b94d18be8a42770965124d89ccc39fa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167b22088869c5c4e091d066487db418aa1e1ca208c2cb439da50c0ac08c23b43c3a0cc917135c04612ca796137f095f842a2e5fe185a28749adfc30965049382d143a0d57e1a3f092d0411dd47e184b292f8410ee1d45303052f8612ca43e10a7798f86168a0996a1f0d738414ae09650eab829143a8a09450b4b8255cbd0227dd14f2854ac2e561d930529831cc10e66941059387c5c152e43412ba08225cf5c36ae1139956b864e666260b570c30042e5a1d7b0bbd856ac3f5609ab3eb057386180209650b9682d1467da1e4506228549c3a2e09bf045f82f3c3e5e5e8113ee8a7948682152b0b958764c14a60c73043995d04c282088f1399875ec2ef615ab0fd59f58617761fdb041a87f5418aa0a550fb68335412817961b1d08549c11de09270a778745c2a2e087704df822fc53ca152b0ec982b4cf4c21d56a330caa0c4f597a619f2b8d5c442167c6104475c986b44208a2a930c2af4516162618eda92184112d7c618eda92182b8c31efd0ebd85dec45b215ab0fd5880cc17f609fb33605a18676660980a430c2a4411c20ce110b158186196e1db72f408be8abf435ca10b965be862e5a09ab05358a25c2b56166b0ebd85bec18f616fd0b9193284164563a18ad885cb4114646210ba285b143d8a09c504238291c18ce166705eb859bc2ede0ba30fd18a7944fba1d2b059585e4c10a616f30bb98265ce94268213550c5cb42e460b233ee087f6c3f56177b2e50c5bf43dfa4ca184ce8ef8ae9430c010b9682eec2f760c7b0ad582eac2cd60b1b0b2d82f6c11f616fb0ead82bec14d608350fea85c8c16460c1d05ce8760c2b0615b9055c9b88412ee59210fe79948412821da10ad082c12ca430c010fe09e4863ea21778ac90c2004180216f90ffc8570c2d5208d504c08550412816e2186008c0943c3216293310c768412814621845195084b4430bbb0fdd856ac3f561d7b0b7d87fecf84316fd0f7e85c8c1646742185718a2c2a843172d3560856ac17f67fc13410c27ec2bf61fab063585dec10762444bfe0c5c8c164639b13ee08ad742df957c1bae09ab042b5615eb05fd8d5c49b82172305918844ce2827dc18b96820d4b9821fd4a6e0d0704180175c1860082eec3f7635451abc5e70618026ac10ad5857ac17f635713360907062bf61dfb11ec831ac2cd6083b04f58ab62cd83172d045185c8c99820b22b560c5cb417b616fb041a87f542e460b232e60c3074173a1f6ca660c5a0c15062688aa60c5cb411461f4306618ba22b1831ea904e48281413a20980a860c2004165a1f2d0b768cc4c14f216a90b2882602ae830b2d05648ba745c4e15190a7689c4a9683096505a287a5aa6831d1d0b8e87fe28683080105f485fa42d5209c904c05d5063b261e72aaa0c26ac14d615ab0b35831ec5649694184b282d14160d71418fed88db43df96141944b8894c127a088f05648ba7460c57641860085cb42c521e2915725e906754a16f0ad20c2cb411522e9d0af482ae42dda1ff93e20c74743f595c418b9682fec3ff615ab0fd5875ec3f7620210f7e56106cf021e76b420c2cb42a560b2b0ec98214c13660acb3ac082fa42fd2158705548b632cf031f871d269d60410a60c0ab5c0c76d443654b818bf487b2410020b2d0bf482fa42d920aa9065490602eb031f930ed982b2c2fd21ec93740566063ff61fab0fdd8ea043dfa08bd1b09506067ace1facbf40c31f43bb15e81938e87992dd030b2d11b387eb2ed03080104d887994165a1f230fff888bc4ece312f2a80879242a9217070b9385c045f4609b30ad9876cc17661d930bc98214c14a617d3041982ccc2a560a7305e58302c1696092b06118288c3c0616a30bc187e0c10261fe30be8877942a5a08250ab8874f415121d110acc55406100209b105968a1fc3d0216910a8387c9c18ce09670f7382f9c2c2e08711a3f883fcf0021d9305f98232c2a5616ab0fd68c35c17d2169d0f548327415520c230f158214c181635af2200c5734142578018f3282594165a1f2304d987fcc145617e905f48779418460a230e938332415921f290ee2830943b06169d05018769c3f5a1e4505658214c165616a30bc187e0c3fc60ce70bd3854b43c6215b505b3856c45f3e0964907fc2cb43e46217f0ec9826cc14560be906118288c2d3a08130f01895fe3f5a16a305658214c1655217f859687c8c17e608cb0fd68c35c17d21ea9055487694182620de9a3fc2cb42a962a6705a54a1fe10020b2d0f91881bc192a0a9504ca8591c128e1567061b82abc17de0c1f0e8f854043e0209ad15378280c3c060b030ea78cb7c5bbe213f179f878b42a960b4b0ec98214c2a561e2b0b518204c18452f3f8f918304c2d46152b0e958764c2f2609b30515830ac17d20c230efc85b343a85213f8f3287c8c7fbe1e2d161f8308c3fc616a318a68c9742a552c3f8f32828ac3c561d93042989e4c1816264c9fefc26c43cca154b0fa58764c3ca608330b05899342ae12ddf84d8876c44dbe1d9313c9878b43a9617930ee982e2c55bd26df8ae98762c55bf1e5105ba4cb7e3e460b4d1faf85a8c492a152b0ec98552c3b9a20df8eda854b27ebf09b10ad88799412ca1f2318f78308c3b061fe3040985e0c3f0609ef041787e14473e157104198764c13661ff30aa585fa417d21de50a968565c19921f290ee2873bc2b6a1e3117cfcfa5c2d1a17e50ff2820542f4a3fee91cfc799412ca1d09118f82fa413661db30ec98214c2fa60b33060582d2c3bca152d0ee2856d42b2e17d10e77878c41512168d040887a3c16720ba51f4b8f15c12d23e011b948924a463f1f291c8f85fa413661d9319f74e47e2b621e6504b28332467de1d930ff98552c3bca152d0acb8771439de15b50f1885a347d2e17e50ff2820547fdf3e570b7885d4415f20cb115f7ccdb43cb533ef8be982ccc156616ab0bd485f4452de155905444c7be13621e650515878ac12561d9304298294c2fa60833059982acc16e60af30b558c4cc3da60c0b05d9855c4157217e905f4856943bca1f190b4c8a5bc3f06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f22a514c210c184572298ad8820242bc162298b9682d7415ba1f6cae14c7f04b8916c2984b290724114574298b4e87eb2a853083105c4590a62b620965045182f942f4a1fa50b78857ac2fd615ab0b358596c180e1f7905418258aaf930be30b5159f263a9a205d0f165ef266f06154aade4c26c487921f22a5e4c26c410660b330544855c287931ecd04e68aa92bb9372c90b785b7262b6217bb0fdd82eac3f561d1b0ead82fac2ed216f1041883212a3930a830e9158726178a1de4a0e4c5a4c19260962af64c7aa412860c04a764c278447162f23052c82d44b8917ac984518258c2b060b430e915cb2612c652c9855e82a0c119a1de2be64c56c41146082d04848578c199954c99ab887cc2c9931fab0f4d87462f1930b4d0bf8563262e061d74b464c5cf417d948c984d8857c43be209c0b064c55c43e121709065057d266a2a1e64b7a4ceb8c16454f4984b282d143a4557498400826c486921d930ac9820cc130215710ff0877345899434984d887d4c15a63f15064887e4c182208531c895152613621df104f885dd2d2931e8d39309c124d8122230b0a4c5c8cbf420b22bf24c564c3f261d9304298552cac930b2b0e96919268712152cbd24c74b42a5a6a4984d887c8c3d9a09cd19325892612ca0b4537c45f12615922712ae24c5cb42c3a1654a624c26c42b261f930ec98214c15a60a3305488ee94192170498ebd85dec2b561fab05fd827ecdf131e8d199453e263dfa3c270aa682dec146a0bab0a9d82cd2d71309b10548832443ec23e32b1c4c214c7405438984d8895643e455d8984d887c8c2f1a1f8d0b165562615a63fbd17595162613621e6504b287c8c12e217450fa282314198a0ac506238219c14ce1dd7045787ebc18de0a6f0eb782dbc3f6258890b4285e143b0a08ef0f4b8253c1326648905da87abac9131eaf2244c2634eb8279c0ac44c2594165a7ff13204823bc13264a09059c87ce4151e17f721848564c17261d930bc9826cc18e609732a988869c2e3a7330a184c76d4fc117d09840082cb43fe6080b06058764c2f2608530f39829cc3b6669312a9882604434e0ca939985f8261002460904c09a4c411c20a731fe082a428c130ca90bf0832446b7a1f58a504c7abc176a4b410f4b90826131a4620be04c2a34e0126c0985fd971042b5608c31352590263cca08933ad88779444ba08caa404ce48c17b5700985469c98466522bed1a4b5ffc63cca09650596909c49ce208ef04c992d043d5e0bb52fb8967c42b2616530ec98794c13661ff30b6582fa43bca1fad055482a3c16725570acf8c799499e26cf10bf482fa4dde208cb0ec987fcceae16ef1840082cb42e5a1fad374082474135217f704c087af44e6609c92c98875ec18aa2b12ae78c2eec3ed96cf1aeb88799299e3080104b282ce43e720a8f0bfb9d60410a616730ab99a4c413020ca90bf087d62bee31db5363898dc42b261d930fa982b4c13660c730bf4954c43b920ae1054858dc63cca45710bf4975c63b66085306059d5c63bca5571b1d0826343d2d45718400825942b921dc90f648253c130217f70f12830843d7a3fbb1399539c63cca08930ef287fcc18161d9304298232c3b661e2b2ad88e18ac4e30cc104c0509c6161a1eaf05da93ec2d8e3080104b282ce43e720a8f0bfb9d6049702085304d987b4c2ce61d9306489a4c42b266fb18bf0826029f6309650f4b92ec411de099305a296ec68c4275c1125652ec63cca09650ee18224c111a59b12c2085fdc3e72370abad8cadb4165955b185968859c2bda0a22bcd8d4d04165959b18f3282594165a08930ef287a5c3fe6080b060587914188a1d930bc98214c129e17cf0ac98232c29e61db312b18a534868142b18f32877946d461d2cb658c56c412ca0ac30f1887a34164616fb04fd877ec2b561fab0b35857ac2db609eb1ab8832c4112a175116f955cc615863103059151cc610020ad304d99acc619221d2105f45ccc62a3a08d8a998c5cb43af60b7b0ad582eac1776167b3b2887db2aa630b2d0f6485fa429da0998ac98cc09c129d69318b64823843d31713184d885b343b6a162d188682d347c656e31b61882d7c137e29e50a958764c15a6154b0eab85a3413be16cd0eda858b419220c11124a5b0c6151a098d04ab9df42a86309ab0bd5829ac2b561fab0b35875ec3ff60c7b1118580c642a67790a018c75ec2ef615ab0fd582eec972177d1af4089f7453ca152b0e9582cac2e561d930bc98214c14a60ad30639823cc2de60c8b0bb982b2c10e61f0b058b92444132e0b27058385e5c3f2e63911f2b830d49f221f1736c882cb42e5a37e5282896b843af60b7b0fbd856ac17560c6b042d879ec17f6176b040d8766c3cb61ebb0b3d8581c3db676510fb682474bea21faca068cee8c3d9215e8afa8c2004180215b104b29154412827e510610833542c2a09810ee4857a43e526d511b19975463fe208d0b6a8c228c1506162304b187ef410b9455184008550414aa098105ea879542d9a1db50ff082ad2fca308010600825048ca238ecbb28c3154117a16832c0851946165a091d0fd6877242fd214ed3e288225c84a308e105cc5f1462b620965045187af43c4a089518c58f62c6c66238b054185bc414ca0962a828c26ac2f5615ab0fd5875ec3ff62230a7c8db644ef2355411592856ac17f622310bbd87eac97231f1b39c8cc094ec821e18b1c8c2a5cf9221f172ac89b646177615ab0ebd96b82ab2337e52d70830042e5a1d7b05bd85dec2b560bab0fd5826ac12361f1b181287864612a6a910fb685ca43f3a1fc105ea5aa4618020c5504949988417a9629186008c0742e597c91840083004165a55110b5c8958c3f5a2e27048e8934c199209c9044b8260444a60c2104a0856c42e5a27330f5e829543dc21d7b05bd856ac17560bbb0ecd854ec3d76167b0fb6829643e6a581104848afaaaa23080121a091044434e2e2704a196302922309650b96829143a8a0945049185a5c3e2e1797054b90d04ae820897139987af43af60b7b0ad582eac1776) (ReplayFast.packedGroup 6 0x1e330ec98794c2a961f2b12de5201610661e330ec98794c2a961f2b14f2854b2dff37ac90fb653fe618d2087d040c8890c492d47f98b968228c10da1d9d0bce9eb2429fa0ae30e9150fe616363be50f8d577e612ca1e25041487e62ebf31d930429820cc2a5677e8bcfcc259418ca0c7d10e98d6e429f951f984b2821943c222cd2bf7cc7eecc99228dcb77cc5cb43c360a070b94828743bc546f98ad88259411460be50ff287e942f4a09630b7882af4cc515cf985da91882d9f31e650b8987c4c2eca0ce50f7298ba490c158f99d008563ad1f30ad304e98764c14a608330a9585d2cf4915f799ff987992def3757932bc8327aeef3080125bc8240c5d6a174d16ce8750412a14b7984d887c8c2d461f4d0fc1876c43be20a05196187742eaf3096504c997ce2caf30965044685c34a2f21f9f054f85854e5d15179844685c343f3e0a9f3bb49cba2dcf3084314a9539e611c23fa2bb3cc2c34ae71567984d8856c43cca09650451823a4e5720b150bf28245416721f390ac78283c989242e9056987b4c13a61d9304298294c10661e730445820ac2a5616ab245485d2c53ca1f9f2f5c8558c184a0963317487a94194a1571051787bc42e9a1f430496874b4159a0b0d059185bec2b5615eb060d87cec3c0e16f10e8987ef42d9a57a9054f57ae613621e650f9185a8c134a62e90412855c44f2608111af692f22e57308010f3282e5cc172176506728a794bd0262e913ee87cac3ca61e3315f1857a41002773935c482602c1734739058695ce4be731f9f379cc2234193d4f3984ac85462ee733a83040055ce612ca0b45267451ce612ca65390419828cc3b26085304d98552c14560acb0a96967643f3e0b450b6695fa2ca7369390ec982b4c2a9639a4b49cc200412ca15930be982ccc15660b73057987a2c3f1608cb0a959dfa410a6155305e9832cc3b661cf30a8585e2c3f961e2b2cec87e7c168a57e93aec9c064140267d90e9685d2c14a609d31db282004165a65590fd68ba0c3d9215c91d418ee8acfb3080104d89a9242be2152d0ab8825442e9616d1053a8294c2fea09d3059083242ebb3080134cc828bce2b27ed904c056766165a75b11c319caa418460be90af69d0a2fdb30801059687c8cafd264d90af485fa45c0617210e90822843f5a1ced05768327c29ea6a490ea682d34181a16a3040992f22c9b3080105969ed64d492152d0ba58294c13a6475937ac87eb42dda6b30b7acc2cb413520b5505f48747418194759aeac82002f6b308010596874b42e960a5304e9935643f5a65592eacc548419216d59841285fc29ab30b2d0af6877b4863165598596826a416aa0be90e8e85b341819715984008259411460a013acc87e7cafd273993c2c87b0419821dc904e485b242e9e0a0f0f128327c88b214f505018220c2ac609630fd287d0cc9d24f48a22ccc4cc60f9785984d887994165a1f230af485fa45c0617a90fd6873b415da0c9f0a7a8c4cc3a9a0b4d0b51855c42b4a081105445ce66136215d104e682c242a5a174b05298274c1921759985969d6c470c60c2305f487724e851699984009d86413022d7d04b28752c3e9617930f29832ac2c164a990fcf82d14c53257e90f68895f2953375b11c318772468fd629984b282cb4168a57e93e8c82ae489321dc92f6487eb2893309b10f3282cb43e4617e9170187eb429da1ced05769ec642aca16a5055285a8c2ae248c906715ec663cca1f230ef2820143c8616a3047190c6629ea0c9ebe8cc26c43cca0b2d04e49efa42bd22e030fd6873b414f20c790ab285f143f8a15f90ab889e4c664e0c0d045a8e1b2ec33080104b282cb4140216a90af482fa42dda75b10fd687e7c163a1d1d05a295fa413a2080d0606830142f6a6a49055c876e410aa14f4b80cc2004130208c12ff48273460f95fe984d8855c42be22ee2bbf4c2d2c5af957e9a4f482a7acfd317c50fe294fa2f7d30b2d0bf482fa4868215c9363454fa63e4608a304d9876cc3b2608530a9589e4c169616a3049682f8c2a9a37bd04b1527a6172e1e8d3074547a6ab122ff2b0f4c26c42b621e650f918228c178a0c25041285d3c2d46157105f187424bb914ae98f468cc0ae5d3736926b454ba64f262722b174d69a43cc942e9840082a44192208e137d8533a6c1d274e9854f85c34193d64e984b285bec13f658e98ad587eac2bd616db1a49543a6194a0a2eb074c259492d27f69b9b493da42c2a4d68a7b4d35a4eed309650ff28d5c44d26286cbdb4c5cb42e460b230b418f2c2e6d31ceb04f5856ac2cd60bbb05fd877ec66514d69994685ac42c6237c91e948cca2f2d30801045485f8443454969a1349c5a617761fbb063d856ac3f56166b0e7582fac14d63882ab34d7a044fba4340a334c2b0c3c621f04ad34c2b4c13a61d930529854ac14162d1ca134cf1942e597c698f3282a94c8d16c698b2987aa43ca616cb0fd6591a613661db30ec98214c3da60c91054887f84fb5160698670832443e121570afd4cc0f43cc96fa9bf408258a9f5308cd27645dea62ea26528abd4c30042a62150d106987a846b116ba9860085cb42c321e190634821a44bc97da98400826c42b26083334305d6a62e460b230bce8d2528b531fbb0fd582fac6ae2351ca4d4c7c8c3a5a152d0ea68826283531f6506715faa63eda15fb0ece831ac11361618ab54c5dcc39e62a5ca354c230415217aa98af482d642e216aa984b282d14841172a98565878aceb620a22a154c5eac68262252ae54c30042e5a15950eca82f52a9531eb115f785de289530b2d0f918232c2a564e28a454c2b2ceb627580a854c33842e2217e10eac9a4c413016f29860085c143e0a09a10bb459ca63e621605047c5eca62a761534ad94c2004165a1f9305658260417921faca194c55e43a457d298ad88259417ca17a50ef1823342de1652984b285494150608f8ac94c2c6c2c316929b1149de42925315b104b2822543e0a092515205f8a612ca09930aee8748a9c5316a305c187eb2ac531fc10b94598a6180216e10466854242f82))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd584008277c2e1a5b0535628e64c2fd20be9064882724a38970d5af8a85e5c6ae21db532ca9dd5410be1f0d2f625dd5612ca33030622858bcb52a7be8adaac259413ba0b451c645cd562df615ab05dd892b286ab15fb05915f5562e0a5d559b8982c8adaab1db52b3c5355679661efcbaaac2ed4cac9555585da97992caab1e650be29e322f2ab172d045e82af4dff1495584b282914164654c10b91505561146179b05fd9bea2dcab79691b405395610461ced0611559562fc61eb4b32ac2a742ea9465584d887c8c3b9a2614b52adf10414454a55859687c8c2f0608430b518580c3f595c558f32824e4bb4a5fc52d829f21410a653a4bc2ac26c410663e331d1e521562e5a1f5d0f6e87db2c0ab1f230e968bc942a595f95866e85df412fa1d7d0eae8c29acf2b3e0105fd87fec2b561fab058d87eece72153958f32879dc12724588becac59ac3bf55d958e759cda42b560bbb21345565619c25748b2cac200411960acb0b658764c10a61e530569828cc2ca67e95b24283242bd2b15eb05f585fac2b561fab0b35875ec3f762f96ad4ac7994136615b30ed99f1a43b261793042997a0412960b4b0be287f14a5d1649584d887994178a758105648214c2fd22b830f69828ccc0d25e80af8ac2234ed016f158eda9e4529e2b0b2d0b76954c49e7215e8a38ac56d4b6297b1585da82bbab62b0bb5228a5ac5616361f1b044d856ac3f560c6b05dd82fec2ef615fb1cd88844c29f96515bfb4825928a2b0a372ec25e45673265fc53ad25a45611963b7d05655c456194a61c8a88ac7ea42b8561158b9691fe42f3a51c8af0ac79a460496e15840082cb4192a0a9504ca8251c2ace0c370557877bc17de081f060f8547c3a3e15973d728d2c412ca1cef37f29ef943a2a1f1504c98f8043e3e390b300ac5a342dde09ef3af292d92dfcb0c5d04ee877743e3e15773b4085bbaf7cb09652ef282ce4aaca1e8eb9f2c7994104a0ce13642983943bc95de5b55487c7c3b6a71e4baf2c552c3a961d930bc99239417161e030ea6875d2e3cb16ef3f72827bc83cb168d17115fb963e467d050aa58764c91ca56e586519cd94139a2464bd72c799412ca0b13044987c7c168a34b10e778259413ba098d2ab287a3c167257c0b272c799415a61ff3171392f142e2148e58f91854ac81ca2126b072c75642e2140e58bc185a8afecb6f652fb2c3044d7016f6584d8855c4106657658ec98552c96c947658f918288c18461e031d2152d963b6a3de2b9b2c75343c0627a50f1650d962a061facbeb2c57a43eb208990f8c98ba42e2155658eda947a2cacb0b0722b2d799461f979658ac98314c4fba1d930529826cc11e62e270fb988d8abccb7a652404950c4e4c97665b13283002accb34970b7e831f4bc097a6584b282454b8ca67a53932c3004164e62658fea820d411aa3c14ae32c26ac2f560a6b0ad587eac2cd63d59187e5e196f90a5b052fe29769410a66da4a832c2f6c107615ab063582eec2bf624ad35505de96112e0957367c59e9617b63f7d1b865ee962e1a1f96add2c26fcd9f2088ea5d2db8c4e02173a5a7e2826c2a74b1f1736d28755a874b0c9721748225abb4b0a331ad25b6963cca17852cec5d696cb4a176f366259696b34a0bb53cd2c2e7cbb0959a5af52827f4ab120c910ff0830444afa3de30eaf57a961802172d3e5282d243e9217b70b1b956245de669c50bb08235ca54b1ebd042c88ccc4e657ca5860085cb4e14a15950ff782c7cab122ef334e285d84181e1ebd16b55c296c84a7b2505cf9e894ab122ef306489a7142ec21fe106089cf14141d7b258f3292714da4a16270f0b9cb14d5521ef704df85e146a656d25bd129c494ab122ef334e2832442ec21ea70ff083044e7897125aac483244152240450ff0830444e66257d3570854b47bc6168d188a5e896180215b104b082d84ab120c9134e287f841822098712be87af43a5a154d3da2590962b6208a30526825342c7e558917799a7142ec2150f0f5e9ed12bf8b0a2b11d2878aa9f8b0ad304e98764c14a608330ba596f163a5a2e330a9652f162d321de4b9e2c95f43d7a4f890e9650f1613620ad304e98764c14a60833044585d2c6dc61d2d05a6855c2d38b528504005271612ae0a5733c2547163a420980b0e2dab14990a7bc93e8257b163cca0b5f0bbb8217c2f0a75050429876cc3c5659d8b562dad14d1f2085eb962c23a412ca74c52e6285514cf095cc5b1229b3163b5e4cc5b5a28978ae98b0b2d0f91857f43bfa176f045687ab4818a09bf2862c2ed4d5520956a062cea54474a2e94afa2c2594133e1cef33a285514172d674584d787a7c86897b458f7e891f416696b4585698274c3b260a530ba58f4ca868b5d4505cf98912ba8b096504c98f80417f61ffb0ad587eac163617ab0fdd828dc173e1cef0f3287e7c604a1e19184a9aea4e722629105078563c2e9e0a2f217482f14170a0ca52fd45891610020b2d3c22879242a920a3722c287d5cc88b0bb52a189ce12f08b5d852ac48324415220bb52a189ce14808b08010ff0830441302257d04708f78c2c1d6785aac4832443fc20c1112be8f78c2f2d73859399875ec2ef615ab0fd589b72bb0b5589064887f841822257d1ef18327a8b0b09b12ac48bbcc19220ce11f19826c43e4608330f19920143b261e530444831cc2a961f2b0e96857342d46314d0bb182662a50b0c91273c82a42850b5fa921745f2161196319305655b2165a1a1e64a642c26c41522448515d259216d7123fa2a242c200419220a9105f09221611c20980b842c79943bca42b10ff98282c2c161d9305298794c106609d30fa58b7942a595b0584d988e943b654b058f469cba2e60b1e193b2085862c60b08330a958b5f2fa0b1d2d0a9687534169a5bc8ba82c28cc16960b2b3d245141611960acb0ec98214c2a960b2b24d4544163f2621013f245041610521778bf02c59a43ed95e05845182eec3f7615ab0fd5875ec3ff63b810f7e56816136215b104b28228c2a4a092504b185bc417c61d090ab8892541066) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e12d5a82702d7db1db505089195485d23821121a50fb612ca1f93042982cac53ca0bb52ad6997b63b0e0b393cf6da5243e8e424d0663527b62b6208a33fe687b14138a16670f3787dbc135e09dd04c6876bc3cca0965383685a3c1672756d0ab285d94c1da15930fc98764c10a60c730fd985464d2620bb52c76dab843dfa093d0eda9b214869160ed8400969b415a616d304e98764c2f260a530bd9829cc2e96151934988260418420c0105da9be8412820a55041a9419496c9756db336826c43cca1f2305c987e4c4fba1793042982094184a0c8b051985c2c165615710b5182f34a8d9666db5368764c15a65a6d8eda9a712d4db09b10f32820cc1616088b2c9a9f1b6c5d208250612855c44f26546d860882ed4186a6ae10b7e826f43b6a1eb4b836c200413621e650b2c974b419ca15650412830949b5a09b30ed98764c10a615930419879cc3da663ad8ab8820442e2208e1054c89db29b5b4b8132d6956b63b6a4c48b2d6c200413620b2d245682b4c2da61d930bc9820cc16661e7305b982bcc1196279304a9855c4e99a5a41040887ca415520ca9067487f3c151221a704c082b4415da08e104e082c143f22155b0ad5873ac156148ad8400826c4ae5a1d930419879cc2ae274cd0408832a48599572d840082cb418e678cd0554832a419d221a704c0853b411c222270b88574b63cca612d0bb29d4b653ca5e8113ee854ac3a5668410ec985e4c18e6097328e6584b68c5a412d8f3287794bd0227dd0ff992e043b261e732366518b63cca0ca52d16c7f3c805a424d0bd75c8b6100209b10596940b4130217e1065485c442bd20ce10f64822642ae221a70619854742f2636a6a816c5b2411c27aa8a016c2b0cf5e97fcd84b2941342e9e179f0acf85d9c8b9a0c5d3ac08214c3da60a3305958a794ab9a0b390ac792e0413661d930ac9964d2ab9b1db53b3c976928b9b1e653e2687a34193e0a9f338690932a39b080105969d33415520ca906748869c130214ed212859b362da20a88a366c20043cca1de53a6698ba4fa120ca90aac90b36130208e10b8857336155209592a988869ae99b08013eb2857a42fc23d0cbc66d25342bd217e10f6499392e19b08010f32822a4194a734d050085f8413a25b4d0ec987ccc136640d1327256d3616e60af3055c85fe2e69b080124a68764c2b260b73057982604157216c90ffc8c3b42bd21e430f688c534bd01494d840087994165a09b30ff992e042bd21de50f6485b24104a21a704c0854744d4d5a4d8f99826cc81a221a725c054936d58a39932174509363b6a4bf4be26d5c34a89a0c9f3fb2833845de5544db6aa9913617f61ffb0ad587eac2df61fbb3db49d3a2a09b09dd04c692a34df1a091739465be36180215b10f3282594911a1d9105c882e9cf31a0cb1058a8239ccb1a17130f8985d9419ca6cf90516856d49749658d85da876d48319798d8e75827ac2b56166b05dd82fec3bf666c0a0c6c2594b51a0b15059c832c42b4e7369262490ba4601a6b44ad46da52497ea0ae6a546c2ed4d4e9728d8600856c42e5a08a30ffe8773c522616fb0efd856ac2cd609ab0af5827ac6ae271f4a446d8234ae1a5f0d37865823612ca6515058a92c12be1b0bb522445bc36119e1db525fa87d3aae1b1e653386c5c4c3e261765067298ba4f8c14b0d84b287ffc2d7e0827060b856dc2ade091f041f82cfc139e1ebf0ecf82514131a4e0d2e068a794165608533ac083174891215b5367c53836180215b104b287c54d8520bfb0ffd8301c2b561fab0b35873ac2f5617eb38fa57036bfea740d2efa98fd2e81b1fff224492c14881b15b5056f8257c2e1a51053e829ce942a961d93041993212bfeb09650ff285854162a35711349993a42fd663f51d9199b0297eb170d28829ce94d38963f58b9685d742dba1f6caefac30042b620bbb0fdd831ec2b561fab0b35873ac17d60a6b38fac5ac43d6217510fa889c92fdeb1e650ec29abd2ddeb09dd044f854fc2a4e14ef349a51bd6131a6a74bd7ad75548cd15af584c693702d5eb1db53cba52bd6a5ea0964b97ac3384d56952f584c99aaa2c5eb6fb52a3a92ad4d4ea79753eba9bad486ea0965044782d14d5520b390efb8284419223955056987b4c13a61d9304298294c2b2617b30f39876cc1416174b048c9b954455a16cd335a50dd6e8ea0964bebac25943a2e1ea704c982d143e72791534a48c032f2eb1e6505e282b24c92a796534e282b4c2da61ed331748764c2f26085305b9853cc3b6624d311b18869ad4eb09650b968228c187a0a3d0ff3832fc13260b4538da823f2e8eb1f393d70551d62cae58750ee18e234b8a9587584b28755c1326096522b28e64cbf8a65a517599b6d2df6b0965058696c1473267c852fe29769410a66da53ada8595c3aae179704c99ad14b34a6db58f9c82ce4874975b584c685a34d58a0b5f04ef83244fa0a5f651e515c6d63af6177b0ad587eac2bd635711b055bad612ca1d150f8a8e42c7c0166b58f078223cae620bf6ad5ac7e4419616ab5852899552956b6595315a9d6c4c92962b584d899654eb627b3504298334c3da60a330bf98302c16960b2b064882a44d7120a110ff08304415c27da90ef88764c125a09b30ae69efa4589d7b35840087e4c3b667d350bf48240c3a0609c914095f4d6165a1db30f1585fa417d21fc30ae49d0a28a6b1e6505e28b992b26b1db526425a4d618ba0cdd04ee948d4161a6e3504df97c542abd6e35a31a8755c2d1a0b5f0eda9b3528c6b5f15351a876d4b8a96a358b46876d4d22a5ec4a91adf0d42b7e5f150eaf5f0d6180215b1241a8764417221fe705938ea04177615ab0e758c48a906b6035065f97c543cbd6035859687c8c75020bbb0fdd831ec2b561fab0b35873ac11f60a0705f587fec14d63e0128ea857f43bfa095704df87f0c6ae24ed50515824ac165e1d9305298564c17664340a8eac260ce1aa1d5705af8d5c43b6a66d4a76ac56c412ca0c451aa959b563cca0965324a8223cd9aa3303060a831143e5e7be93e3499fa4bd01) (ReplayFast.packedGroup 6 0x153d062887eb449c60980acd1c76d4a34569a384b287c547cae3570a8d1dda8c176a09652d5187c543fca16151e2b5da8e161a168d1cc982d7cc38a09dead51d8a8cdd6a390b2efa9ab84692d62a3aefa8ea0285473fed04b25f28e12ca1fff0adb8264c18ed74a38600856c42c821e410ec882e44f31a0cb0a451c300412ca172d045192c34f4860b490ba487d2411920c87065387f5c116e1eb70fdb87e043dae0c770b1b87914132609dd04c697f0c3fca1615058a8d5c4c9d278c30ef585fac16460bab0b3587e6c180e3d8304b1874dcfd021f43056b8575cb67a70ccad11c56c412ca16f104929088aa447424d0e9b5888e10620b04a111c56c4114616f10ba885de42cb61e5b0ad582eac11d60bfb057587bec7b060cb1059185c8c8b860b30afe1c56c412ca08a3272193d0cad860a15059c82b5cb67a79c30b789550c2bd617eb0ad5859ac2cb616fb060387de4164645c3854189172f38709b10f3287424cc8615d70652822a4825a08250ab8820cc3b2609b33c6655b0e2b621e6504519c30c2b5615eb05fd85bc43a1266430aeb9e30c12c6415505f182b5c629a5b3d0652904b2f18709650a9282a0cc9d22912b861c259439d60cdb0b7d87ac4112a1d790b9153d0e2b62096532148575caa860989043285ac415ae1ceb04f596cf4e19a15ab0b35874dc17f61dfb1ec15550e2b6216f10af5877ac2fd615ab05d5859ac39d616fb0a758301c2d623d8305985390e12ca17510492952a2cc8708311f2185ac2f4870c0104b285cb4db0615950eca85abc3fde161f0b8f8227c169e0aef05a28264c13ba098d04b28228c176a15d50f7782f6c3fb6083b0ad587eac18d60bfb0bbd857ec164617231ec182a0c2bde09630b868584c2dfa0b392ab28263adb070965231e854fc2a4e0bcf0a77832fc3a2e15bf0fcf87914ed060b130b8a97e54176a6eb52741c76d4df697683aa9e9c9f4a7fa7a0305da8f95c6ae26283367c828b4dc7962838ad88799412ca690324419620c3de208250b78904b410ca1e4eac41c76d4d7125748a441c200412ca0b2d0419830cc146616330ec985e4c10a60a5304d9831cc2de61f930bb99d60410e652dd055c854643c9e0ba50f979e6c4434e1ec90a76857a42b3216a924425a40e136215b10f32825944f2e1dc50492877942de21ff30e849b9f43b260ce1119e5e80e13621e650f9182b4cc5d21d930ee283394104a0c25041982ccc3ce6088b0415854ac2d5616a313c9855c4c0060bb51e2b5800e12ca1fe504b2876d4ab12785506088d7b4161a1e4f2efa82e943e5e386d12d68277aa7fb1e650452855942eca6dfcaefec2ed4a8616dfd8400826c4165a4e7d0f27993f415a616d30f698764c2f2608530ac98754c106617b30465829cc3b667581278a854643f5a69310b8e82c7413020c21306483384d90a093d05da87bf47ef254fd85868bbcac9fb08010600826c42b620965059682ed47cae54311e2b824942de21d09373e85d8411c20ce10ab8820cc146616330ec98214c14a609b3063987e4c159675810439826049e2a0c210fd68b89c1282091d066487d4414aa5c4104109599470fa1e6ab73ec76d415214e7d8f3287a94134a0ca528de8200413620b2d243e87c8ae4fb080104d88799412ca0b2d0f9182ce43c9e5b3d30de855943d4a09a50652946f490fb0ad30b6987b4c3b26179304298564c3aa617d3041985ecc1196152b0ee9854cc14e61db33ac0855c49e2a16a32e66833843f5a174d0af485fc4163a16c90ea8826042fc20ca1212682f42a37b55ad328e586f63cca412d041283094f67a080104d882cb415a616d30f698764c2f2608530ac985f4c10660b330f3982dcc15e608cb13c98254c3ba61db33ac0855c4e99a5a41040882aa419520ce905448869c130217d10576823841382424d0aa85ecf6ab5a52dcad9ec79942eca0ce53a965ccf62ea22a6d0f9858cf62b620bfb0603856ac2cd61ceb0bf58e902aa7b0c5d1d409d6043f7608530fd582cac17d629e51ab8977d4161a1db52ed25b8f63cca17130f8985d9419ca4ba4a31ec2594168a09933bce8271c2bce17df0f1f82b3c3d3e09dd04c68297c9f3a1e65396e8564c3f261d93042982b4c126609b3063987fcc14661fb305da96f744fba082523ee59f76d5c216fca3eec76d4d7124348adeec799412ca15652eee87e3c2a320b393498963b2bbbb09b10f328259497021ea504d2940b4b99a1571124a9693419c273e5048e85fc4127a53310fc887bf4162a172d0f589370439d617230ad585a0cb9e172ddbe6e969b2a5bb1e65209682094cc397cdd8f328259415a616d30f698764c2f2608530ea9820cc2f661e7305858222c1196152b0a99829cc19561db33ac09f97416721f8f39ae98ba4104a0c2535f65cd76100209b10f3282cb42aca4f150f5282694b99a1fad0ab8892542bd2151d058e833842d9217f104c087e4498b97e5d840087994165a5f9d0ab293c543f5a2e030b648260418420bb506009be8412820a55041a941943b6a5588a62ec79943e4609a50bf085a8c19b20ca1064c82b4419c60ab10501827acfb2a2912afcec26c4f8da1e64a7cec76d4d9f1779d8ad88799412ca49ed0a7885f1c3c4e0b8705a382774131a798d21f691a742e261f130bb28339453ca6cf9051697a042a561d2b0595856d43b261793042992e9418e609733ac082ce4a39a1d86a34ed6a74176a79ecad4ec200413621e6504b282cb43e460b15059c8761cbc3a15650f5282694ca3a0ad30b6987b4c3b26179304298754c106617b30465854ac2a660a730ed99d6042ae216a32e6693c5419c2174d0af487eb42fe216c9058e87e4413020cb10bf082b441941651d8400826c4fc3a09b30ad98764c2f2608330539942a42ae17e1db91692e02bc3b1e65209682094184a621d330eda8743b2609b32b9692e02d43b080104d8820cc3ce663acb10ec200413620b2d056985b4c3da61d930bc98214c10661e7313c98254c3b6675810ab89d33410220aa90654833a4979221a704c082b4415da))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89f0a9f8549c2bee1ebf0a77832fc3a2e15bf0eee822e4cc96564b99f68755acc97404b2aa09c92c161a784ab525c79943dca6e3cb925c5cb488960bbb0ad58786c16360bdb0ebd878643dfa081d2cb95112e9096784b8eda9b3e473265cc4a425ce2348cc209df0b8682d7a809709650f8a8f80417f61ffb0ad587eac163617ab0fdd9aea43c9e556505868e42c7119638b84b287ffc523a4f0b0b5f8209c182e15b70ab78247c107e0b3f0b7b87514f9161f1536149022c3ffe390b0f2b5ba2e3c3216193b45c26846c49568b860082c6c17b66ac10f0c85864106a1fd5063d87f043b423464be45c7ffcc1161db52a999b3e4ab12488b056f99e94c11a5c653b325222e3ffe424d04af5422efb820b22b045c7ffc8117098d0f2b5fc2e3c3216193785c78a4fc094f0b8600825942e5a08a304c99e82c169217490fa487f5c116e1eb70fdb85d5c11721d45040c82c6c3e36089b0ad587eac18d6179b05fd85dec2bf61efd0b7e82af412c616130a899fa0416460ad7058695592f4170c0104b285cb4bee615470eb385abc3fde161f0b8f82e041082166d0ab6875dc11721d453bf95602e114615d505ed87f6c107615ab0fd5831ac17f6177b0afd9f082efe75ca905ed85f6c3fb6083b061d856ac17561fab0635859ac11d615eb0a8d8556c39f60bfb0bb58246c3cb616db0bbd87bac2bf60c9b0b7e8c0943c3217293379826346ae21eb105bc8a44acde708a326798258c2c26151315ce82c8c3a460a8d0f3c855e43e0a33bd0e98533ce2b620965045187a8c2a4a0a833f1485c8c151a15c30f0285414ca525d51044a57dce12ca172d0451905cc187a0a3d0be387f9c18da0af7047e822e43a8a1d7b05bd85dec2b560bab0fd5826ac12361f1b0fed945cc3c315973860087f54106a6e212b14545cef8e6098d0b2b505ce12ca172d0451951cc3ffa080304318318c3c4e091704fb87514fc5216fb0ad5857ace8e61556be39c7f54106a6e21052a85ca2e8e735712d7a551cef0e64872b239c53dcd5521f16bc39c2594b0e70b450ea287c5a90e709650b968228c876609c70af38768c29ee0c57045c82634cfba6fa1357087bf4117a59b30ad582eecfd526aa0a1d9c2594b16666b30b338265c12ee098d045c9be84fd661daeacd9c2c6c17b608fb0b7d87f5452266e210ac15face3b6a6cf921269e4542f5e56b3a8329d992cd6709653659822e4167216a70b3b87c5c131a608d0fbb85ddc2e1a5564b659df0248c42098d0bcb87e5c3b6a77a52126562ce2b6209650a7882c1c2d0e098d045c91882fe673c43044257cce11d273d304cb87ffcb6661e5704b28264c3aad5b338eab8315cba654b3385ed820ec2b560c6b05dd857ecf6d15d338fff950ccbc6649330f2b554ce19220a91060887f8411c20ce11b80524ce2aae16573c1985c5c172e1d973aaa578ce3ffe1e570b8b82c1c3b2e15570b2b9e0cc3cca62330f7282e5c176a5c32b119c2e5c98666c332e19c76d4a8e96c33b41982592986715b5367c91c52a8671fff0f2b960ccf06709dd05cb560ce3b6a5bd2b419db8f416725b3d064b540ce2b6209650f918228c3a1209cd0b78878b4124a52c90ea695f2412c55bd3b67c82e5c176a6fb4b9e9c30042e5a1fff3f7a90a8cb5a608c906438329c3fae08b70adb87b5c18ee7ca30b1b87994131a09dd245187b94130a15d7049b9488c12ca402d05f285f94d9615ad384b285cb411461fff32b19634c16da086306318789c122e16bf04c985e7c131a09dd39465634e3ffe5d5304138305c2ade091f041f82cfc139e57530ecf9dd4e131a4e0caba9c79943ffe7d5304c697fd4961a1ee52efa98fd48912608d22065f54e3ffe1d9eaea9c2594132669530470833843cca48a30eb2876d4ae916953a929856d4176a0aef0f4f826bcd9f20a912b2982c343d1a6ac4ab29c567c2ece096505a39562499d20b150fbe93d8aa4a7609321c982bbc3d3e159f04d79814c84d20bbb0fdd856ac3f561ceb05f59414c78da6612a829dfe4c3cc960538f3293e4cff270b0d245187b945de54f938ba78799412ca48a30ac787b94167272612e30886c46c82644d177950e4e2b621e65045182774131a48a30f7282614c9264193274987b14138a1fcf20168bab45de541938ad88228c2c9a1e4d3e7153a4ead2617c7353a55a4e12ca7a9332f69b24af5270c010ad8825942f2215a70fd382e9411ce402d212682b9ad927096535549122416720c8eb249c30042e5a15950eca85abc3fde161f2af182d3ac12715b1045185964e6261ec504e2826bc3cca09dd04c69228c3dca09852d16876bae627172d04519d44c3ada0a630be38567c13ba46f4ba89c5cb4b42609dd0aae8237415de1f6d05dd87eec2b561fab0e7582fac3d3e76e32b0992f8c78d95613aa7e9984e168e35712efa85d3ab4270c010ad89db8ce02673e30520873c4d826098d05a35b04e168e1e652451826142f0e79ed17799cd5416460ac314d65c04e180215b10f32825942f2208f105d392f8ce9461fe52451826143f4e402d18068bbca97c7098d0bb35cf8e1802172d3371856543b2a1fef05a79578cebc7098d05775578e3cca08a3245182bbc130a15d5061782f6c107615ab063582fec2bf60b2322e185c8aedc71e650f7296cf2cdc715b10f328228cc9c6164d0f269228c3d3e098504c69f38e125e4ce310d68bbca99c70ac30f189bd24121964e3b3b1912245de60965058693d8c3fca1615058a89a4cc9d25c6132268844a9ec70c9f0b8692c14153d67638ba782634c11a1db50fa78233c2e1a524ca9b1c56c412ca15eb060d85bc42f4a5428a6b1c2594162a5e951ab85958e3cca09650fff8227c2a7e152705e787afc29de0cbf0e8b856fc91461f9f0f72875943eca09852cd182ce43c9e1db5262490ba415a616d30f698274c3b26179304298294c3aa617d3041982c2c111608cb0a95854cc14e6164b0ba582844ab120c3533d182384ab2967a38400826c4165a1f231bc68d9942d9a1dcd0ae68323417a215710b518fbb42fe2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9650451947ec3d466dfb0492825e42c5216f11f5982502dbf70c010ad887c943ae20c092a648268412820b31049487d0ce93551fb84518258c13c66115135657bee12ca5bbb0ee282f94e9f609ab0bd5856ac3f560b1b04ed824ec2d7608fb0b7d82fac2c761e193e649c1eae9f708a33bdd82c6c2e361f1b044d856ac17561fab0635823ac2bd6085b0aad828ec12f61e6b0bad8576c2a761ebb0a7d85dec3dd615fb3e649c1ece8f61ea32abd9681419c2757b850882242aaf709b10ad8879942e9e1eb90f92875c43de2160906049532494f60a2f0598832943d0a0c213bd587c4cb7923c3d24028de5a94f70c010b968d7743e860a310fb68748c12820c1d04105d1ee2e5a08a304b187b8c13c64f490a7e826747739707ba7dd828441122176106708bc8cb40a7954a7ddd70a4180177bb8f328c0943c327fdb3148943a2b77709652ded856ac1356096b0af58216c3eb60a3b0e7d8d5c4a376177b0fbd87eac18d61f1b0f6d9ff6c114a0894a8ddc2594b5760895327482b6c2db60bab0fd5853ec3e3630252c6d87862b57709b10ad88799412ca08a304529ff6c2e361f1b044d82eac3f560c6b0bb58206c3cb6153b0a7d85b6c3dd615fb2f1d874243ae217a505328cef42b120a2f04dc8258ca992453b0ba783344178a1e850aa09deac508629e5196187cac19c21e530f19855c28a770c010b9687d441506094127a487de42b86764105ce82e82bc7715b10b968228c2de21ef12e1d87a8c3c2615130e91853f42fda1e350ac1824d42ea21508ae1dc3004136208a304b1859942ac65bc92402855c41022089104708a10c184246f904a05ff6e3cca30250f0c9cc14c522174f051782f143d0a625aadedc30042b620965045182dac39d60b1b066d875ec11f616fb181287864b1b61dab0bd582eac3f5614eb05f58d5c4112a52db0eb89ab6ca9920bc10ba88282455ba1e7d0a899bbe412c56adb860082684120a0b30a96dc30042b6209650b968228c2de20a6519de8258ca992611505e08ff12b1b708010600879942e5a7305314885d3c8ff20a2f0f4282f143eda0ca53bd5824a43e2629e504a0854ac3a561f2b06108764c2f261e531421824cc2e661e330ea082d04caaa485aacadc799417f61ffb0ad587eac163617ab0fdd8c0943c326ba915929cc14c522158f0ada85d3c145e1e8505e283294c4b777ab0f898a7942a561d2b0f958764c2f261e53049985ccc3c6672f5242dc26c4b792157104088e1b280b70b970f32907ac2b1e0a392f7582ddc7d7a641b1ab89ce6c17f6781b0ffd5ce6e9436439b0ad59526a87370c010ad8825942e5a08a305b5873ac1636159b066d875ec11f630250f0c8225418520a29041491fe43eda3d010bdd87eec13420a6905d587eaca99208db0f4d8334416321d7104048599451da1e133a4dc560c3a45549b84b285cb4114609ab054d8216c14760bbb058c8c2542e361f1b044d82eac3f560c6b0bb58206c3b361e5b0aed854ec29f616db0bbd87bac112a611b388d87a8c3f4a1e130a89826e43a4614fd0bf68560c2ea24104b88dc228ca6d60962b08dc30042b620965045185bc414ca33bd04b1953242d7a28ed0ae0977e419a14a1b8ad88259411461e250e9282c94b3d616f104b1856d4ab12501ab20dc57ac17d6781b8ad587eac163617ab0fdd8c252a03763eb0ad5826ac15360bbb058c8c2542e360bab0ecd828443d7a39dd044887ef42ec22973042c58fae16d61ceb058d875ec11f630250f0c91fe418523d0106688facab3d742a93e3587864612a17991a5982eea83d742eb3f75c2ddcbdd721830eda974aa9dd709652735856d46efa55892b1587514bef27fab0ac78283c172e42eb9d0082c6c2e361f1b0ad582eac3f5615eb051d82fec10361d9b0aed854ec2db67f6b1ab895daafed70965045182c9412c60c7d1cee55dae2b62096504518225418ca086504b185bc4a6d716bd27d458dae2e5a09ab0ed5829ac2b560bab0b3582c6c2df60afb063d8c0943c320c690fd487db4103a0a1d04949e7e42b864f48a735d59ac3b6a562aab35c25943a8a1db52e959feac141e7c6b313595594b1f1626b8f32828e4b1f17c6b858d87c6c2b561fab05dd88652a8d77e950400591ae3cca0ae50f7298912b0d75e150fb65a1ae16821e50a435c54443b321e9904f6874f280d729e53a825feae3cca1e39367c97d129f5737231fb95deae3cca2ea33e8259eae3d163b7d04c55eeae2d3e1db505cf82d9c12ca43ab31d5c2d14172d43abbb559ecaafb571d8704c38bd0c51854dab8f32878e414721ff71d0085a3af3570b1b0f8d8226c2b561fab063582eec2ef615fb30a457aae2b621f7104789caaaed571e9f04d79caac168e0b972d55dac54604a44ab0f0c5caae164e3c6d358a873ac13d630250f0c856ac2cd60bbb0efd9dcaa89570c0122d49dcac2df61dfb0ad5859ac135615eb04f58d5c43d62768b0b585dcaeeb52172cab95c762c109664e917ec5ecae92564d2b0ea3873bc3d5e0b77051b8267c43065d2b8fc998e24a2094d2b84b285c34172e09af0bb382d1c3d3e7f69054f524aebc560b9704d785d9c168e1e9f3b3c578ae39de099f0ea394e54ac5708010f3282ddc146e09393cd285d9419ca1ee514f289f74c5d20c910f9587f843ca609810f199ae2288571fff2aa5856d4a0565fcb05da82cfaa0571fff148e857dc3bba1ebeafe5c7ffcb7960bb50b5f856dc107e4bcaa3e5c58a410d20940ade5c7ffc176a091ea5e5c799412ca1fff2565874542e2a0bb504138305c2ade1ebf0b7b9b0a417f61ffb0ad587eac163617ab0fdd9aea4e60a1e190b0c8293c139e629105e2874bc194a1e8513ee90a1295971fff26a590b2c176a156ea165c25943ffe0bb504138305c2dee1d45204599d2cab125532ac65c30042b62798d2efa9b52c3d62734b0ba887d44e60a0941058d87f44f481674b8fff8257c3ffe170d0f2b9823415bd734b84d585eac2b561fab0b7d87feccd816d4baffa85ac29a971fff05da87afaaa9709650fff98e2c18ee) (ReplayFast.packedGroup 6 0xaaf0437859bc2ede53d737eb97f5ce66e0977045c98ade176a60b6a15bc20042a961d4b0ba58764c2f260a530f4582e2c13a6251519618a10c16821f41047a582de2e5a79ab37d094b5c3c321efb0afd8faf417560c6b048d820ecb2e6161d041a5ccde12ca4337256b87fda866f0bb50f3282594846e0b15059c85a3c430609970ac982e4c3f260c532016937043b26179304298294c3f9e0b230ff985bcc16561f7304c28329411521d8314f29a69c15721ff8a11bc7994df421daf04cb900b43f9e1fa110c182614ecca6ae12599941943dfa154f2e95824f416222d5cafebd8f8412c96fd78f3287f64cfae093904bb59f5e12ca1d450f3285cb43c724dab24eb87fdaa7af1e6504b285cb4132e0b45236b87f64147209390f1c85a3c12ee1ff71d009275e7d7a0b1b0b8d82c8c2b560bab046182eec3b361f6d065e828a43f3146d7b56b87fdc802e442ab56bc259495af1f3905da9eb82a5af568b1fbe9aa8285af0965204b9fa5c3fb20b15048a87ce416725d950eda9035ab1af088704a387b1c178e162739e98261a81af1e653b2b831842a0e088706238251c3d8e0bc70b138761c130e5f330bd08860c160e36750ac987e4c3d6216b114f28764c10a61f470fc8878c418e608f30ff98552c3f6649a90bc3892b4130a3013264b5d95e180215b1262b85a443b220b9104838229c14ce156704f385f9c3c2e5497065899e5a98af4b050f4b99e5c3a4e1d0734cb82cdc3bde178f048782ed4caca5d890aa585d2c3b260a530ac98274c85d16797840085e843f421597058b8255c10ae1d270e838295c112e0c9704c08d9d42b260a110ec98e5542a96555516be5a65e2b2e0b1704ab8295ce42d619784e59d7e42b957e9784b29685c128a5696a74bc2ed4c5e976978b2191002ad2f0bb5045192024491a083505dd9781418aa15ab0f5185d0c11f616fb0ac18548a992f1787310b82e1aa92f5f330f535925e78da0b26a24bc79942eca0ce514f289f74c5d21f2b17f2951aa812f09653c8b96c5c122a08b90abe99e9441b216a70b439d992b62f0965330b9e85c2d4e0bb52404977f4ecc97d178ec582e2c3b2617930ea598c12aa2f1e65051c878e4fb55791784b29b85c122a08b933d285a9c2d0e0bb53f0bc923460027664b70bc2594cc2e6a173d0b85a9acc2f09650b439e85e3a8a5a1785da9f022d42f0bb533ee5285eafce0c9eb90bc7994efce0896b10bc79942c727c178f3287c8c178a69a705649e69c14f216a50a8c85a8c3ac67c48a40bc5a942d457017856990d2419c20a90a00bd7ccc3fed7fe78595901aabfcf1e650f1c9b3e4f22977e78b1c97ccaafcf179f3233857742aba426905dd85eec3f76087b063d856ac17561fab0635859ac39d60a070e8d8756c17d61ffb052d829ac3d5e0b9f0f4f82d9cddcd7ee78a96875347fa16ee78ea38267c95ce1e65049c8a5928dcf1d9304298552c14665648a573c2ddc12ca64e70b8682e5c135e176705a382a7c168a357125745939e2d3e096531d5873bc135e176705a3828dc3cca73670eda974ac43064cc50bb2833943dca62e92bf485b34900a546aa5b3c9f744305736784d8856c412ca0b150bf2828543e720b3905078563cbe6621830ac987e4cba560b970ec98214c16224ae9049987fcc2a960a33059582a7cc3d229e53cd3828bc9daa1e23379487ae4a06615710f7882d342fe216f136e487e447d65646784b29c69c3fb20b15048a87ce411721cef04d785d9c168e1e9f051b8267c3d5e169f0ea382d9c173e0b77050797ccc430615930fc982e5c3b26085325828552c16560a9f14f285c3496c979a7937687992b34f0ca50ffc5a69e3cca1d8530e45c69ef7560b0d0f4f873bc135e176705a3828dc133e1eaf0b4f8751c16ce0b9f277582594c7561e65202d8283c3c720b970f4682a7cfdd6172d0451823a4b2b668272aa0876d4a24e5d273e9382eec2f7615ab05d582c6c3af616fb057d8c0942dfa1efd0ece8544c12c60ae327a4854142b857d27a1fc9249aba4f096513498ac942b5615eb1ab8822542db61fab0f8d9249ed75277bb0ac75449e1146542705dd85eec3f7615ab05d587eac39d60b1b05ad875ec11f616fb0a7582fac604a1e190b7e87bf413c6096336fd8584c86515427ac138563c6c822d1535d45609e87f277bab413c56c412ca08a30ada95624ca0e165931b59e51c17ca5ac70f51854943dc609e30b929071cd7520b1b0f8d8226c2b561fab0635857ac10b6155b0e7d85dec2bf616f10f5c853f49e92087d0ae187ea4c44541c785dd85eec2b560bab058d85bec15f6302527a4831a4a2295ac784518258c18fa534730638c094d7520bbb0bdd87eecfdf215ab05d587eac2c521ceb05ad823ec2df614eb05f59b7eac18f0b1b0b8d8226c2b560bab0635823ac2bd621d3124b85d6c29f61eeb0afd858a4dbf553478b96878649ff20b1b0f8d856ac3f560bbb0bbd87db4117a14fcbca3c259411465e4704b1831944d266ba9058d963a43e355e4784d8856c43cca0965059687ffc2ac64d870f0c82c6c2e361f1b0ad582eac3f5615eb042d8796c2db63571044a82294174a08650517826e42de277a90f7885d3cb7920bc50f4292014ef56157114f287b442a561d2b0b958764c2f260a5306398772c2e66087305448546490d54d8784d8856c43cca0965066493c1cd7520b1b0b8d87c6c2b560bab0fd5857ac10b61e5b0b6d8d5c4112a08a505d282194145e09b90b7887bc4b79248050ab887b44ef52174f05e287a14ef5629e50a95874ac2e561d930bc98294c18e61733043982a242a3215110f4c53c1e1802096505dd85eec3f7626930ad582eac3f5608650e7582c6c29d60beb1812821a4d5b6094105e095322ca0f0c010ad8825941146158f2f7d82eec2f761fbb063d856ac17561fab0b3582dac39d61feb058d82d6c19b6093b0ebd823ec2df614eb046d855ec15f60beb0b1d829ac604a1e191ab899fec112a5e3b04c485e943ae20a652a648258c1782611506688570c16f21d22b3fdc30042b62))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15ab0b3585bec180e66c0b42fc20043cca1fff04f59e6342cd609cf0efd82f143d0a0b233bd594c7c3b061f1305a08294450865bc90b10824841819439fb2cf873ac13d615ab0b3582fec3bf64954b2cfc5cb42d626e9f0ad582c6c2df60b2314898330c3a0a1f6d050e82862dd3f09ab0af593b52ed3f1e650fff9c27c3a5e16b9324f8273c178a0879050185c8c2df61dfb0ad5859ac135615eb04f593b52c93f0c010fa89cd2cf31a0941051885ac2e13f0c010ad8879943ffe0ca5298f8273c2ea21f5139a59e634128216b10fe882b442de232ad288f54c7e3cca0bc53bd587c4c53ca152b0e9587cac3b2617930f29824cc2e661e33242d83384caa9511f8f3282c8c52261d83050182014140a0ab90ed4856a4178a5b2916ce5687e3cca1fff05dd87eec18f65df50ad587eac2cd609cf0e7585bec17d60a6b05e287ac42d620b23148993b543f220ad10ec18280c3a5e0ca50f42828145b3a1da90ad496ca2f7df218304b287ffcbe66170f0a9c95594149d43ef8e7587bac13d615ab0635859ac1776083b0efd98fd4a1164e2eb4f7df05c178a0ac913a9547be3ffe61ef8ecf98234ddde63f4af77d8fd43b3d6eef85dd8eab46f9176ef8600825942e5a09933037832542b2a1d950f238551c12ce0837065785abc2fde1fef050f8587c163e171f05c0859b43b6a6e6f0fec82c54122a1f39045c832e4181e1d772f998765c430675e30577827742faa0bdb0bed820ec2b560bab063582fec3ad6153b0a7d87bac2bf61eb114899c8a43dde5d2b0b86857bc176a3d831379979be157a1582b737dec54c8dd4e6f8f3287b9413ca4496b337c259411461fe50b0a8d5c4c9d215eb0bf582c8c2e4615ab0b35875ec180e1efd3a1085bf2c8df096528379a1bc168a1d96b437c765c15de098d2c05541be13ba0aeeb037c228c875e0a630b3185f1caf5e09dd0acf55ebef75e165704c68567af75f63af0b2b56ebe3cca1e39051c82c3cd45e0c4eb1d7d2a342b3d43af84b28228c942e09dd3a9782e343cc616c704e387b9c2bce17370fd782fbc17be163f0f1f8315c168a098d285794abc176a7ae1305b991cc14be150f13de97bacbe6552af84b287f643e7208b90a87853dcbe6621830ac987e4c3b2608530aa582cac53ca4b65052f542be12ca632f0fec82c542fca1f39045c82ce4525a0bbb063d856ac2cd60bdb053582ed4ecca21acb197c86b4176a6fa12b59574be3c32772b0b0c534be3fca33d2ba97c5cb41146622f0ffe8318c3c4e091705da938bc2aad512f84b287ce44e65412f84b2822e43c3227332cb9538be12ca0b4504c68a44c2df615ab0af59d1cad45f0c010f0c8586410d23642b117d56dc885e16910a838319cc85e51cf0e93550befdce1d2cb217d7f8412c9442fb7e783184120e08473fe7520be3cca1e39051c87a1cf89e1586bfe7c2594e39e1d06b7e7c2594f79e1ec704f3821bce39e0856bde7d8f3c2e8a0c47053382594e39e1e96b1e7d573c110e08a705eb9373adb9f08311b945373e162e71cf04b25573e12ca744f30e782f1c2fce166f052b9c73e168a51cf85da9a33ac39f096524679e1ccef6e66cf04cb825dc131a6e76b367d2b3c2c4e09570f7b826349e1d4acfbe6787f64949e1e650f1c9343af99f6ccf05da962cad99f0bb534678565c3e2e5c4f2a189343ce70a43b2b467d358cee1d48cf8f328259411d2093923a78291c2cce0aaf0bb78265c802e098d256b51d3e12ca4d4f058a824543e7269972c6b82ed4ba9e1e173b875753eee1e15672a4b5353ef29e094714d682ed4d4966f14bca7d431410021e6505969693c2d2a1e9504ca87c04135a09ef0acb8d0c4dc2a6aa90f72856d46f895a4fb9278c3f4949f0bb535545c93e176a6a4b257a93a0cb8657c4fbe358e802b89f09650f9c98e2c976d744f8eda9113aa89f0b1b1fbe90fe2889f080104b282cb4c31e0a950b4a87a54132a09470ab382abc103e151f04f78565c168a098d1c64831fc2dde2f4514f28d4e42a561d2b0ff285854162a1d930bc995caaab1f1f230fff8222c3f1617cb055a8c36417ea0a111bc95863e165a1f233d87857f417fa17fd0b138785c2ede08ad0b6f8259412ae0b4504c68557c62da4f0f0f7b87e84430615930ec98574c11e61e0b0ec58552c3cca16cd0a96821543dca3ce705da90dd48a6a1f0ea787dd6dc12c9770f84c693704d5c2390b3bfb5ec3e3cca610f0fec824e43c7209653287961ccf76e4d0f04c6973e29a1f0b070f8b99114112d650f84b28291c2cce09770ffb87514176a554139c25843e12ca617735fb9e03c4306159305c987e4c3b26179304298552c19160a332e0782d14d81e166f1756974aab81f7ba529fb5b03ec81e29ad180682ed4b761640fae959c4c411bd780fadfb9e1ccef6e73b721fb91fdc2d0e0bb535709358c72164dc13bfbdd704422639b1047e51fde12ca08b92e7c56fde82ee0964b5fbc2c34131a43f729fbc860c14ae5d2aa1fbc200413621e6504b2935dcf0e677b7052b87e5c160e1f1705da822e4aa827385044b85b34ab1248053bbb8552c3a961d930bc982c2c1116152b0a99830d4b1ee74f704488cb0c182209810ab882d04dab174f78400875042a220981049082ad2b1ef080104d8879943e461d4d05a685a8c2ae215a506088a0f45899777784008799496ca162d16be85c4c2eca1d2b124a85e4c18221733044899b343a820980a6bbc564c17261f932e958764c2f260853046f8552c19160a333898585de94ee4e76a0bbc599c12ee1d45373bc22e4d4ed4e7784b291edcf0e677b70bbb822e4b9f26a77852398ada94ef096510c191edc2b261f9304738764c10a60a4b0aa5828cc1656165f16be832349f6e0b450ed7825943e8e0bb521ba95f04167223b4a7dbc265ceaa977b784b285a9c11727bb6a3dbc26342f2d7bb78b5382c9c131a5eaaa5dbc8bb412c973b784b282c3461fa29ad0b868bab4601a1f773adbc22e4b55555b78ad88259411460a8d216b85d142d8a1ec504e285714108e0a4706338599c17ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76ef045f64b0612420a21055a68b0612cac2c18f8aab904d851fcc1bb77854fb798309653b77822e42bedecc1cfa082c6c3e3615ab0fd5826ac17f6177b33ca8d903498308294aa0713063ff62af133ca7e30617b60c3b0ad5859ac13560bbb064da5903118333530f917c30612ca15450b4687ac321831fdb061d87eac2cd6177b064d8d2937e831e03225477d0618f63a80cfa0c5cb43c3216190f148850b1e830c0105dd831ec2b56166b058d829ac2c3247cb0f0c7ed0616a617530ec98214c106621593a8272d06105a21537f208e8741636089b0ad5831ac135615eb055daf5066ae2158d276a67506180216190f0cad50414d2162914006d506fe16172ceaa0d395416599541a15487864cf2a7c6ae2a0da1ac100185418600856c412ca21531d0e87cc42ea21f517f2082c6c2b5609ab0af5825042de20a690bd28a65bfc83172d18129bc2c3c319e419d40892b3dc831e2104c06b90617f63aad1e94639062a061e030aa58764c89519641a42a9cc13cc8309ab1441856ac2c620c310e758dca43d619a41858189e9c7bc5aa4190c1951ab948375410ff9629063cca3d3d0fe289f73a48376ef065f649063bf21de8f120c7c8c3f06a0410b516090639d616eb0ad587eac17760bfb0bbd8ea047c022280fa20dbbbd28823a81375a6510655066eef1d4089eb3888376ef0a93611063f8a16a2fc20c860cdb49b841bb77856fbb083098d297f825943e2a6c290ffd8301c3f56166b0bd585fac9da9a04185958214c3f2621830ed982b2ceb624340f7c0c7994165a1f230ac982e4c3f2616530ec985e4c10a61e53051587aac165616cb3ad887f0c12061d031e9e85a8c3f5a1dcd05528e54bc703098d0b8b68e062a560b2b0ec98214c14560acb70c06760676266efef6c0f8c043cc9ad818e818240c165a1f23042185e0c4afd95818fff9a69c2b9268c8e2c0c7ffd53021d9efcc0c7ffd89021fc6ecc0c7994127221833c326a606edde1f9ee4c0c552c16961d9304298232c3c56e181bad88308b4303152b05958764c10a60a2b0565bea04eb624a28d740c200413621e65064082a0414c216610bd8b120411261db54d407ea06165a0acb21b29caa3350394810543b3c0415a616d304e98764c2f260a530a95829cc1296174b0e968751ca862544f39c287a1c905e1e190664926a45d6a1f4cca40c79942f0aa481c24087993890376ef04936120612720891056987b4c13a61d9304298294c1196152b0f159caa42e9675b15040d81541845c0818600950c49012544f041a87f542c320a55331073c06905e0890c780c770d3c02f5010600879942e5a4eff0b2482d242e921f070f9385f5c186e1f370b5b85edc1092c301040c85d5dc6030939377f824db86031f1b044d87eac18d643554e80c228c2ef61ffb0b7e949843df9f5018600879942e5a08493b7785924169217490fa4823243e0e0c870f938329c2fae0c370f9b85adc2f6e1d810fc0879b42e2e16375700874dc2e1a0936cf00d3bfddc030bb50b1b6b806ccdefa010bab8206411360c9b0635859ac2bf60c3b580087f53f4033b130eda87994cbfe08d7397f87e8443060b930fc985e4c10a60c8b0b85830d48ffe1fd50f2aac0042df609fb0efd856ac3f56166b0af585dec13d616fd0f7e85ac4137a093d0f18830c42d6a15d72d1185444130a2d5d0f6b6c00611461723059185d0c2c1a16b10e7585bac2b561fab05fd85dec12c60ae30f7e51ffe17b617db0fed820ec2b560bab0fd5831ac17f614fb0bbd857ec7b061efd2f3785c8acbff09650f5e944bca54a270b04f09355416f61eb10f1282eac2ed60cd0b77fc76d4b17d4eff96529dbbaedff27ed3eaa8575acdff09650b9c9abfaf5ff09650e9c9aea2d5ff20950b0c52bfed3de1e64b97fddf9c3cc952ff8fff8257c3cae7cff84b287ffc168a475f39bf87f942c2a3571327489a4c2bd617eb0ad5859ac16360c0725bf9892415be170d0f3287ffcba5e16f7049c8767cf17e6ac0a5bfc7ffcbddd737f8f3287ffcd77e51ef056f91efc15ca3b130b7b878e41472170f05278a4743ffe607f1d0087ac42d620b1b044d87e4415a25b3f0ad5831ac873e09ab047585e6c39f60bfb0afd874bccd820b2314898e6c4139e1d8305019a1fc10a67fe70ada9037c3b3d687f865987acc39e61ef3301f581fe39d61eeb04f5856ac18d6166b05dd8226c3bf65d2ea3dfd1afc18ba73bf148e5aefe3ffe170d31df5cefe3ffe43bf31dfd87bc15bd43bf8f3287ffc3b3e63f505dd87eec18f65df50ad587eac2cd609cf0e7582fac14d61d85276a874bc3b6a5d2b3ff38214c3b6621833df451afe3ffe4b05056f85c34d17e1ceb0f75827ac2b560c6b0b3582eec11361dfb33af9f54c87de78bf8ada962feba566a3eb45fc7ac42d621f910568876d4ba567fe70429832cc3d661cf30f7982b2c3ffe633f0ecf56cfe18020bbb1e92856ac13425928b19fc30043ffe593f05dd856ac947e0b1b10c185bdc7a4a09a10b0c564fe3ffe7e3f0ad582c6c2df64a3f10c199d7afc7f1fff04d5823ac2f361f5b0e7d82fecdd3e1d2f391f9a8fe43064a3fa73793312e47f0c010f3287ffc2dee58cb04e787a14887e15fb06358226cdd15443f85918a44c73621d830501980fcedbe5564b01fc30042b620965045187ffc149e6ba90b8d87c6c17561fab0a7d85b6cb3be0941059885504677a08650f44877143dc62ad3053c8560c2e3208ed0be45677e18020965061082a84134217d9045283194140a15c3048e82ea2edbf080106008799412ca0b2d0b9685964194a0a050f94876a42b5216190fd6826043e3608ed0aa085d043f561f6d04a08b6742db60b430fe8877145e5140dfa6e0938bc16467dc1061d859ac19365d2eb3afd74bc2ded475f84b287f64162a51ef0600856c43cca09650fff82b7c2e1a1db52e959ff9c10a617730e7987bcc18967bef0b7b85ce43a72170f05279f54ca056442b2d0f90e7c3a5e0ca5342f87ac42d621f913b4f87a14139e17510fa89cd2c12821fd10b78857ac2fd6) (ReplayFast.packedGroup 6 0x1d93041982c2c11160c350eab9a68d404209df0b66b8e44a8d61e39051c8223ded821e4ef1c8c200418021e653a7bbc4441302154104a0ad6447c02a9910f27828e4eaf5b5918f329513ce70a16190447821a43c72757b0f276e6463cca0ae50fb2a7f84a8d5a99185fd87fec2b561fab058d85eac3f767afef0c8c2004165af491065b824042e020aad0ad6828dc42ca1e6504b282ed56a220b170aa29a68d40421e370a9b94415f6828a91043082e14c8d667950b6b62a4612ca1fff30cb8f78c12ba154b05a5a69043b2608530b6b854ac3c56164523b299e54c06209d6fa48c2cb43e46c7110fee820f4133e1ddd05da8295c100209b104b285514d346a0210b2f8237d884216cd18dc854b5004215550aa58752c14220c1104c08764c2f26084f04199f6a42a6689110ab885b3c10a26554e388c2595d422a5110b4285914108a1fff054b85a5c2f2e0b0333d59865cfa2e3de34d208552c16961d93042982c2c2a561e2b061a8208de0c2c86104ae6d4462f561fab0ffd8f804bbf9a5118f32b244562220b850ac282a5c172e169705daa1f8392231ddd05cb624471e82ecc0f888e4b041001b1118bcb87994a20a6b4505cb82ed537c21cf533d59f45cd22a3de3128a8552c16961d930429820cc1616152b0f15830d559c20a390f1c8325dd9c20896f508c25942a8a9210e508c290c108616b90fd685bb5db819211d9b082ed43bba69a350109ab143cca9be1057287d94170a158553f094415682309b10f9199eacfa2e3de3251f8552c3a961d930bc9820cc1616088b0a95854cc186a9fe10ae68d9942d9a1dcd0b51894542ae21e0322a490adb3fc3080104d8963dce9ee08911961830441302157105a085fc34fc31f4f0b17a1f8642a69d4134948bdf416359be1840082cb43e4667ab3e8b9a4546efa86e10bda8c45410be48050a969d4142a961d4b0fa58214c3b2617930f2985dcc39e60c4b0f1582fcc1616088b0a95832ac2c166e79061a87eb4ab1ed5410aaa877d414864a550bc1826042d720a230b51853b52dc2546b3a7b8d10c11221f4f050883045498235af0b0765b863cca0b6504728c34cf0a986e18f328f78c2a961d4b05a58764c2f260853041982c2c2a560cab0f15830d549c225155670828e43c720b8f0f07bb38795823a00d670c2cb4a8d6bba1783087eb42a060aed49d0875d349c31e65059687c8c2d9af9c1783087eb5aa8215030a7682bb42f0616a339b287534cf9215f52fa485594f0a9ff618f3282c0c178a0823052195aa35ec30a43041173d8613621e6504b2acb04173e089345e08214c14660b4b0a96874b4176a09570aa29a68d4042155f171985b7b66c309650aa2bb4857a42956162c09bce4173e8d610f32828e43c72158f21758283b1ac31e650f1c8283c3d7a8f20cab0e748589420b9f051bba5830ac31f230fff856643d321f630e9e7a5878b021dc344b07258741020a22c4b0c283dfd425fe771d08327c3cca6b455dd0a29842e9e0bc50581b3985dcc30a2b3afc878ab9cc30b2d041187474165a1fff33d59865cfa2e3de304ae8552c169616ed0ec98214cad52152b64306298612ca0b2d0b9699eacfa2e69151ef18552c16961d93042982c2c2a561e2b061ab3e85e0c21fad0476b55043eda1d836430828bdfc82e9c10b3482c6c3c6215ab2697a150390c3d061052189453e0c30b2d0a8eafe83a0c30b2d0f91b55042a060aed0fc18e5843ae9bfa1859687474163a08230f01892639f431e6510a9a3d04145e158f0652828447fbe08910ee6bee8611c22c4cddd0cf78c2a960b4b0ec98214c1066152b0f15a23047dae93a1a1c4963dbc7430c010ad8879942e5a08a305c2856142e9e0a2f10a9b2d05bd82fe410f1882c6c3e3615ab0fd5826ac2bd6097b05fd85dec6ae254c942a087d442ea21ec304e1825042de209630fb6829a4a3f23d6cff50c3174c4520bbb0bdd87eec18f615ab05d587eac2cd61ceb058d8756c17d60a6b064fb4a847bc6154b05a58764c10a61e2b05118308c2a06bf40e950c30042b621e6504b282e142b0a174f0517ba7043c6254c90fa885d44128216f1053485e94c4461fe90b3c89a4b894317190f5eb1604146e0b9f47908e774f22a09bd2ac48ddf4193e08011ef190bac2a96158f0ec9828442f661e730448824643a82ee41066c63c863cca0c5d311482eec3f7615ab0fd582c6c2b361e9b699085d3c170a9a41064f6ac86ea0a08530f158308d5b020a22e990c259410525df90f1287fa416321ed913496f4863cca089362c067486de72c580f690c2594162609931f0082fec3ff615ab0fd582c6c2f561fbb31149ce44cdfe7aff0b0c878643e520cc931488caf4537ae12105869bde3c2431e65050785d3c145e1f9f0ac782f143d0a0ca50ef29c214c5d242b10ff98202c2c161d930bc98794c2fa608330579854ac3ba60a7304a587d2cf49246493bbc6c8863cca0bb5049c8259414ae69a36010b90843c8a16cf6a1083175e8420a2305818597be8430a2b1dc197f13a843a82120f28237bc843a02154108237b884309b10ac987e4c3b2608530aa5828ccb789a8218b668c6e42a5a80210aaa8552c18221d931f85680862d1af440e010c22342cbd80218a968c9046219bfc1bb77853bbbf8376ef0a8b67f06128216293c906bf063ffe0abf0b5f87f1c182e15b70ab78787c123e083f059f87afc3b3e1e5704e782634eea652fee5e0c7ffdad818bc1859687c8c2bfa1dfd045687ab45d29a3c18400858842ba183c1bb7787c7bfb831fff0b24826dcedde0876f6e0c79943e460b03041187ee42f068440eae0c79943e460a43041187fe43c064816fce0c7c8c14460c230f0190393d383082d65a0988a417761fbb063d856ac3f56166b0e75822ec17d60a6b5ea06fb0615aa0bd4ef60c73ac3dd615ab063582eec1136fe40fb60f2b04d45db6c1b32a82cb3ad8317d704b79dbbc11dda6c1860087ffc1882c44104136eb063cca0b850ac28253d968217cee560c2c6c5efa7c6af960ddbbc127db2c1bb77826fba583)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b104b2820b43bba622905dd87eec18f615ab0fd5859ac39d60b1b066d822ec17d61ffb05358d5c49daa3e01720467426100209b10f32af7c414c216614c8482b9411220ad304e98764c14a6152b0ba5926a42e8d9909d7048799418ba1d4705da9a68d4042ae8104638f8042d9aa9910a968561c2e960a3905298274c1121ae098f32ba82411221e39051c87a1c2b0efa091f008751c3bba6444fd04c7fed53221fab0fdd988a3d4130ad30f698274c3b2608530529854adc01192098400826c43ffe16810f4085a443d2209910ac8829c42ce20c670f738779c17ce08170b0ba2023c813158d0f18953243ea2175104a085bc414d217a50ff4825e4112988098e93825942a8ac0090eee82d9bc0131e2b0ba5b258380131f2305b3a29442d1a1f670673914142d9a152d0aa58752c3b2617930fc5854ac17161ff50bc1929542d461d4d0bba66fc61456162b0f158764c2f2608530a958252c169649a9187968fc63bba1eaee1f8c5e7c2ecebdf0fef8c2ed42b3dbdf18ad8879941146cab1057885b143d8a09c505eb82abc2cde176f05b885dc41746bfc10449ba7c4111a1daef4f8c770c71baa77104d585eac14d615ab0fd5859ac16d61e1b058d8596c17b6093b045d85aec3af608fb0b1d831ecc452a6f104d7a6bc43b5da6f18f3285a14170a15850aa7a75043f9d9af184b285cb521e20c55052a87db579e2ccb10e8a878642c3217290ece87af439f9bcf18f32825942e5a16454ea0a7d043c3216194db887f3c2d1e08290fce832943fee1fd5041c85a342f5e7d053bd58552c184a0a110b668764c486990f184b285cb4105a0bd5041abddc43b1a15456cb8878642c32154f0fce8b7b3eee3172d0faa87db4146a08bd1a9369dc612ca09af0eeeb6dc42a8a0996edb8f2dc4132d9b71862a87a0c11a208f8e5b8ebac4180209650488b1ec42a9ec6710ac082955b2e20bdb041d830ec2b560c6b0b35823ac17761eeb064da43043c3216190f8a82f04c522f0c1059887cc3b2e31e65059687c8c106a1daf0b4682c0c2f5e7fe73e82aac8410a6154b0ea582b2c3c561d930bc98208c2a560cab0bc18210c2d461fad0ea687f1429da0ce2e338c3004105a0941563882c6c2e3615ab05d58556c14761ebb755887f3c3b5e0ccd051a82c0c7bc6f0d105a585ebc10a60a4310316b1c618021e650b96878642c324dab2f0a821a414d209a10b4787f3c194aefb10ad5828ec177666ff0fb687fdc117a0c55354882f142fb642b105d5855343ad6153b0af08bc8bdf63096505b5873ac3c360bdb3548833442e521f310f8a9ce138f630801060087995f1821daf28829ad154b6273053710878649b569d4147a087f54105216290fe785a3c2d1a1ff704a0832942f5e42e906109f41450861d411fef820441121a5b1841682c6c2e3615ab05d5828ec3d760ccd051a9a4547bc6f0d10aa58752c169617af0ec985e4c10a60b0b0a95832ac3c56eeb1861aa93835d630c010f3282e142b0a154f0fe78854d2c820b1b0b8d856ac1756155b0f2da7f05d5630a69051882c13956315b10f328228d6aa20a4d04a685cdc17de0bdf0b1f8768df9821dc30449bd5445986d0b0e658c30042e5a09ab05358a25c2b56166b0f5e822f43c360b1b05ed875ec18f61f6d0b7e876742b3a0c192b1482f53a1630965062b85515fe621e9ee058c7a2c8dce098aff98c30043cca0965059682ed414be6b45786887d7cffce7d0504298552c3a960bd30bb9873cc3de6150b0bc582b2c2b961e2b0ec985e4c1616152b0b55832ac186af1d153e887eb411da15036b18879542dea09f56aa085f0c3aca1f6505c28561567a214ed0567824bc2cd267c97c60a7504664e0bd5058d87c6c137a0a550ad587eac1356096b0bbd8250439fa16fd051882e843d7a08150ef0890d4492e1f8eeb18c799412ca1f2366e8bc0c43aca1f6505c28561567a20acf0497859a53a820b1b0b8d87c6c2b560bab0fd58796c29f6177b0f41b10c42d4617830f668284c137a1cfd0b7e87af4102a249705de87e3b886309650ea6853d419c61f91049e854f43dfa150f0f0a8f3abe06308010f3282cb43e46f9c10411853b42dda1ef5052185e0c2d7216a376e087534be9267c90a7ab5f4611cac5412354879434fa30b2d0b96824741086b3d17ce08208c2e3a0b03055c82b3dab82c3d0d9e8c79942e5a0b850ac282b3d87a3092f4ea08854c2e361f6d05d5822f418aa7b28e6e8c2cb42cea0c7562e887eb4108617c30a8e8c6e38ba31e65059687c8c3e5a0aed0f768fb5c2f861f650bc18f64be3a308010f3282cb5ada217957b68ab5443c061d4d0bba85b0410aa1f2d057687bb483523ed6fb68c7955d9a20bd4eb68c7994165a8351456887eb410860b1d044e8308c2f861d650f018c89c664d8ad18f3287c8c2a06e3510fba875d42d460b4d0bc1b550415ca0b8562a0928fbd9a31e65059687ffc17b60c3b7c60856ac2cd60acf04d582eec19360b855590878642c320b1d04aeb4184c522092ef868c300412ca172d0b469f85c17b617db041d830ec2b560bab0635859ac13560bbb0a9d87bac19361e190b0c8b054103adb51486082f043e2af0c0eda8c30042e5a0bdb061d856ac2cd609ab05dd8326cb0d60940f1a8c75343a5a20a92c6460d463e467d050aa58764c2a5656e556a8c7c8c2d4617831c187d546111a0a5edaa8c20043cca09650596bd944152a16950f4a82654103e151f41e08224c39de1ddd48a88565c2a8a38c8c8a8c259582a215450acb705462b2e815184b285bbcfdca09ef0b46831fc5e8a1f1557208f803eca3b2510586a74843bbada510ee182234193e388d652882593b4a376ef62c0825943aaeca518aa2a2946176a6eb560406c9463ccacf6150288224c2eca0ce50f7282795a582fdc13b77b1604c5d227dd14f2877743a56172b0f9585e4c14a61e53064587c2c3c6609652a358755c2a8a0c3505daad444d346a02171c885b3413bda051f0c8b4b05fb8276ef62c087774176ab5112b2587994ab12377d05af8f78c2a96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ebb0f8d82bdc6ae2352718128295412820a691b6c854bc2d1a0cdf7730abd83d3d389e954f4c777593d3d981057b627a63cca26530ebd82dec2ef615ab05d587eadb30209ab0ecd87c6c15ee5baf1872977e42a5e0b0f0ac2a3aa3add31e6504b2ac3a42d0a0ae50fb285e14170a15855474ab3a42d4e0ba70fd3822e579d264977e7485d9c2d1a08e73562ad043f9d35d2b04736f3a639d6dec10ad582eecc451ace984b2a53a4117217775a74d4415a9d36b455a08653a7a9520b7734d1a80843eee7fe7347c8214c3f26b4110bbb6a3a612ca0b271da9822e59561b0e9d074a7da3a1d30965045c87775bcd1a0e984b2b65242d4e08b96f34877742ecd9f6984b2b9da43fb208b96ca492edc6efa5589475485ddbced3de696a5483175b292ee6105118308d26d21776f5b4dff9cfa0a08530aa5878ac3b26152b7ce064da71c823de2f1b4c30042e5aaf896f3485924169217490f9387f5c186e1f37045bb55a5dc029568eab4fb6042ead95698f328228c11d20c19058d87c6c2b561fab05fd85decab12377d1f0087bf42dfa1ebd055e8235c12c60c7d056b820e51d520936ef34c30042e5af469064a856543b2a0967041b85abc2fde1fef5334c799411467b15057782f5417b61fdb0ad587eac17f6177b1f0087bf42dfa2733055e8303cab12377d04b1831f4131e08394634823a51d521eeec634f65243aedf4698600856c5e75209610ab08758429e21cf10a838221c128e1ec76ca485a1de0d20bb505a37c1a64f860b4765d4aaea43e8e6b45605882c1d82522515066385a34491a0bbb348a9f45c7bc615ab0aa582d2c16361d9304299545c10660b0b0a95878ac186aace0d5d4d74ac3e8dcba984b285514160df3a98600856c5355216910ec882e443ee208f104538559c13ced9490b53b0fc4176a0b2704b28551411ce510535a2abaa43d4e8241656082ac43e621e190b0c85a343e2a0829057389ccc174e7fe70ebd82c0c10a615ab0f1582eec1046379d052187e9b5d531e650f1ca3aa63ccab4111ef185594104a0c250aa58ff7c8caa1d930608bee8411219aa9e9548319c17ae0aaf0437b65257be20976e954e52a4171a1ee70b9b82fbda952d9490a7b6f2a62b261f930b298764c10a61e530aa5828ad4291b4a985a595923a95308e96558652a72992b8a90b4f873bdc19208e96fc46e2a612ca87290474b7e242dce0b372ec48333c2a9616457c608764c16e60af3055cbaa2410ae1e6505daae524d252544f448885d7c42a616190bc7878bc3e520a432cd361ca613621f234164af4a43f1a0c4d059b823dcbb12154b64c08764c111608cb3ad8bf4a470ce2ba6fe94e69241659bd29840087c8d72521681055382ed44f861d275ca48339c3ecea1814294b0d243c558529fce091414eb61b929f49487c5c162ed948f494c2ed56a2227c334d1ae524d58ad62905ab85ddc3eeec129bff39f41410a6154b0ea582b2c3c56ae298ec985e4c1616152b0655bbac3ac5308010600856c412ca0b2d0b9687c8db2921e4904a4855243a9209010556856b42dae1e370a9b8a68c3c8a7fe73e828214c2a960bd30fe9876cc3de6150b0bc58312c3c561d931d51877a410aa1e7305858222c2f96152b061ab570413ae95c91f0082fec2ff61ffb0603856ac17561fab0b35873ac2ad61fbb0bf5b37258792d3c90f01af7242d461e550f6682f5418aa0a550fb6825043ad20a3105d0953243bc21751121a85bc43c220cd6e9e4c7c8c104614f50bc18e58387931f910f2887bc4c679bdc98f918780c178616a30f66830339b9315b10568a8f04a9921d0913c0657267cae16cd5364ba724104609f5065a82ad414223f92f4e4c7c8c14061e030b5182f8cbc0abec91118966042dfa0cd704de8284419b1bec984b28228c3af60b7b0ad582eac17f6160704b182af42a4a7d291e2b69b26136215b104b28f39c17861ff50568a8f043a121db1060885bc43ca20891049282dd42ec2154d399e60b2610020965059682a542d2a1e9504ca8799c3bde1d4f0acb8791502a194c9840082cb55492fe49486482a542d2a09950f33873bc176a27c30acbae5242dde835104f7643270192e0c985b3828ddb2920b76c064c2ed44f86af49058b8749db2921f16d7a4c2004165ab94965a4879243a9217270a9b878dcffce7d0504298552c39e61e2b0ec9854addb81cb498f91bf524154e0ce70fb3a8604160672a961a4c214c1696542efea4f6524165a17770fbb82c0cffceab213e828214c2a9617730e7982b2c3c561d930411854ad9421b9498b469f85bb2931e65049cbd085b30215930fc98594c3b2608530f298552d42930b2b0b659d6c592c1fe4984d882cb43e461f8d062682cdc3bde08f72ec4b26042a960b4b0ec98214c111608cb39548740c3f5a9a49854e87c741969aa498474b7e242dce0b372ec482d2c3e9608530f29878ac2c160965042b8551570923e010b4f82ed56a22738534d1a8084a89e090f0baf8317c3c320cc97fb06e1263cca0bfb0ffdaa6442b561fab0bc782c6c2f561fbb051c878642c32309531488243ce22a1e2eefc4e48256aa19f898f33877bd9561af898400826c411020c8105408318414c216610f388241c3e0e08470f2385b1d49020a8704748741d171309b104b287c8c2a8a9d090fa282314198a0ac54e44a8fc43cca09650451a6a24129ece891f00ba6243c720a390bfb82a3c3d7a39dd320d821f418fa297327d57a6263cca0b2d0fff8779477e6080b060582c0c2f2608530a798572c3c561fb904118288c2dda1d1d04ae73a263cca0bfb54c8856ac151e0b1b051c878643bca3bf306648202c160632e2cd44eaa25d513c4c11f006aa263cca1eaf05daad44480627385448885bf4151e29bd04de828443bcaca41056c67226180215b10f3285cb411460b850ac28253c2f9ea7096f60a750442a60b1b0f8d856ac3f5609ab0af5825ec17f6177b33ca8d5c49daa223105daaeb043c6254c942a087d442ea20a0d04e187b0c128216f129b187db412c61e111eb669c261802) (ReplayFast.packedGroup 6 0x86b95360b1ae5d3720c170adb855bc3c3e091f041f874fc167e1ebf66dc856d4ba561e5705a2bbee443061e65049c928fbdf731fff0b7bbdee5af720adefbdcc7a35458252feebdcc799412ca1fff62c08a4755f82098d297f87c54d8520bfb0ffdaa6442b561fab0527873ac163617ab0fdd828e5b0821eb1337f874bc3f22170f065294c7b9b731fff0ecfa760412ca1fff148e85bdc3a8a1e5742dcc2594131a52ff0f8a8e42cd851e9b9f75c87f5c186e08b70b5b87adc18ee7ca376c0825942eae08b97f5cc57743a8a8f0171c0858dbdd73d2c169209dbbd0782e619044fa76052d731db5735cef3057be215f6e35cc7c1df30186b984b282cb43e461fff0ee1bc2e43b5a17dd0fee820f42b8e0bc70bf385adc2cde0a1f05ef874fd597208e94e5cc22e43b6af650d65cc26c412ca1cf7545c87f643e720b390e878213c3b6a43c505088e5541122802106708ce935173099f0edaac883117308b941cc7c2e6100209b10fffa9ce415020c61053085984120e1f0704238791c2d8e1dc70fe38741c3b6aa48104b282a1c11728b88d39cc2004165a1fff529c83254152a16950f4a82654128e1567061b82abc17de0c1f0f0f8565c3b6a09656f1ca0d4413de1cef4a9c824543c8af4690ea78317416060a22ca9cc5a35e4328150d29cc7ffd5bb20827060b856dc2ade091f041f82cfc3cae09650fffb78642dee15450eda9ad158162ea396f1cb55051c71de398515878ac3b2608530419ad2a31c730b2d4d1c8764c10660b0b0465ad2a4186a1fad0429878ade0c20c22cd1cc552c7bc5ea39f21ca4da4165a1f23561c854b43a5a1fe30ea68c4cc2d461d930595828ac10a60a2305659f10358730b2d0aa582d2c3b2608530465878acd4a9e439840087994165a08ed0a81a7f643a9a1d2d0ea582d2c2f2608530ee982e2c19561e2b051182bb429da14f5628c8f68cbe92d7d0cfecc7c8d1fb27d050bc188e731fb309b10b9687c8c3ffe0adf128a8767c2d1a2fc338b487db490aa1f550bea85e547bc67d170aa5875d43b260b4d1899820cc1616088b0a95855c4186a16a30608959535bb3c6d96b6cbe7650bb2a5d90ada82ed5efd20b76d2ecf6265bc320976c2ecf786415edf9d98b968228c11d2f1d90eb68298c2cc6fdf15f0c7c7662b62ded950ecbbb6429e2e118d0ecc56d5a1d238dd05a3abb65a951ded98b579ec550731eed9c28cabb662b621f7141cc856d4176ac3f0eb6cc7addaad291190eee858db8db30965045c87ce535b2de190bab66b67bc321d770b43bcb643b6adfe8f96ce636525b2d2d985da82ddb25b31db5510c78b662e5a08a30fff82db42eda09fd0ffe8200c1806086306318289c3c4e091705db8747c2e7e0a6d04b685afd7082e8d904fba63670c324b64f46cc259411721557586c82ed42f3db0d984b2ab16526b21f150b0a854546ae215eb0ef582fac2b560bab0fd58786c1636165b05ed875ec3bb617ab0f7e87af5bc3209f70f0c85e7c1802412f0b4685cc470f617290ac0829557d8193598bcfa716598b208e90eafb5565dab21edf0edabada3dab3168d15419d9943b6ae6414d208773baab3ce590adcb61642e5e99590f6f85a345506e6413b3266566165a0a436f2c8540c3c06b2190b8e95d943cca1f2305b982bcc2a560ab9240b87fe3bcb308230f158214c16964b64e72cc773c1606a2590f6f85a345506766525b2876d45106154b0ea5b02c5dcc27d170f188764c2f2625150b97854ac1216d0617c8c6896696ca1db50aa58752cd22aee6157146716612ca1545662c6b16718b2cc59ef0c827db18b31ddd0bcf7d1663cca16850bc282e142b0a155704fb8773c2e5e98590bcf7616750b20964cc2cc25943bbaa859efcca2e655f3209ab0ed5820543c2a15ab05d58596c3ab608f936e787c13bf330a6905189fccc6049af9984b2a2e6413561dab0bd5856ac17561fab0e758596c19b61d5b05f58d5c492520be50bd28dca4ce518b9986008c3941282171b0fa8858a417561e5b0a7c60e6610021e650596a46643c92094904438229c106e95990bc2ae26416ad95998f32a446418ba2165049c877a413661db305d98764c10a60a530a9582d2c12561db564b06466610020b2d6c4c83254152a099504a38559c17dec4990e77bc4642b2e69a3488c8317475025f9505dd8f95c2b561ceb614cab2643daa4ed50417876d5dcc20c230521827bc73061d4f4d2085bbb853309d50b77876d4fdca9a4104f78e60c3a9dac998e77bd2644f860bd4fa4ccea04177615ab05ed87754c02a1596e24cc79942f0a15775c4cc76d59561d899860085cb5c23215950eca82e542a8e1d670ff782bbc3cca09650451bf4642d0a178505c2856143b2e1d7705a7830bc3bbaed1905ea82f6c3fb60c3b0ad587eac2cd615eb0aad82fec2db6177b4e808326c6ae21efd0f0c82af412c61fa5044a859e49251fd19ee8c876d54cd1dd198eeeb78643aeded1984b287a4c7c020bfb0ad582f6c127616bb05ea875f46a4dc5198ea68904b0a331db55ef87e46610021f23041187e0c2d461d4d0eba88c542ee9f1198535ad4442cd6df40c88cc76d5c6d1e119df0c8271c2bce9e190edaaf0637c331db54a0c778663b6af7e8cf0cc76d5a951ee19858d8bdf4a89dce198f32824e4749a640927388ee0c3fe5e619bb778745b4c33172d0bb6ae1030c33154b05a58764c10a608cb0a95878adf50275b144607c866e2d23a80d90cc2cb43ffe1fad1071825734433bc194e0caff05efd20976de0cff305efd214f6ce0ced064eddebcc104479cbfc6efa2182da0cfdfa413eed6e8ca0cfc0642f8e1e65640c823a4168ed0e9057287d955752d4e90fa3720663ccab7e90b437c0662e5a08a36b74830f42c7a1e3d0ff38568c2caed7e90f2f77fa63cca0965045cb6fa415ee17855e547dfa63ccab7e98bc2b6523afd3510535a2b6fa412cad981057b85515d7d2159eedf4c25941172c9e8f5f4c30043ccae9e90f6782e141606a9e91329875ec16f6177b0ad582eac3f56d98104d5857ac2a76))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0a5277f82d7ba14b4b672b3464296126ee0a5cc6282c34111a170d4392b9c95ee4a4eff0b2485f5c186e16b740e27dc963ffe09b704b7874fdb649e7258477822fc10eedb24c392c79943e0e08497cc076c9610020b2d0fffad494192a0a950b4a87a54132a09470f338559c186e0aaf0ef782fbc183e1e1f0a8f8747c3e3e15972daa873bb6a4b1e6504b287ffd824a0abf0b5f8209c102e0c170adb855bc123e1fdf041f82cfc3d7e1e57056f82d141092c2c13e7f704963cca81c56f1282125bf81de258f32821243ccaa6c1530cbcb05f982e6195960b49057f8276ef62c08e234113e09df70e2b70943b6afc250bb2833943dca09e514f298ba44fba1f2b0f29878cd5481fc25d61285a15fb89dc259d81940ac67da8a50d612c259411d21db57ee2831143c8a42a30f978ec4d704a2183377a93a5b704b09b10f3282cb43e461fff0ac982e4c3f260c530b298764c2f26085305298794c18e608f30ff98762c2a961ecb0ee5822ac3d560a330fd982cac3ee6158b0b6589455878a15650b5282a942d461571124a87c0cbe920a51047a829e495fe1ded059e70f163ccaddc50ef27f716176a69a35010777163cca0965059687c8c188a42a30f979a69c3f8a8a41044785a8c179a092d0f3a825d4176a2e230f5e8317419ba1d5d1853a5604137a76970fd67871612ca091538b4a7903038b0c010f32825942e5a1f230ba4823243e4e1fd70f9b822dc3d6e17b70fdb831dcf94616370b8b82774168a8f010fec85f9411721f39059c82124edfe1757046b82b5d5df209850652822a417261f93062989f742f260853052982f14184a08250b7982cac3ee60ab9135385a8c2fc61ff8cc62c79943ffe9e4505898224c2eca0ce50f72827942bcaa6c17ee0b1ae59782bb450f9387f5c186e1f37045b85adc3d6e15b70bdb87edc18ee27dd577c82595fd72d568dda2c7ffd7c8aab456960874fb568b1db574a2a9865bf8276ef7960bf305cc32b2c141e0974ac113e5e8131748a795cd72152b0ec9b1605ca8a09650f9c8860cb749e545840082ed443066e3d0548831742fd2473131387a5163ffe0abf0b5f8205c182e156f0f0f8247c3fbe083f0f5f94bfcc116c580df22c7ffda4820b3ecf22c26c43cca1f230fffb911412e217450fa2823143f0e0c4704338299c3bae17d70457832bc3f5e0c6f0537825bc3ade0b6f4a228770c10921db504b2bb1159c321e77045ca2e243d2dec458f32825942d0a17850f4b879dc11729c88ca22d3bfc11dde44584d887c8c3ffe8e8505c685e343f1a084d056387b1c2dce09e7059b87cdc10de1def0bf78577c3bbe1fdf061f828fd970abd850f328259410921e2d0aa58752c16961d930bc98214c2b2608cb05c5876cc3c56ae854ec285914199dcb858f32a56157b0a08490f168752c16961793042982e2c3c569d84dec2c79941092f2c0cec2c7994165a0b8505818208c3aea0a230576ab0e32b0b0ccf0f3282125e5821e2d0aa582d2c3b2608530ac98232c3b661e2b68c282ed42d3dd18584b2876d55d0a08b90b4f87995a1d21ddd0ac2bb8653a821e2ed742c23dc4b46f840c742c79943ffe96f90b4282b942dca1f65484282afc2d7e1fc704138205c182e09b70adb855bc3c3e091f041f874fc167ed0850f5fb72142dee1d8557e0772163ffe1e570fffbdee415be16cd72428b8743ffe85b90ecf792162b6a6b452e959f414900a154b0ea58764c2f260b0b0445854ac2a660c355cc87421773f21e64c842c799412ca172d0451a9c1416da176d0ffe8200c1806086306318789c122eb8410bc2827dc1172f458d382c799412ca08a36e828798c2d8e09c70f738579c116e1fef05ef85f7c2c7efcc10ee185e1429ee08b95ef8856d50731dd058f328259533f2b5f95c8285f742b8e0bc70ef385f9c143e08bf0bc2873dc11728518dc82e64142a2ed104cc82c79942f0ad1050a838259c142e1db5667c744162b621e6504b28228d340a16c50f6282714148e16670b57879bd7f82178505c285614132e09770aa787f3c135e08b90eeea75044726aeb0cd02e8814137ea6c17ee0b1ae4197e1f1f044f8745cddfe96b8d102c799412ca0b2d0bc282e142b0a940505d68309c2c4e1e17058f87cfd39721ef6ca02c2595500a0c6104838791c3b8e1d070543822e43b6a8b88d402c25942e5ae7f90eb685f1c3fce0ab7060f82bdc2a5e1ecf045c8567c3bba97f91329875ec2ef615ab0fd5826ac3e3630e4cbfcc56d569d1e7f984b2a8fe42b6a6b452e95a6fe41172d2d8cdfcecfe568220c9504a38559d3f121576d9fcc221c114e0837655882d5b47f309655efca77e511720b56defcc259511721576cefcc2595b13208b90f9c875dc2d0e92d8dafcc79942c921f070f93830dc2d6e17b7063bae7e62f0a1db55a74667e612ca1dc304c9bf7058d7276ef0f9387f5c186e16b70f5b85edc2c6e09dd0eda974ad5df2e38147806bbe612ca08b90f9c85d5c11ae2183397f65be63cca08490400826c43ffecb790b4087a042d220c710a8387c9c18ce09670f738779c17ce0817050b8585c16020bb16fe0876d599f2b4f905da82d9b99f309650553822e52411b4f9c30c82d9c3a5a152d0e9387535fef2f1194d5483174bf2a3a811f2b82eec2b561ceb0b66a6fc419ce0a230b468e60c16061da6ffbcc2594167209a70596a186493521d2b059585cad4302a3810bc98214c14a61d0b0645bea043e16b6c10f8e830d4142216b4e5bcc26c43ffee2d95abc8309c2f6e0abf59608d4cc14561e2b0ec98214c10660b4b0eda874b42a5a0b4d19d26d5e610020965059687ffdc8f216490f24825242a92170704438229c17ae08370b9b832dc156e09b70556bf7043b86be7905ab822e52b31be798474a99e42a6e959904b282c54122a0b17051b85a34e2d23a811ac6699e7b4f21db53ff38214c3b66313aed3cc76d413621e6504b2bada4fa0a0c5d0f748552c3a969aa90ec985e4c3e720b390419879cc14e60bcb0fab8335d0ac20ce10a88855c43d4a1f58f23cc25943ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1e36f9d2f8294126ee0a562d28757d074ae0a50f2f60e963ccae0a574528224d6b4a17770bc2b7865d14a85a572d26d69612ca85a5045ca7863cb4b0b0d0f86be6938b4be0a5047361697c14a1eeefcd2c7995c14ae8a50ee1824e42e8e1797064f8a5b412cae0a54b52a06943e72c2a50b07606963cca09657052ba2943b8608937ee28b88c3c8a0c5d066e980d43e9d96a58f3282595c14ae8a504498860c2b2616530ec98794c136616cb3ad8b8715fb8a1e45062287d3d054a162ee152ef295d14982a5ea52bbe03f94be0a50fb36f296915208530f69828cc3b6a546b35c48564c3b267016ea52c7994165ae8a50621b89043f5a1fc50ae4a4905a14998a5f0528297bd14b1fff70528257d214a) (ReplayFast.packedGroup 2 0xe0a50ad7879943ffe8ba5603282afc3f8e0827040b855bc3c3e1d3f0424a62953749c065fbd2a7e942a0e09470b13ade933f4be0a57e52a3e942dde97a4c7d2f82942abdf7a5f0528597b6f4be0a50fa3a5e97c14a1daf705285d1d774a2ca56dd26ee97c14a0c5eedd2e6295e7499ba5f0528c90dc14a0c5f79d262e97c14a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106)) (b8 : f 8 = true) (b12 : f 12 = false) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b48 : f 48 = true) (b68 : f 68 = false) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 72, 76, 79, 97, 136, 205, 206, 212] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 36 ||| pos 38 ||| neg 39 ||| neg 48 ||| pos 68 ||| neg 102 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 97 ||| 2 ^ 136 ||| 2 ^ 205 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h72, h76, h79, h97, h136, h205, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R0.H2 := by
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
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b36 b38 b39 b48 b68 b102 b103 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)
