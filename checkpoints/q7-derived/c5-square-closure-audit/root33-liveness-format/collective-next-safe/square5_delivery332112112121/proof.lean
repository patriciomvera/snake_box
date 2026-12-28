import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(31,true,true),(59,true,true),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(59,true,true),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(31,false,true),(31,true,true),(59,true,true),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(31,true,true),(59,true,true),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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


namespace Packed33Bank.R2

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
  (∀ z ∈ ([(35,true,true),(31,false,true),(31,true,true),(59,true,true),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,true,false),(31,false,true),(31,true,true),(59,true,true),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2


namespace Packed33Bank.R3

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
  (∀ z ∈ ([(35,false,true),(35,true,false),(31,false,true),(31,true,true),(59,true,true),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,false,false),(35,true,false),(31,false,true),(31,true,true),(59,true,true),(37,true,false),(55,true,true),(15,true,false),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R2.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R3

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141304224555201)) (.fork (leaf 141304358772929) (.fork (leaf 4292891) (leaf 4301323)))) (.fork (.fork (leaf 4276483) (.fork (leaf 698225385127853240133640929290) (leaf 638797008801739530532833755139))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 99516071190661) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 4473269) (leaf 4473267))) (.fork (leaf 4473219) (.fork (leaf 130) (leaf 250)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 62126769446957) (leaf 100616656707719))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467618452) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 128108608643239) (leaf 128154696997159993552961672))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 4473315) (leaf 4473257)))) (.fork (.fork (leaf 226) (.fork (leaf 91277957943850287122137102) (leaf 69826572574767))) (.fork (leaf 69823350956079) (.fork (leaf 123318403422882320981606536) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4522393) (leaf 4407707))) (.fork (leaf 4530727) (.fork (leaf 4432411) (leaf 4506025)))) (.fork (.fork (leaf 4424105) (.fork (leaf 154) (leaf 100615582834823))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 4473241) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 4227441) (leaf 4407683))) (.fork (leaf 121506572230797) (.fork (leaf 122606218076303) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 4489697) (.fork (leaf 4489627) (leaf 4489617))))) (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 4489723) (leaf 118207768879239))) (.fork (leaf 4497955) (.fork (leaf 128154696997159993552978056) (leaf 128108608430249)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 127004935774343) (leaf 113643749955258445145505848))) (.fork (leaf 4227449) (.fork (leaf 4235779) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (.fork (leaf 4358499) (leaf 4260209))) (.fork (leaf 4268551) (.fork (leaf 123317222723171364021371016) (leaf 1220629)))) (.fork (.fork (leaf 40133315338245) (.fork (leaf 99135754527527676485861384) (leaf 55530236715013))) (.fork (leaf 136904835915945) (.fork (leaf 4407779) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 100949364644900102929465358) (leaf 43433863553039))) (.fork (leaf 62129856700463) (.fork (leaf 117108257235077) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 25839664226311) (leaf 111225898279995991730552880))) (.fork (leaf 70927023743041) (.fork (leaf 111225898279994892218925104) (leaf 68727060930661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 935920755438411884356153589818)) (.fork (leaf 3959644179) (.fork (leaf 122) (leaf 26)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 14844413698051) (leaf 14844279480323))) (.fork (leaf 2) (.fork (leaf 136904835899561) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 82209907429036952849055752) (leaf 15944059559941))) (.fork (leaf 25840603766799) (.fork (leaf 123708011454621) (leaf 123708011454623)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 62129856897071) (leaf 4358523))) (.fork (leaf 4276579) (.fork (leaf 4342043) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 98) (.fork (leaf 4292987) (leaf 4210947))) (.fork (leaf 4358513) (.fork (leaf 4211067) (leaf 4211043)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227345) (leaf 1990763))) (.fork (leaf 1990715) (.fork (leaf 1990691) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1990771) (leaf 67627415068771))) (.fork (leaf 67627280851043) (.fork (leaf 89464347826477860678582280) (leaf 25841275035655)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 99740291233316286277107722) (leaf 942091))) (.fork (leaf 2348900355) (.fork (leaf 125132013540254747425161358) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 91277957943850287122169894) (leaf 152334099125939478508273848))) (.fork (leaf 134706081079523) (.fork (leaf 130307766132963) (leaf 2072701)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 92919001325703) (leaf 4407711))) (.fork (leaf 39033669476355) (.fork (leaf 135805324288227) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 140202833862815) (leaf 4424129))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 122608365592731) (leaf 140204578693311)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 4522465) (leaf 4506001))) (.fork (leaf 4424081) (.fork (leaf 114852675792886373586534460) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 4292977) (leaf 4276553))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 4538849) (leaf 4563499)))) (.fork (.fork (leaf 4555201) (.fork (leaf 139103322218701) (leaf 4555259))) (.fork (leaf 4538779) (.fork (leaf 154147487882384119948886206) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 139104127393965) (leaf 4243797))) (.fork (leaf 4210999) (.fork (leaf 4260217) (leaf 4292881)))) (.fork (.fork (leaf 4276505) (.fork (leaf 62127843385361) (leaf 40133852274697))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 68727597867093) (leaf 66528440279127))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 111225898279995991999184944)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 128759233702948603344208010) (leaf 4276521)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 139035177055746581992079500) (.fork (leaf 1613893) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 103915460059301) (.fork (leaf 129966536164050399005032590) (leaf 134705544192197))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 4309321) (leaf 4334095)))) (.fork (.fork (leaf 4325657) (.fork (leaf 13745036271621) (leaf 13745036271623))) (.fork (leaf 130307497681093) (.fork (leaf 68727597867109) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4342041) (.fork (leaf 4227353) (leaf 64328745918563))) (.fork (leaf 40133852209157) (.fork (leaf 40133852209159) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025429) (leaf 68727732084845))) (.fork (leaf 69827109511271) (.fork (leaf 62127843434569) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 97926681115943859833552900) (leaf 46731190542357))) (.fork (leaf 15944596496389) (.fork (leaf 4210991) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 4243811) (.fork (leaf 4260143) (leaf 88859811120682653817520134))) (.fork (leaf 69827109511223) (.fork (leaf 93091568025198314593337364) (leaf 92487031319406406267060242))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 112434676543674628493180980) (leaf 46730922074117))) (.fork (leaf 64325524299797) (.fork (leaf 68727732084797) (leaf 17044108140551)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 84628054252200188107194376) (leaf 4227445))) (.fork (leaf 4227401) (.fork (leaf 4227397) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 69827243729007) (leaf 17044242358287))) (.fork (leaf 69826572574823) (.fork (leaf 65428391780451) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 942099) (leaf 67627817787491))) (.fork (leaf 68727060930605) (.fork (leaf 91277957880799342247591950) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 35738356146207) (leaf 90673421238059478307651620))) (.fork (leaf 4243757) (.fork (leaf 99135754527527676485877828) (leaf 61027123585063)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4342089) (leaf 40134926082057))) (.fork (leaf 4424189) (.fork (leaf 102762089264516544363790356) (leaf 105181121531399715726917660))))) (.fork (.fork (.fork (leaf 4243805) (.fork (leaf 97) (leaf 4325697))) (.fork (leaf 4309361) (.fork (leaf 29138736029701) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 30238247673863) (leaf 132386453874649108426571926))) (.fork (leaf 99517816152213) (.fork (leaf 4456855) (leaf 4465183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 117273036364967636236304517)) (.fork (leaf 99517145063557) (.fork (leaf 4211047) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 61027123585039) (leaf 65425170161687))) (.fork (leaf 67624193450011) (.fork (leaf 59927477723149) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4211007) (leaf 64327135043605))) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 37934023614467)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 876563) (leaf 14844950634499))) (.fork (leaf 14844816416771) (.fork (leaf 2348965891) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 4243813) (leaf 107598678076773038304034852))) (.fork (leaf 20342374440963) (.fork (leaf 4260215) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 4210983) (.fork (leaf 47830836387863) (leaf 30238650343447))) (.fork (leaf 64328209031205) (.fork (leaf 62129722662957) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 66528306044981) (.fork (leaf 93091568025198314593337380) (leaf 35738221977645))) (.fork (leaf 738254851) (.fork (leaf 4227349) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 1946378251) (leaf 23641312026627))) (.fork (leaf 4243837) (.fork (leaf 6778806307) (leaf 6778806339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 7181475939) (leaf 6913040483))) (.fork (leaf 54430859288579) (.fork (leaf 54430590853123) (leaf 15944730714125)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 4260161) (leaf 4243733))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 61027123585067) (leaf 59927477723173))))) (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 4243749) (leaf 4211063))) (.fork (leaf 4260169) (.fork (leaf 68727597867061) (leaf 876555)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 82208726765350394861289480) (leaf 4243739))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 68723839311901) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4424117) (leaf 4243781))) (.fork (leaf 876579) (.fork (leaf 54428711542787) (leaf 54428443107331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54430456635395) (leaf 12645390409731))) (.fork (leaf 21442020302851) (.fork (leaf 8523833451) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348867587) (.fork (leaf 68727732019261) (leaf 52228882915351))) (.fork (leaf 4211071) (.fork (leaf 59927477723179) (leaf 33538124898341)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 90673421238059478307602444) (leaf 11545744547843))) (.fork (leaf 6913024067) (.fork (leaf 4496334851) (leaf 738238467)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 67627146567723)) (.fork (leaf 6913024035) (.fork (leaf 2348851203) (leaf 123710025162911)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 102762974708232082422267924) (leaf 4407735))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 100617327796375) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 1974385) (leaf 139103322218653))) (.fork (leaf 140200686117047) (.fork (leaf 139104127590605) (leaf 139104664461493)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 151125025727869210456785108))) (.fork (leaf 125906229469349) (.fork (leaf 131781917195880447467733140) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 47834058006599) (leaf 132384387839312852956790934))) (.fork (leaf 103915996995733) (.fork (leaf 140202833862871) (leaf 4424169)))) (.fork (.fork (leaf 144476007394360208863641758) (.fork (leaf 140204578824415) (leaf 43435608825863))) (.fork (leaf 100617059377319) (.fork (leaf 62129454227497) (leaf 140244250453817950360633488))))) (.fork (.fork (.fork (leaf 112710479093893) (.fork (leaf 124527476834463938610626700) (leaf 142057860602721072089546950))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 123710025212113) (leaf 123709890928797)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 43432789811215) (leaf 124805778268291))) (.fork (leaf 124805644050563) (.fork (leaf 139035177109789777520525452) (leaf 138430640403999518663131274))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677425710) (.fork (leaf 116559910174766) (leaf 14227767307))) (.fork (leaf 14227767315) (.fork (leaf 14362001443) (leaf 17043571204103)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 62129454243913) (leaf 62129454227529))) (.fork (leaf 56630687899719) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 47833655336967) (leaf 62129454243881))) (.fork (leaf 99516339626117) (.fork (leaf 4440477) (leaf 4456929)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 40134925950983) (leaf 59930162520101))) (.fork (leaf 4227369) (.fork (leaf 93694038668630720082395158) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 22541129293829) (leaf 22541129293831))) (.fork (leaf 70926621089857) (.fork (leaf 67624059232283) (leaf 4440565)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4456857) (leaf 40134925950981))) (.fork (leaf 86321931657349) (.fork (leaf 137825513366366805143617672) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 108311895646339) (leaf 123709622395033))) (.fork (leaf 66528305913909) (.fork (leaf 66524816023605) (leaf 14227767363)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 1777753) (leaf 137826103698209809360257160))) (.fork (leaf 128108608643271) (.fork (leaf 46732801187861) (leaf 35738221977629)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210995)) (.fork (leaf 105014032031895) (.fork (leaf 66526426865737) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 66528440148023) (leaf 66524816023607))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 11677319187) (.fork (leaf 14362001467) (leaf 14227767355))) (.fork (leaf 12080078900) (.fork (leaf 12080021523) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 12080021539) (leaf 483363))) (.fork (leaf 286739) (.fork (leaf 54429248413699) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 67627952005219) (leaf 14227955796))) (.fork (leaf 11677818926) (.fork (leaf 12080472116) (leaf 8255266875)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 3959644171))) (.fork (leaf 12080144436) (.fork (leaf 4424181) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 1990723) (.fork (leaf 62126769446929) (leaf 16308928564))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 16308944950) (leaf 16309190740)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 138005018599603) (leaf 138005287166179))) (.fork (leaf 2023543) (.fork (leaf 116560447045686) (leaf 117661971955796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 135805190037671) (leaf 100067638165556))) (.fork (leaf 117659824472116) (.fork (leaf 116560312827956) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 22542605918217) (leaf 93696104703966975552176150))) (.fork (leaf 12214255635) (.fork (leaf 14362001427) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 12214255627) (leaf 14362001419))) (.fork (leaf 12214689846) (.fork (leaf 14362173526) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4456887) (leaf 4440571))) (.fork (leaf 14362239062) (.fork (leaf 286731) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 15772057652) (leaf 15772008494))) (.fork (leaf 15772074038) (.fork (leaf 15772319828) (leaf 15772336214)))) (.fork (.fork (leaf 1925235) (.fork (leaf 1925187) (leaf 1925179))) (.fork (leaf 1925155) (.fork (leaf 1925139) (leaf 1925131))))) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 138004750229731) (leaf 1925227))) (.fork (leaf 1089541) (.fork (leaf 13087318147) (leaf 10939834499)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 96217938911367) (leaf 87421443301511))) (.fork (leaf 4456863) (.fork (leaf 14362632278) (leaf 14362894422))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 132386453901671256282153110)) (.fork (leaf 14228414548) (.fork (leaf 14228676692) (leaf 24740957921293)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1105927) (leaf 16309346531))) (.fork (leaf 16309330147) (.fork (leaf 13087719478) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15369789635) (.fork (leaf 15772475619) (leaf 15772459235))) (.fork (leaf 13087653934) (.fork (leaf 1597499) (leaf 11678277678)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1597547) (leaf 1335403))) (.fork (leaf 1597459) (.fork (leaf 1335315) (leaf 1597555)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1597451) (leaf 1335307))) (.fork (leaf 41233498071043) (.fork (leaf 14228021332) (leaf 1482805)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 4424085) (leaf 1275109379))) (.fork (leaf 1597475) (.fork (leaf 1335331) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 1597507) (leaf 141302345490649))) (.fork (leaf 17248559281) (.fork (leaf 17248559289) (leaf 17248559293)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 2105473) (leaf 4506031))) (.fork (leaf 4522399) (.fork (leaf 129968307114532419996532878) (leaf 96218610196615))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (.fork (leaf 4489647) (leaf 4489643))) (.fork (leaf 69827109511255) (.fork (leaf 12214255651) (leaf 69827243663423)))) (.fork (.fork (leaf 1957999) (.fork (leaf 103915996881045) (leaf 135805726941411))) (.fork (leaf 140204578889967) (.fork (leaf 4407799) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 4227373) (.fork (leaf 139103322218709) (leaf 1237015))) (.fork (leaf 1548349) (.fork (leaf 123709622509721) (leaf 66526426882133)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 13690830883) (leaf 123709890863261))) (.fork (leaf 68723839311925) (.fork (leaf 83022725570691) (leaf 62127843434513)))))) (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 96216999387271) (leaf 4362592313))) (.fork (leaf 99516339658901) (.fork (leaf 86322065875085) (leaf 91819355463811)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 1941613) (leaf 1302559))) (.fork (leaf 4506059) (.fork (leaf 4506027) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4424093) (leaf 4522491))) (.fork (leaf 141302345474265) (.fork (leaf 69826572574799) (leaf 4362575929)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 129968307114532419996565646) (leaf 120295719821861886777966726))) (.fork (leaf 106115691372719) (.fork (leaf 8523849851) (leaf 66526426882121)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 4424077) (leaf 4522395))) (.fork (leaf 4440475) (.fork (leaf 139101174472885) (leaf 106115691307167)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 4473239) (leaf 1187857))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 4407775) (leaf 4489629))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 4440525) (leaf 4407755))) (.fork (leaf 4407723) (.fork (leaf 106115557138589) (leaf 4407703)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 117108525703317) (leaf 10671595675))) (.fork (leaf 135801968320663) (.fork (leaf 4456959) (leaf 123709890961617)))))) (.fork (.fork (.fork (.fork (leaf 123710025179345) (.fork (leaf 141302345441489) (leaf 2089087))) (.fork (leaf 1761367) (.fork (leaf 1417261) (leaf 4440509)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 2007157) (leaf 140204578889951))) (.fork (leaf 12953575613) (.fork (leaf 4440573) (leaf 4260151))))) (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 103914386186389) (leaf 1712209))) (.fork (leaf 119307280507017) (.fork (leaf 123318403422882320981606548) (leaf 4522419)))) (.fork (.fork (leaf 4505987) (.fork (leaf 62126769446959) (leaf 106114751783081))) (.fork (leaf 1450033) (.fork (leaf 1286173) (leaf 123709890928845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424145) (.fork (leaf 110512261243017) (leaf 92919001391241))) (.fork (leaf 1122313) (.fork (leaf 139101174472877) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 4260159) (leaf 149311710749391465442230478))) (.fork (leaf 131407143526567) (.fork (leaf 69827243728959) (leaf 4407807))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 84628054252200188107210772) (leaf 10200743955))) (.fork (leaf 4407791) (.fork (leaf 90068884532267569981440010) (leaf 13691084876)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 13690830915) (leaf 20341569134595))) (.fork (leaf 65427854876743) (.fork (leaf 4210987) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 119691183116071077963448452) (leaf 152334099125940578019901624))) (.fork (leaf 62129856897103) (.fork (leaf 151125025727869210456785076) (leaf 139105067245757)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 114912724033677) (leaf 108311358775427))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 139104664461525) (leaf 141453323896930263274913940))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 138005018599635) (leaf 138005152948451)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 24740152582149) (leaf 4440453))) (.fork (leaf 8246941245443) (.fork (leaf 106115691372703) (leaf 7147429601283))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 37933755179011)) (.fork (leaf 37935634227203) (.fork (leaf 56629748359175) (leaf 56630151028807)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 4260113) (leaf 40134926016521))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 90673421238059478307651596) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 68727732019293) (.fork (leaf 4440533) (leaf 4440517))) (.fork (leaf 4440485) (.fork (leaf 4407763) (leaf 4489681)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 118209782161559) (leaf 123709622509781))) (.fork (leaf 1351717) (.fork (leaf 105180088500219139439820828) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 105785658228184424664186910) (leaf 88858040197222780681601030))) (.fork (leaf 66528440393785) (.fork (leaf 66524816023593) (leaf 4211039)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 134705544192165) (leaf 4407767))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 136905775440055) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 2080595987) (leaf 1812094987))) (.fork (leaf 45631544647683) (.fork (leaf 61028197523471) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 1826911) (.fork (leaf 43431850270727) (leaf 4292939))) (.fork (leaf 4260175) (.fork (leaf 136904835899593) (leaf 4555257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 143871470688569400049107100) (leaf 136904835915977))) (.fork (leaf 4555235) (.fork (leaf 4424185) (leaf 4538755)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 125905424130181) (leaf 17114833147))) (.fork (leaf 149311194236051052899713198) (.fork (leaf 4456927) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 4473333) (leaf 134804600693310393056346270))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 67623924949019) (leaf 4362543153)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 8389615731) (leaf 67627683438675))) (.fork (leaf 54431396159491) (.fork (leaf 15033172035) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (.fork (leaf 15033327712) (leaf 130306155323533))) (.fork (leaf 13690830859) (.fork (leaf 13690830907) (leaf 1155085)))) (.fork (.fork (leaf 876603) (.fork (leaf 483347) (leaf 483339))) (.fork (leaf 67623924883483) (.fork (leaf 942147) (leaf 876611))))) (.fork (.fork (.fork (leaf 548923) (.fork (leaf 942115) (leaf 15033172003))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 127008023044231) (leaf 120295719893927177464438922)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 12214296630) (leaf 7181459523))) (.fork (leaf 12214755382) (.fork (leaf 105015642841255) (leaf 1892455)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 123157382692916)) (.fork (leaf 123157516910646) (.fork (leaf 15033171979) (leaf 15033262176)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4407687) (leaf 140204578889919))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 15504023779) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 139104933028069) (leaf 29139809902597))) (.fork (leaf 4276535) (.fork (leaf 4276519) (leaf 4227413)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 4489663) (leaf 35737953558581))) (.fork (leaf 136905775440087) (.fork (leaf 4522489) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 4292957) (.fork (leaf 4292895) (leaf 69827243663455))) (.fork (leaf 69826975031351) (.fork (leaf 1384489) (leaf 4456895)))) (.fork (.fork (leaf 4440547) (.fork (leaf 123159530176596) (leaf 142057860575698924233867414))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 4522463))))) (.fork (.fork (.fork (leaf 69825364418639) (.fork (leaf 4489695) (leaf 136905641074869))) (.fork (leaf 140204444672231) (.fork (leaf 120899075936032527735685256) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 48934106603593) (leaf 4506065))) (.fork (leaf 4522451) (.fork (leaf 4456919) (leaf 140204444672215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323415) (.fork (leaf 66528440279095) (leaf 113643749955258445950943288))) (.fork (leaf 105015105872015) (.fork (leaf 116561923440716) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 136617030286625992707948676) (leaf 127005338443943))) (.fork (leaf 4489675) (.fork (leaf 4424137) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4424101) (.fork (leaf 95118293082253) (leaf 130305886822541))) (.fork (leaf 130307497681061) (.fork (leaf 109412615250051) (leaf 109411004637315)))) (.fork (.fork (leaf 144476007398866557538517150) (.fork (leaf 139103053717661) (leaf 1646665))) (.fork (leaf 4407743) (.fork (leaf 4506057) (leaf 135804653068439)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 140244250521373594172883088) (leaf 117111747322053))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 135805189939383) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 117111478853765) (leaf 135802505322663))) (.fork (leaf 135804653068487) (.fork (leaf 135804653068499) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 95118293049477) (.fork (leaf 127550160291368085226799238) (leaf 4407719))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 4440557) (leaf 139103053652125)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 122609976631447) (leaf 117661435084876))) (.fork (leaf 128108474425541) (.fork (leaf 4473289) (leaf 109411541508227))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 942139)) (.fork (leaf 6644326435) (.fork (leaf 1275158531) (leaf 117111747289221)))) (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 140244250521373594172850320) (leaf 2039929))) (.fork (leaf 67627146567755) (.fork (leaf 103914386186381) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 128107132035269) (.fork (leaf 151729341059218685667492022) (leaf 121510330671253))) (.fork (leaf 112161863598126) (.fork (leaf 112162400469046) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 137221566992417901034094726) (.fork (leaf 119691183188135269272494218) (leaf 134702859460773))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 8657575993) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 134705007206611))) (.fork (leaf 140204310192311) (.fork (leaf 128759233702949702855835786) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 4440549) (leaf 4440461))) (.fork (leaf 4407751) (.fork (leaf 112162266251316) (leaf 4424157))))) (.fork (.fork (.fork (leaf 4555197) (.fork (leaf 4538845) (leaf 4489661))) (.fork (leaf 4424125) (.fork (leaf 148707174052606756505026764) (leaf 4473287)))) (.fork (.fork (leaf 4506093) (.fork (leaf 4506029) (leaf 4505997))) (.fork (leaf 4473237) (.fork (leaf 4456905) (leaf 4522461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489693) (.fork (leaf 131407143526599) (leaf 135805190037703))) (.fork (leaf 4489727) (.fork (leaf 4489711) (leaf 4456943)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 4473299) (leaf 4424149))) (.fork (leaf 87421577519247) (.fork (leaf 93696104730989123407855638) (leaf 4456903))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 4440469) (leaf 139105067180253))) (.fork (leaf 123709085524113) (.fork (leaf 4473285) (leaf 4496449539)))) (.fork (.fork (leaf 1946378259) (.fork (leaf 137221566956385805480247430) (leaf 4489631))) (.fork (leaf 12214362166) (.fork (leaf 121510062301381) (leaf 121510062301325)))))) (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 4260103) (leaf 1368103))) (.fork (leaf 4456871) (.fork (leaf 7718330435) (leaf 125908377247941)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 114908697059469) (leaf 87420906365063))) (.fork (leaf 127005875314855) (.fork (leaf 65427854778423) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 66524816023577) (leaf 93091568025196665124454420))) (.fork (leaf 55531981545509) (.fork (leaf 93089501971846011145191444) (leaf 136905641205973)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 136904298930389) (leaf 136904298930329))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 99135754491495030974873608) (leaf 10201096216)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 106115288703129)) (.fork (leaf 142662397276985583665217688) (.fork (leaf 4473305) (leaf 10201423896)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 10201489432) (leaf 4309265))) (.fork (leaf 10201030680) (.fork (leaf 1515577) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 106115288604825) (.fork (leaf 4227381) (leaf 4243715))) (.fork (leaf 548883) (.fork (leaf 4496580611) (leaf 1532019)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1531971) (leaf 1531939))) (.fork (leaf 1531923) (.fork (leaf 1531963) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1138755) (leaf 1138747))) (.fork (leaf 1138723) (.fork (leaf 1138707) (leaf 1794163)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1794115) (leaf 1794107))) (.fork (leaf 1794083) (.fork (leaf 1794067) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12550783022) (.fork (leaf 14362828886) (leaf 138001260044443))) (.fork (leaf 122609976631495) (.fork (leaf 106114751733905) (leaf 136902151184537)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 14698266670) (leaf 7718396003))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 141303956119745) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 10200834072) (leaf 4309323))) (.fork (leaf 4325755) (.fork (leaf 1204259) (leaf 123708011454617)))) (.fork (.fork (leaf 548875) (.fork (leaf 7181459491) (leaf 1253401))) (.fork (leaf 106115288719513) (.fork (leaf 4211031) (leaf 1138699))))) (.fork (.fork (.fork (leaf 1204283) (.fork (leaf 1204235) (leaf 1204243))) (.fork (leaf 10200743947) (.fork (leaf 12550832180) (leaf 14228611156)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 1990843) (leaf 1597627))) (.fork (leaf 1532067) (.fork (leaf 1532051) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 1531915) (.fork (leaf 138001528610971) (leaf 1794059))) (.fork (leaf 8389615723) (.fork (leaf 1204331) (leaf 1204339)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 12953575585) (leaf 66528037642281))) (.fork (leaf 35737953558553) (.fork (leaf 51129237069837) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 83022322917507) (.fork (leaf 4309289) (leaf 117657945423896))) (.fork (leaf 100065759117336) (.fork (leaf 139034586759936223286427788) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 139035177109791426989342916) (leaf 21441483431939))) (.fork (leaf 4473301) (.fork (leaf 123709622493385) (leaf 84023517546408279781031942)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 68727731888189)) (.fork (leaf 4210967) (.fork (leaf 59926403964965) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 4342095) (.fork (leaf 4358447) (leaf 4276503))) (.fork (leaf 4292911) (.fork (leaf 112709673787525) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4276581) (.fork (leaf 139105067245789) (leaf 22541666164743))) (.fork (leaf 22541666164741) (.fork (leaf 4227357) (leaf 124806583574659)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 10939990040) (leaf 111225898279995991998988336))) (.fork (leaf 24741763391493) (.fork (leaf 136904298930377) (leaf 117659958689846)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 4325683) (leaf 4309347))) (.fork (leaf 30239724199943) (.fork (leaf 4276531) (leaf 47832447049751)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4309251) (leaf 84626873552489231146975240))) (.fork (leaf 4260135) (.fork (leaf 4260127) (leaf 4210975))))) (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 129363770408741611182047396) (leaf 110511187370117))) (.fork (leaf 110511187370119) (.fork (leaf 4260121) (leaf 123709622509769)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 103915996995749) (leaf 118209782210711))) (.fork (leaf 1499191) (.fork (leaf 44531361898505) (leaf 106115288703145))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288719529) (.fork (leaf 117110136348821) (leaf 140203773452463))) (.fork (leaf 118209782145159) (.fork (leaf 4456849) (leaf 4456839)))) (.fork (.fork (leaf 4456873) (.fork (leaf 69823350956063) (leaf 34636696870927))) (.fork (leaf 52231030431771) (.fork (leaf 97926090784102505085681668) (leaf 4243741))))) (.fork (.fork (.fork (leaf 64324987412501) (.fork (leaf 64325524299827) (leaf 4362575921))) (.fork (leaf 65424633258007) (.fork (leaf 65425170161715) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 52232238784583) (leaf 98531217821732469624815622))) (.fork (leaf 62129722499121) (.fork (leaf 4211015) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856946225) (.fork (leaf 4362592305) (leaf 2080595979))) (.fork (leaf 21441080778755) (.fork (leaf 65424633159703) (leaf 65425170161703)))) (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 11545476112387) (leaf 56628540153895))) (.fork (leaf 30239321546759) (.fork (leaf 88859811120685952352403462) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 106115288719541) (leaf 56627600613383))) (.fork (leaf 22541666230281) (.fork (leaf 52232238784527) (leaf 62126769446953)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 34638307581975) (leaf 56628540137479))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 66528037642343) (leaf 66528037642341)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 93696104730988573316399126)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 1630279) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 30238650327047) (leaf 103366625961301253300994070))) (.fork (leaf 47834057990151) (.fork (leaf 12080930868) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 14698594390) (leaf 14698332214))) (.fork (leaf 15034179680) (.fork (leaf 1794211) (leaf 138003676356763)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 119311441666201) (leaf 16309289056))) (.fork (leaf 16846315739) (.fork (leaf 134705544077493) (leaf 141304358985951)))))) (.fork (.fork (.fork (.fork (leaf 15033720928) (.fork (leaf 138003407855771) (leaf 25840603750407))) (.fork (leaf 15772418144) (.fork (leaf 16846250203) (leaf 15772442787)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 105015105904807) (leaf 105015105904783))) (.fork (leaf 112713432342661) (.fork (leaf 56628540203047) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 4407783) (leaf 146893563953245979992965286))) (.fork (leaf 140204578824383) (.fork (leaf 136904835670185) (leaf 4456953)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4522431) (leaf 127005875298439))) (.fork (leaf 4276569) (.fork (leaf 4227417) (leaf 103971162662587912732344344))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 111225898279995991999184976) (leaf 4342105))) (.fork (leaf 121510330736797) (.fork (leaf 114912724066449) (leaf 125907840344261)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 98966247473176) (leaf 66526426865689))) (.fork (leaf 66526426882073) (.fork (leaf 110510650499205) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 127007083520135) (leaf 110512261111943))) (.fork (leaf 110512261111941) (.fork (leaf 128154696997156145060937864) (leaf 108312969388163)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 79791760605869319544422404) (leaf 4276489))) (.fork (leaf 69825364418591) (.fork (leaf 56628003266567) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 138001394393243) (leaf 4276567))) (.fork (leaf 4276565) (.fork (leaf 4292989) (leaf 141304358969537)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 59926403964941) (leaf 59926403915789))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 10201751576) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 1925267) (leaf 12550627475))) (.fork (leaf 85222285795459) (.fork (leaf 85222151577731) (leaf 13087432835)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 14698512460) (leaf 1990875))) (.fork (leaf 1925339) (.fork (leaf 4555177) (leaf 4538825))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 15772254284)) (.fork (leaf 138004481728715) (.fork (leaf 138004616012003) (leaf 16309125196)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 112160387203096) (leaf 16308699160))) (.fork (leaf 15771828248) (.fork (leaf 14698086424) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 13691543628) (leaf 1990819))) (.fork (leaf 1925283) (.fork (leaf 12953526433) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 12953526449) (leaf 14362435670))) (.fork (leaf 14362501206) (.fork (leaf 10201686040) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 116008879808643) (leaf 136902151184553))) (.fork (leaf 11678146606) (.fork (leaf 14698578004) (leaf 110512261177481)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978084) (leaf 128106595147913))) (.fork (leaf 4473335) (.fork (leaf 4473303) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 10939850883) (.fork (leaf 124806046703747) (leaf 124807926014083))) (.fork (leaf 124807791796355) (.fork (leaf 13087473688) (leaf 13691805772)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 123155503644696) (leaf 4489677))) (.fork (leaf 16846250171) (.fork (leaf 46732801122309) (leaf 4292907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (.fork (leaf 1908841) (leaf 34637770743823))) (.fork (leaf 106113677893785) (.fork (leaf 106113677910169) (leaf 4260223)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 15033983072) (leaf 15033524320))) (.fork (leaf 33538124898317) (.fork (leaf 11678081070) (leaf 4489615))))) (.fork (.fork (.fork (leaf 17114816755) (.fork (leaf 1925315) (leaf 1794243))) (.fork (leaf 8657575997) (.fork (leaf 8657575999) (leaf 123708011454609)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 98416693764227) (leaf 12214951990))) (.fork (leaf 94018647187587) (.fork (leaf 85221748859011) (leaf 4473255)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 103367511432038939215151174) (leaf 61026049810447))) (.fork (leaf 1335443) (.fork (leaf 10403078283) (leaf 14228217940)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 10537361547) (leaf 9329221763))) (.fork (leaf 13087367299) (.fork (leaf 10939883651) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 17114816699) (leaf 16980598971))) (.fork (leaf 12550660251) (.fork (leaf 12550643867) (leaf 138001260109979)))) (.fork (.fork (leaf 1597587) (.fork (leaf 1794195) (leaf 1810525))) (.fork (leaf 66527500640313) (.fork (leaf 66528306077753) (leaf 17114816747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084153425) (.fork (leaf 62129856913489) (leaf 14698373275))) (.fork (leaf 4227453) (.fork (leaf 35737953542169) (leaf 136905775308983)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 34638307680279) (leaf 66528306077785))) (.fork (leaf 139105067245805) (.fork (leaf 129361999467265690067828876) (leaf 4260183))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 4489645) (leaf 70926084186217))) (.fork (leaf 16309313699) (.fork (leaf 16309313731) (leaf 66528440295513)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 123318403422878472489566344) (leaf 1335435))) (.fork (leaf 62129722695761) (.fork (leaf 66528440393833) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 51131384569883) (.fork (leaf 102158438020456222074355730) (leaf 4325715))) (.fork (leaf 4260191) (.fork (leaf 15033917536) (leaf 15033589856)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12953559225) (leaf 12953575609))) (.fork (leaf 10671579275) (.fork (leaf 12550627467) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 1990795) (leaf 16846315707))) (.fork (leaf 4292893) (.fork (leaf 1925259) (leaf 14698111115)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 55531042021381) (leaf 15772442819))) (.fork (leaf 14698111123) (.fork (leaf 4325663) (leaf 4309295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358455) (.fork (leaf 4243763) (leaf 4342103))) (.fork (leaf 1990851) (.fork (leaf 1597579) (leaf 51132995624981)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 4309287) (leaf 4325719))) (.fork (leaf 4358453) (.fork (leaf 4342101) (leaf 135804116164759))))) (.fork (.fork (.fork (leaf 65426781003799) (.fork (leaf 64327135158293) (leaf 48934106603545))) (.fork (leaf 1794187) (.fork (leaf 13422362691) (leaf 13422362659)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 109962840309806) (leaf 117661166649416))) (.fork (leaf 123158724870216) (.fork (leaf 109963377180726) (leaf 16309092424)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (.fork (leaf 109963242962996) (leaf 13422649416))) (.fork (leaf 13422362683) (.fork (leaf 13422714952) (leaf 112163608428616)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 47830836371463) (leaf 13422362643))) (.fork (leaf 91818415939715) (.fork (leaf 90718904295555) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 81922811273347) (leaf 13423108168))) (.fork (leaf 13423370312) (.fork (leaf 13422977096) (leaf 134702322573477)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 14698479688) (leaf 13422911560))) (.fork (leaf 13423304776) (.fork (leaf 192) (leaf 64)))))))))))) (leaf 1252872095844639916863203786938))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩

set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog :=
  (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b5105a881f84044607410157c3d04314102ab811d80d42054700a1015183544054f1b410f8880304012205108151c08bc0a21029f841081a443aa1029b8d0087144140102978050821040e8208110149c35443681028f80508308404fe081106a88154405171b410143c20840e82028387a08328204ff0c210420823841e821c01065080044104206910da0409ee32a21d90813bc30843142020107a0870041082074104508204404e71b410137c25441041026b8610809ac1e820ca104108144407c200910e008030411c21f110408825443681026b84488144204cf04c100a8408fe0c421c2100508308406421ca10390823041e821c010060822443ca20e510328869440e820c010fa081f84044605110528808fc140202510e288724434020c5102288614410a10263802887e441f21025f834086a0404b5001b800d81e443721021780508085c1841025b8050876441b220b9107a0813041082074101c88204404af07e10129c62440641024f80508308431220f1104108092e0d021a810408876441082024787a08364204871c010470808de0b820236810dc028418421f21060083c841e821c010060821040e8207210d908086a047f062102c8866443402099100c887a420477020f0590808ba046f0e910de0408be1842089101f0802441e821c0100608328411c21f110117408ce18421f21079083d040182084103a086c84045f08110115c6d040fc206910113c6a441041020f805082244037600a100488083c018218910f8881f82029f1c21061082a4405221c910340820841e22014e8111c1884192204910d004087e01420c210c50808043e820f410e008030410820741045082304043707e101908085e31220f1104088084e350208208107c02841842089101f0802441e821c01006087284194208e10f8880c84102207e10d408082e1e2208208103c3d0438021ca106508238401f501f3814081c4403e50203831086c4416221a0080ffc2f8437c20511056080c443a220d1080fdc2f8437c20fc10288807de034608e080f9c644403c101ef82408244403d7011106084079e3c2201ce80f1c38440c2101df8d0882844042101db806080a8203af02810c4082204090100e7831080804382200e70d004066e17c21be100cf8066c158101d38e0080042039f0be100674072e3942032080e3c017c090101c3860881042019f00cf006b8034c037f0aa1015083d0401821ca106508128401f501bb8190806de1e821ca080d9c2044035f015b0008406ae3fc2032080d3c3f840fc101a38e0080f82033f1be105f087702032f019701f04066e31c201978e00877820327018306f04063e1e82074080c5c1d04030f0f4102f04060e098219e080bfc278403c101478db08051c0b020ae105b08710202f7054107208060202ef054107c0405ce05020e610f7083b8202df1d010cc081b841b021ce10cb087b0435c205610e208090415c2013a80b5c2e041ac2013702b082b8405c21c410e708338202cf04e100b1c238402bf1c010c704056e380208e080abc2e043a020e410fb0819041282012700c0809041ac2096102b080384000101538fb081582029f1fc107b04052e0286056080a3c2e043a0207610db0836040b0219810f1082d840302000104b080902028703610000404fe3ac20560809dc75840001013785c08740412c20d610000815843c42013386c086582025f05410320404ae12c200008093c1904128200030e204048e05020c8100b080204023f1e61073086182023706610ee04045e1842009b004b83f02022707210087c7004114100f785c08740433021a610f10803da01bf0d810f60401ee1a021ec1003d8360414c20261006f4042e38c200008019c0284184218a100198035a020f00a1061087c84019e003387a081684334200328081c0a0418c204610c30403fe0d020860807dc026c01b500f780c08000401e700610fd083e82000f062100038708200e7062101e0801ca01df062103d086e8401b500eb85d080e8201cf1da106d04038e1b0200df8c208040201b700a106108036c334200c7004f8208201b700a1061080104378205a1004bc0084104100c7805083084334200c68065c0284184209a100d087a841d4206a10d508033c01ae00d3055080a841e8200c10e5083284094200ca8069c188401a60096806bc0284184218a1010087d041e821c01006082104114208c100654034e384202c1005d802fc140100cf8050830843e420c01079083d04380200c1042081c84364200cb804d820840042009f0de08031e164203208061c2e043a420d2100c0402fe0a421dc0805dc6484124100b7809083e041b0205410f1081904016700030120402be05020e2103608020201570621004b81884384200a78d108288404410097804b8680201471c210610810841041009f801087f041f81009b83e086a043781009785e080f043b81009382e0867041381008f874081e043282008b86e080402010f05c10ce080104138200838420801fe1e8201c0803dc0a043d82064106c08150430820ec107c0872040102078103608017c1a810077816086b041581007381608680200df1cc10660401ae098218c08033c6804118200c10fa04018e1e8207410da04017e1a02028105a0822040202005b80a08620200af03410e204014e3a820d408027c36040a82184107c08012e0202194107404011e12820003001d4010e1a020f810e40800fc0f0201410240400fe1a02050107c08040437020e80801dc79041c8206410d2082904170202410e208310408820180801bc360430810033842080102005f1f810240400ae1a02050107c083a040f021b810013c38040201002385c080e043b020d8102c086604130201810f4083a02003f0681000dc6a0415010017868080a040a021c810c8082404190204810c408220401021f01078081c041c021e010009c6c040201000f858080c02000700030e804002e1a0205010c808240402021e01070081802000f1a0105008080438020c008001c10041002) (ReplayFast.packedGroup 6 0xca1015b40a5e052e081107a08630411c204c10e00825c401ce0671019140eae0c420c2101d580edc051e038701778208407460f1101c186fc4096203a70191c7284018e035f85f88204400d7006b026840a3e0c421c2100508034407e202df0147809dc1402035f0ca886ac415621a010ef880cc40646033301908204406561ca081dbc3ac41be21c21005083084070e03b707a087c841b221ca102f882804064200c704688654433e207510540820843ea21d5081d5c0eac0766038701db83d0404f61fc1012540ede18421e5103a0872440fc20681011340ece0c4200a10610827c404960f410d2881d040fc204510c48821440666185101d7808ac057e03538d7886802075f02ff010f4092e384200a1061087c841942027b05008208430e21951012f40eae0c421c21005080eac05be0a010e288654435620ab1012580ebc1e8218a1013d8680430e2033101a940ebe18420741014b86d040fc20c5101a540eae1842038701778208407460f11013d80e9e1e821e51014b8724411a2021a813dc70843e420d910e5082804018e08d1013d40e8e0fc2074106f0800441e8204c10e0087c840f62013101618724205ff062100508308403e21ef1017f8168433420ef104088210411c20f410e00865c407c20011028880bec368102ff8310802840642023b0e5080e440a220f41026081bc407a20bd10d7881d0417220cb1000f80bfa073f0621005080cec059f0af101678087c39e20cf1027880e4c0426039e8167c1884384200a1061081e8414421bb10eb882ec40642023b012f872840e420a5107a0870041b620741045081f8410421931016740e7e0c4200a106108087c05e21cf10678813c4072602db034080e5c073607e10d48820840506036a81cdc3784064e04c10cc8863c4132102c7816383f02072f03630163c0b1c318102d38478803c41b021fd10cc0878843ee200c3016940b6e39221e5107a083644066d02138e108308401a20a9107b8829440426089081c9c7084072607e103a087c441e8200c10f908364401220a0102888234432a2077081c9c70841842039305288224407c20f410e0087c841b220ca100988280411a20861016d8724207270c2101c180e2c01a203930109c3d041b220ca101098218207271c21061082a8411220841028880e4c104201510d908130401820b91079081dc432a20a0081c9c7084350208110430838c4172204c10db88280432a20b7081c7c07840001038b861080e1c104206810d408724410c202470f2840e1e38420ca10d9083d0401821e51079080dda07070c2107f0831441ae2037b0ed840b5e0c421c2100508308405ae037f81b88288437621d7105d880c840476025f0e5081c8414a20f410e00836c40e8208a103f0820841fc202cf86b8876c205af06210e1080284043e0c710f48819440ae218e1068882b441e8204c10e008744401821f2101588364432e2097100b8804c411c203110f1880b440a220a510da081f8405ae0a01046886ac4156219510e48877443502001b0408879c4396102d78e10830843322027105488214439221a91040880b5c1ce2067101674087e0c4200a10610868043142021f07a08168433420841040840dee38420db10d3883d0409821f21053880dde140208d10e4840dce1f82036f804d80ada06d708910d288093e14a21991013882142029f1c21047081284380200c101f080a8414a21c7104904085e0c4200330d0040d9e0c4200a10638811c40b8219c10de08083e010603a08155c028430e20871003887ec41f6202ab01078087c0a220a5101b38708407a20bd101af82a44042e07e103a08378400220f41026087004194207b100988053a042f00a1078886244042e02ef01a586d0206cf06210e108680414421bb105d88097c06ce01b101d88093c3b620ca107a0836c206cf0c2103f081d0400220f410e008328411c208210fe080d8e0b82081081afc18840b621c51010d402ce3082050106c0815043d820941005940d6e336209b081abc06c43d62034681a7c0a0c10410323819183c44042e034f0da040d4e384200a1075880c8c1e2206b10107809ac042e0a510da081644043608d10ca886ac41562034f81a586a0410220841047083d04380202b106c8870443962001a81a5c308410421dd100a88130419610323831081f84068e1f11025880c8a042f0741000883d0438020ca104708085a068f07e10c5883784098208b081a1c03040941033f8e1083084016208d10f988006c104101db80ed8128204371c21010d8280202c70ac100b183f0206770e91011b8058c1581033782e08218206670c210d408031c065f0113041040cae1e8208408193c7c44064700c1004882942055706210e1083cc40e621b31021082cc416a202aa818fc08bc14a10197831080cc43a620a5100cb82482063700a10698814c4062f07e10189c06bc1f81019b872881d041322193103f0407fe38420c2100ff8066c158219510328863841a220f410e008744412621de10098823843c6209210de083f04368209510718872440c621a310518808c2061f1b410e1881d041e820c308185c10c410610307801887f441fa1030383e886f4205f70bd1017d40bfe3ba21b40817dc0f443ba102f787a08224205e7185106e88214205df06810d408204405d705d10e88867443921013380c081584026619808173c274433c201d10f6883b4205c71d010cc081b841b021ce1036886b840006000105708078205bf0c210f9083c841e8200c1042081d043642081103f080b6e35020c51041040b5e35a21e910c7082b44380200c1047080b4410221cd106d040b4e000605608167c0b3c058f04c1016340b3e318202368165c264419a102c782688634205871c210468803441402029107b040aee164202bb015fc028418421b4103f087d440d220f5106c882e441e8204c1014b80544044d02bb861081d0400220f410e0083644194208e10ec8820440d0202b783a88208204570c210c50808041e821c0103a080a5c1142022a8159c02841842)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52b83108708408fe052b0d108288432d2096905f08148c00221c010ef08088208ff06210e10802840e621b3100b4810843cd20d290734811240cd20dc902e482f841452052303a08378400221e3107a08130438021d1101588178439420ca10014823841a221a690e9486f0408fe0a690134871a20a570be10295831a408d2186902418148a0a7702810f40816a4311208690034414ae1b9205330c9487ea409e605230da083ea40f521e8102d4413ce0e8200110f1883d0438021d110c5087284194208e10688801cc08fd05338310817240fc201e783a0800443c620f410e008744431421de106888046e34020073008d813820a4f02810e8086ea4175201a10f5086a8407521da905f08120c0a460da90f40816a434120d810090833041c0205270cd4414be1352052f04d0806843d420ea10350806a4354201e70f54414be3a02000101698788412820d8102a0804841d5219010005878440c4200a1029782bc418e206a905f08140a0a5f1c21029786aa4155202a90c24837240b920be103f081d0400220f410e0087284194208e1004d803ba0a5f0537029782cc416a205330094414be184200ab0297872a4195204a90279862a2015700a1061086d44115200a90f9482f840e82001107a08700431421de10055414be0a5e052a829bc1884384200a1017883ca40e521b29059480ca41b9205c903f081d041bc20f41026087c8400520a0107e4874a20a671c210297810841a52044906e48172417c207e10103c1d04040e00108279c372404c5000b8700833043d021e010005813cc1e11052f80e7814a43252092906e48172417c2048303f0414ae049208490094878a417c204830291838a43d020cc10700818a40a4f0dc902e481f820a471a29051486d02090707410f1883d043a2218a10e508344400e60482828fc7e240451051b8e148048a0a2f0c2902354144e048205610287c338439c202e08285c10a40ac102638e10817240fc2074106f0800441e8204c10e0087c84105200290098828043f920fc901318724204870cd10121863820a0f0281076481f243791050385e480f2419a21dc90688837240b921d110f1881f8209ff078100bb8049a09f70d010ce481e041d02024104e4807243d920ec881e3c74040d920781009083e041b0205410f1087d84078e0126827bc2e043a02050100598150419120e4104a08049c07760180825dc1884359204ba8255c3404170204b700808380409560781009082b241b021fd10cc080b2401e21cc900c0878041e121d890c848180409e71a110d84413be3c2200ce8275c708418420cc90273c1324392104e383108632411921a00826fc1884384218a10f90811ce08e61a00826dc11ec019d04d780648208209a71ab10fa483d22099f1f21060083d043802074903908109c396104cb84108131e0ea218d08261c2284012d01cb87a083ac4039504bf80508628404021f4107a0870040182074904208228411821cb1004b80c8436920fc0825dc2d24340104b785c0861040a020d8102a0804841c82012703c0812ce068201808257c061c069104ab85c08049c388205410f608752432020d810fe88780433020d4901e9806040a9209888253c3ac406410427805086524084d04a380608127e11820320824dc30843942072107a087004108208a1004d8125e056e01168249c79241581047f8050811ec012e0ac1027083f040a62047e8033c1884158204e1024187924129200668247c14c4029203208069c7924340101db8083800cc008201db00694122e019e04878229811ea090700a10560813841c92047f832480c8208f700a10d24829240641047783108028439e20cf101248170433820f510ee0810fc1b2104738e248280208df06210050873c419e20c49044481704338204e107a88091c0ca1046b822486124019e08488233c17040091041f855080a841e8200c1065081284083d04638fc483e2208bf0d01014081e24371204808141c025c05060650822dc280408af0b890ee04114e39420721046083d04380200c10550830043e8200d28227c000408971909021b4111e1e820aa104904110e0442043f87a082a82087709890f84810aa086f028901c440e3e3a0218410280836040a8206d104a080e3a08671d8906c4810be0b1219888215c2424131201890f444109e1d1203208211c71440a21041f804b83f020837054104a04105e3c420000804bc30840f8200968209c3d040be1040f83448244208171a890d004101e151202888201c0e04391203ff8f048350207f70c890000403ae1d220889007586f0207ef056102448622207e70f410e008328411c2082101f7c1d441f8103eb844481704046e00eb842083d04011201c1007540f9e00221b4081f1c1e0402ee004681efc3404170218410cc080f6e02021f0900c040f5e0c020f09038486c2207a70d010018803c402020b09018481802079f1d0901e5c342403c103c78c8480f0e0ac20509000040efe0762032081ddc64240001024b868080a041212050107c087204120201090080810c41c02188100eb8120419821e09070487c040c1103b3861086a4417c20fc081d3c048407070d810d0440e8e1a02002307408120402420431007140a3e01420c2102d0866841021032381d882822057f01d7004040bee0c420511052880bec057d016780b383f02076f188100eb809ee04120080815fc0bcc340102978ea080202073f1c0900c040b5e0c4200a1016b8302403e20fb1020480e7a05af00a1061080b5c052e02bf01d7c0eac33420809043880024102203af0420823841e821c0101f08144414a20591013d40afe0c421c21051086ec43ae21ff102d880aac073e01b38590806cc057d029783108708401420c2102d080eac14421bb10ff8816c4055602bb01cf40b5e0c4200a1057883fc43de21fb103f880b5a075706210e10808ec0a220a5101d58164404e21c71054880aac075e0b210115868040de20191018781a44052e03b707a080c8a076f0c2103a081f843522036a8191c308401cf) (ReplayFast.packedGroup 6 0xbe102e38060435b2052e82e3c16bc07ce0fc1056c8147c16b105c382e4816fe0fc21d2902ddc37840982002882dbc340439b20f5907cc4147e1a02051f04c483304031202d900808304439b205b387ac824420a3f0b81066c8147a0b5f0dc90d1482ca418b204d9012586e04198105ab861081f840a96001107e08700413e201310e4840fbe31b2054b01f740f6e1a020b8105208690411b200d901ed4132e04921f5902654169e1a020a410d2083d640612010082d1c37241ae2075904d84167e18421b7107908130401820b910d908166e01fe082082cbc6d6416b100ff8d40803fa002f005901ac8005a0b270c21029081dc41b220b9107a0813041082015101b94163e1d0207810df48018402020c4906e087564065104cb861081704378208410c6083d0409820d91065081344066e00d103408132a0b170d0100018788412820d8102a0804840a02052f02c1c3a040f0205870df48160a0a5f0d590ce480f240a5d0587868083a040f021be900134160e0116053682bfc15640abd057b8cac815de00c21e810624815ce18b2052305148062c34d1056f85c08740408521fa10740804841f020d8102a0878840c82056b80008159e12b203888257c148c145204af03a04158e38420c2103a88208419421b2107a08030402b20f210500870643cb2030082afc7084108218c107a0813043e4204d1050087064001d015f81408740402be03e70d148157c18b206890f408156c1b021a09072c820640cb21a5900344156e024203810cb08330409020a5902b04057e37820fc1012c8157c02be052302ad4057e1842074107a0817841942015f062c828a406921c59015b4157e3452055b80af831620aaf1d71059880a3c315208e1008d8700405821e490005c6384158103ff8050828243e520e4900d540ece07ce1bc107e08026c0766006783a083d0439420ca1006d4151e0142045902a88094c3e51015f83448057a07cf08e102a58700408b203e680afc057c049605410c2c821643ec2041102a381582067700a10610814ac0a66082107f08027c3e52040386a880c82076700a1061086d040fc2095106a880ecc08d7189100894079e03ce0620808dc1884108208e1025083d04380200c10c50863840542011a8089c20840226032082a5c3084108208e107a0870041942001100d3c069c10410547802c8304202bf1be90fcc82fa41f420f9903cc81604373105338650822841e821c010328808040a6505538420823841e821c010c50863840a6503eb8ef0877020a5f0b99040080e643b320d9902cc810043332052f04d480faa01971c21010b8041c37820a010250864840a8700c101508088207d706210680802843a020e9101f58266415e20c7100cc82ba4035200010f0886da4128202430fe8815040a861e9881f5c78440c420d0100508740407d60e990e78833c40d3206e907508000436d209410fe8815040fd20501008086fa41f42021905f480924046e05c104208091c1ea103eb83108740407d61ff10d4c80b0401960553004c87c6405d2015f00004154e0aa61e210db4836043fa2038103f48151c36320b1900af4151e0a8e054b06e4868a408be046b00af808641c321e8107d04154e3a0200010cf4873a40aa6054b0d148100a019709a10d5080ea40a961a2900654057e1a021e210db4825041b021fd102a082a64024207e902808040437d20cc107d080a6404320be90e4c8057c193200a90f2480cea02bf00a10610811ac0b4219a10e548076c0951046b82a38152c34521dc102358778402be00668107c2224048503eb83108340438421d0105f080fac144204990c4c822643dd201a10cb48000436d209410fe8815040fd20501008086fa41f420be9015482224046e05c1010740fae0c420d010050830843a0203eb01ff8268436a208a9004c87c6405d21f2900008002c0e8103eb8680874041e320719059883ba43d420e69000086da412821fd102a081fa40a0201010df483e8404320be901f5804a207ff062106808740407fe19e90d8c82c643542028f0000821040017094107a081504314205010d008153e1432010081ffc151c0a961a29006580ffc0a9e0553000580c6409de1d1882a9c6ba409de18e88005c74040016000082a7c346409de051881ffc7404080600010f10836040702045f01ff4100e05021d010484827a403d21919048c813a40d1204110201803a207ff02810e808242400021e2100058360402321e19070c80e043912068901ff4032e05021d01048486ea4175206190d0c836a401961e810f54816a40d121a090201c36040805000b83108340436d209410fe8815040fd2050100808286437d21a0107d08628404320be907a082a84108202210de08119c383200068235c74043b520c1906748106432520c69023583ea400021e810db4825043fa2054103f48002c0495054b8680874040a4e1da9060c833a4083219290000813cc36d20941029186d043fa2054107d481ea40fd20b69028087a0410320101000c83e820a8f0d010e8080ea439d21fe9049483fa4000204ef0db4825043c521fd102a08150e0fd205010080814fe37d2000b85f483e820a4f00a1024186d040fc21fe101d880c840a571ca1046083d04018206510fa0814ce00e600668297c340405021d0101f4877a41bd205e90297867a413d201e90f7483ba40dd21ae9057480ba439d20ce90f0882f84135204830291813bc09d218e90f40814cc11d20e010660804841b0200e90281c1a240821053386e4814ca0a5f052f0fb4878440a06052b05808149a0a07062100508740415e20c7100d48000405a60be10f10825040a060d8102a08002c0d51052b8e8083da41d420537000080b4c3c42094106c0815040017012107548640400150527831080284184205270da8822a437420b5103b487ca417c207410f1883d043a2218a106888680400e6094902704149e3a020527000080b4c3c421b6904a0836043fa20541009083aa416d203690c808002c3ad2053b029580a3c1ad2056904708074c0a45))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5410f1083ae43ec2015e82f1c74041d020121056483e041b021fd102a080b2434121e21075c87d840c8204d7069c8057e0ac2015f01b08042a09af0b810e8082ca43ad2001700af81ae4067202b902bb80e2400020c490d5c8135c0b520c5880afc74040ac2013901b081f6400020c590c848156e004e0f41042081d041f8207e1056c82ae403c100278610817841942034902efc1e441041057785c087404067202b901fd80e2206b70b8101d180d6c1652001702bb83a0402420ac907c0836043fa205410cc080b2434120e590e5c87d840c8201810eb486b643872053702b080a2c18921c0901c482564197202108145c3084097204d7062c816a40a7607a90c5c80a2a09af0c2105148148c0e820f4102f08328409ae034882bbc34041702195902f7815dc030219810720836040a820121028081e040bbe010081adc34041702035b0cac817bc0aee01810cc0839041b020541009081404004e078081adc2e043a020e81009083e041b0205410cc0878843ec201810d6c870e40ac20c390000862e40afe00e382b183f0207470b8106e4868a416520c5903448010c0fb2002302a08390430b208590fb0806040ac21e8100f782fa4074505ab85c083564339203c9045c802e43e720c490194816ac01c60dc90d1482ca418b2068903ec80d6c0ab60d810cc08057c0301035b85c0817bc3d02017b01254038e07ce1bc1012c812bc01c6035b05944038e17021d01007180604330204390720860e40dc20d810fe8815040b021ce10cb083f443db20f39076c86b840ac2006f002c830e40bc60c11000080724082207390770401be1a020561002c8304417b2001902084038e3872015e82d5c170c0b5e05ab066083e040a821f6102e382ca41a7205610257c04e40fb204af062c4171e002e05da82d5c65640bde05aa82d7c372416520d3902d7416ae1a02035b0594834e40b5605610cb08171c01c505ab809c81f640b560c5882e3c7dc43fa20d4904c48062416b105c38e608136416520dc902e14173e1d2205ce81e3c052c0b1605ea80a5c2e04367204b702cb815ce1a0205730740417ae1a02015702a0814041f020e8103c0817bc02020e010594837240bd505ef8dc0817ba0b2f0f8102a08165c024d05cf85c0874040ba61b3902e782f24096e05f7009083e041b0205410f1087d84024e000300a5417de1a020e8103c082ce40d9203290080875640bed05cf86808173c00061e2104a0836040a820121028080f1c0b8e057383c081b2409b201010594837240ae505c786ac86724079205c681e3c33041d020b3906ac867240b8f032902e3831220b9f0b810e808173c16520dc9000b80f1c0ae6006f0740804841f020d8102a0878843ec2014b009340f1e0bf603c70255801be079205db019487d840b92054102df83e0400dd04ab868082e043a0204b707408040402420f810364836040a8204ff0f1087d84029703390c848052a0bf70d010e808356409ee0101036481e0409fe0121005b864241b020c89020b40f1e1a020b8101ad812dc020206c903c0813fc0242033906c080f1c3a7201c881adc0f24065205c903f0837840982002901ad4173e09b20d3902d78173c0bf6195902558158432c21f710fb0836043fa205410c20814e401d2193906a4824e41f02078106ac80f241892032901f383f0415b20b590dac8147a0957013903ec8316409560f4906ac8078a0bf71d0102f1833040a8201210564878e43ec2094106c087f440ac202c901b081f6400021e010c8480f4c131105cf8e80815cc1982012107c0836040a820e390f1087d840c82056101b080004321206390e2083564051105f78ca0831220b5f1a29062c81f640ac21f6102a083e04005619c902d74174e0b1605d282f1c34040a020f81008083804198105d38d1c8174a0bd70d0100ab815040a020f81074081e04398205bf02e480ca41b82057300804162e1a020b8100018788412821ae106c08150439c20121028081b8403021ad902c58163e1792058e82e9c174c0bd605e302fb82ca40a6e0dc901e48055c0a820f810740815ce3282057282fbc17dc079205cf0194417de02ae054107c0800ac1d0205ef862c865043452057382b9831220b9f0d5906248173c0be71bc107e0837640ac505738cac86e040ae505e386808178c1ab219c901e4831240652053702f9804041c0205ef02a0828e41f020cc102fb8092c039105f785c0870e40472015e82f7c2e043a020e410fb0817ba0be70b810e80861040a020d8102a0865841c8205ef84a0806043872015f04b08179e0ac20c3900004178e1a02015702a0814041f02010103c0838041b82053682f5c34041792015702a0814041f020e8103c0817ac0bc505d385c086b6403021981021c8390430720d810fe8815040b020839054c804840702196100ec800e41fa21ed9028083b640db205d305e483a040f0205e702f5c65043fb20c4882f3c34040bc7010106e08175e1852032882e9c34040ba60b2906e48005c0bae010102ed81e040bbf1cc106e08170c065105db86108356407920c4901948172407ce07e10de081d041bc20f41026081784194200290410826c438b2095102ac80d240ac207d9062c4175e1a0203e902eb80f240652029902e4833040fc219590dc081d0418b20f410fa4817841e9105d78740800fc32b21941062c831243e9205ab82918062c1e91001786b88168c0b7607e082e9c34040ba61a29062c81a24090207d902188156c3702010082e9c30840ba603c901948005c1fb20fe101f7c0fbc0b5505d3868083a040f02002b0cac8380418b201010fa4865041e9201e3862481784031e0522800bc34041ab20c4901f386f041f820259056c82d64002e0c1100f180fa41c020cc100e481f6437b20bd880f1c0f643f1201e302e54173e07ce1dd902af4172e1842088906688194431c20f410e008328411c2052f841083764378105c785c080e643b32000302ec8788436d209410cec86b841b021fd102a08160439c2012104ec807643db20501076c81b640dc2) (ReplayFast.packedGroup 6 0x4e1003b874c40642092100a480d0e054203430de041c6e0e3602c1039183d040e3d07238328821040c460077035f41c7e01420c210e5081c7c158218e10688870043a2208e10f1886f04368207e104a8835440d0d071f83108028406361d310190824843bc202a10e008030431c204a10270805243781071b80508308403ce011b03f083f0437821a910c488063a0e2f0741000881c4e1e821c010e508328411c206de8387c13e43781070b8e3480fe20dff0d010140874041212010102db873641eb209e904888304418f20001054481bfa0e0f0909037fc1bfc0711070385c080a04121209610620818ac1822065a8279c13cc0a4506ff8fdc87a220df70bd902088006437b106f78140874043bf20df9077c41bce3a0209090371817e41912057702158000413121e89016c82be433f209f900fc8117c0ddf02810375c02040dcf1ef900eb41b8e1a020281077c81be4322206e304c486be415f202f88371c740439f20d39067c4016e1a020a9901c08016c053106df8de081b6e01420c2106ec813e41042009f019041b5e328202888045c34040a020f81074081e0437d2008a8369c798431f21f010e1441b3e015e18808363c3404061202990fdc823e20a170b81007c87de41b021fd10cc082b243ee20181028583a0200af005703c040a0e111205cb0141833420d6f06210050813241f8208410c60823841e8204c10e00862841ef21ca104b88134431c20011035b81f84368206b1036381b2e15e20c71066841b1e0c4200a1019081de43fc201670734865a409761b79013f835c40ce106c385bc80de43af206bb02a581d441d6206bf80c786f020d7704c902a583f020d6f06210e1082fc431a21a2106bc41ace182200e902bc8196a0d5f1fd1001841aae38521e608353c1a3c32f106a38fe883ae20d3f1ec10e20419ce05720672834dc37641041018f805083084031e08210650822841e821c0103a081c8408061b4080c7c02841842055104a880c84031e1b4082ddc1f840b760f90834bc340431020d4105848004a0d270dc90da04063e031e1ca08117c02840122022f0060835443e221b408129c02841842089101f0802441e821c0100608728411c21f11012986d020d1f06210e1081cc4366209788345c3ac402f1068780508308439420ca1010541a0e01be19808129c25440d2202530408419fe01420c210d4883c440806081082c5c74043c421e7902c5419ee09ee1c090059419de00221c010470826a4051d020b810580c8200c700c903c88018c004d06738c84807820cdf0c21042081d040fc21b41055c8254403c20ad90408419ae38421f2102f08199e09a60a008315c74043ec209410315815820caf00010fd0815820cbf0c21032f83d0419420821033187244026219d10e0087444002205d1032b409ce18421f21079083d040182084103a086c8404e61bc08311c188c184106638610839e438b21b4100d786f020cbf1c210610822443ca2084103a08144439221bc10da08094434620951031d4196e17b20911033c869e20337089100cd829420a270b8100b7806043872016b02894195e368209510de04166e18420d9106508166a0ca70ca10327c0cac3781064b87308020205af02d701244191e170202810e808016406b206430e1c80d840fb201810cc0839040dc20d8102a087384070208f10c808320435c201d70f008000401021d0903804190e050205610169865843ec20d8102a080b241d821c8102408075c310206890040878040c7f1f010380418ee184208210650805440c6f0f4102608794414f202310e48418ce05021981021c839041b021fd102a080e043db20b690c808320409021d69013c8044438f200810d2c810420be702810e4083204076d055f83dc86ee404921f5901e38157a0b170ee10000415ee08b2082080f1c078c0af6058b058087d640be5062f8e80804841f020d8102a0869843c421f6107d08158412c2062b863c800020be705d30071c6ee40abe03c701244174e099605d302d580d6a0abf1c210ddc809240c4e0a010f2c8157c05160fc082bdc2e0408f209a90748861e410f2061b0c20800c40a0203b906c087f440a8205810cb0801e43d820b6901b48390412821db900c08000c35b2057b00718356407920c49019480f9c0be5028b804d8158a01c71d0104848185c02ae04770e1c815843d1200e301c48702412c20c4900008718418721d6901454038e3a0200e10fdc80004065218b902a58038a0c4f0c210f908167c1e820623842081d041f82061f8d4881f820c2f1bb9023b4078e17021b3907dc8078c0b3200030f10825041b0205410090814040c2e061b86808098414c20100830bc15cc11720b0102e7c173c099501e380f18184e0f721f590e1086ee4049203c7050087c840b3e060f87a081d4410820fc081e3c23440b2501e380f18171e04920bb902654182e0776012680f1c078c0c1605c701e38178e160205e282e3c356407920c490194812bc0b860cc107c0815043ec20561069c82ca4002e0b0102ed866e40b9d060b84d48182c1ab20c49025783a441a02026105308040430820d810cb08171c0ac20d3905944182e1a020be1026bc098414c201010c20800c40a0203b906c087f440a8205810090865843d8206d105b4825043b720db9026c8135a03c7195902f78078c0b7209a905f08147e1a021d01013080404308200310280836043fa205410cb087b041fa21ed90c2c825040a3e03610085809ba0a3f0b810e8081584067202b900dc8147a0c0f0fc103f086d040bff095101134078e03c605ff05808180e0b5605ce82ffc66e4160205ce80f1c12ac02be03c78cdc80f1a02bf0b0105c08740402be0b29000b809bc0ac209b9019c80ae403720781009083e041b0205410e9c814e401d21e2103208147e1822000102bb80e241512050300e4412ae32c21f6106c08150430820f8102b9409be1842013903ec83164004e0f4907a087ae410820741026086f043682015101374057e3a0204d9069c81e0402420ac907c0836043fa2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6690015834a20f27064f061041e3e3fc20459039f41e2e3282010083c3c06143d09078381408320402c2077f804081dee31f21f010f3041dbe1b020ec0810dc3084020a1a910f02405de05021c810640805840d9e00af004083a1431f10693834283a0403971a850113c3604024106cf814081b3c015e0a850c3041c9e37c2028483a3c04bc071102cb8050830840596074703938089c0d7d07278610868a4190a0dc9039381d0400220f410e008328411c201cb0de041c9e184207270d4881a4c104205510de08210431820f41026080ac4011201c10e4287284186219e100b8805dc10a10693865083d041082070e8393c028418421f2906a881de40d22035f0de083344108218c107a081304194218f10cf082084020a1e0504c841d1e01420c210190872840e420f410e00821040e8208a10de081d1c3e52073b84a880ada0e8f0c210d4881a6a0c9f073f07ec8193a059700a107e082104318208e107a081304380202b1004480704390a1ca106188328431e219e10c7080044064202cb0d14832140e8e1c05066841d1e1322017785d0870141842017707f081214104205510e1886214338203a080bbc028413a21f2901ff835440d22088500424110e01420c2104e8861c43e0a1a39075883f04108218c107a081304194219e100e8822c40f62044306988392408920f0500bb83d84317208208221c0a040646044901e480c1402ee07810c5c804841302068706c08160431620ec10ec081c14057d01778e8080f24060a002b00bb81e020eef00a1061080b2c0e7e18b907ec8193c063607170da081f8408b207910c4880ec403620e6903348058c08920d290d828740434721be10cbc82c14060a002b0740805de0a8201210564826041c821e390fb0874140c82094106c087f440b020001068283b040a0a19050482873243b0201768165c028418421871035f83f64059602278d48804140fc20de10008878c409821c010e88863c433c208e10688878143782099100a483342059700a107e081aec318208e102608700431e218e1000886d040ef202ca8327c193c01410167805083f040d7608e10e008004436820779025d8059a0b9706210e10802840ed61a21051086ec409321d710ff8813240b961871011383f04318208e102608700409a218f10c70800440eee1dd9070241dde014206bf0da081f840ef20fe101654089e044e00d303bb80d0c0c0902278d028089c3bb20dc901108110c14090227861081afc35220737838b81f82088704c104b8813440ce2030082e5c172c083e022082e5c02840b9603210221872820b9700a1029887f0431220c21038b8172c3e5207e10d14808840e6e0aa106ec808141e8201c104e041cfe04ae073e83a9c1d4c1bb2022700508059c09c20747039d4089e1112074b01138034c3452073e83a9c18840142035f019f86f04158204e1042086a241e821a010e5086b040641076b8310802841842076b02d0866841012004104208630411c20f41026087004314204d10c70801cc158204e10d44868043a62040500bc41dce0c42011b0e98824820ed700a10610813240ed6077303a98328411420f410e00821040e8207210de081c9c06420257029887f0431221a290f94825440b96073683a9c1c9c0ea501cb82a880ada0e4f06210e02813e406be1bc1066882104100a0f4103938022417410753805081d4c378201cb042041dce01420747006981dcc0d2603210e5083d040ca208410d2881d0409c21bc1010d822240edd06938050830840eee035f0de081384318208e103bc81a4a0eef00a10610805241aa205510270820841a221a910e88878c43e5100d38650822841e821c010328821040e420767824786f020ee700a1061081dcc09c20651068880d7c1e821d110e50878c40ece032083b9c18840142077306028052406be033f006982b020ee70621005080c84394208c107a0803040ca21f410560879240815076f861083f640c461a29011341dae0ebe074a83b3c15441aa2082107f087ca20ec718a1010081d6e1e821c01042081d6a0ebf007301608080402361c0103adc130c1f81075783288638406be0f410e0087284194208e1036d41d4e18420751034d40cfe3142033f010041d2e0c4200a1026483f0402ce016304208630411c20f4102608700431421ca10268800440e96032103a7c6b040815074b831080284180a07790d0086d043a6204050eec82fc20e8f00a10fe0814c431220ac1039980d7a04370c2104108063c12a20dc9042887ca2067f0f410e0082104114207428397c70041142069a8073c3d0401cd069382608700402e200110f9481a4c0e5d035f8328863841e821c010650823840e8700970de0412ee0c4200a10264812ec30e2074300a48354436820de10f18813043a2218f1068880d7a0e870621005086f04318208e102608700431e218e1000886d040ef2035f866882014132106bf813f81afa097700a106108095c0e7e0fd9025d8193e0642018f0327872820977031b07588188401420c2107e0809dc108218c10470812ec1e8204c10e0080ac41ef20d9102688638400220cd10da081f84000a09510358868043ff2035f03a180cfc3cb2021a83a1c35e40d15073f8050830841042062307a0872840d0e032103f0806bc013d025780508328411420f410e00821040e820721012b83f0202ef0b8104ac830e4071204ff02b083fe40de60180801dc00ec02ee0e80839dc0c84036e06508113c028418420737019080e440e4204c10e00832c411421dd1011341cde01421fc10c4880d2c3e5107338610819441a220f410e88832843c62082104a887ca2044f02270f9441cbe352208508395c134417e10727831086f0410820f410c5080704340207f901d04111e1a02028103c08048415920f8106c087f440a821841076086fe439721f610080802040ac201df04184123e01420ac102478138200ef06210560801dc3a6204470e5041c7e17f209210550877841e821c010e508638400ed0723802c80d640c8500778310802841582) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b0e00823841142052e844fc0c943a4a19e107a081304314204df02b8801da0e170d25029281c2a099f04cf06104226e390203eb80b081b3a097f0c21025f8138c099f0201039780cfa097f06210e10812fc340219250e588133c38220a010e0082e2407d50897814080204124a087f0449c222c020601e101c781b441d72012506c087f440a821981072c82b24007e088f874081ebc0c49088b8680831143f0a0d810e70861041cb20045008083a0432821b810312421fe1a0209d103c181dfc0f9e0541074080404024a194100f08789415b2055307e0421ce10e6051b814087404000207330f10825041c4a0d8102a083aa40a35087384e880d84019e00248441c011411061ce10fc241cce1a021d0100008788436d2094106c087f440a82012101b481404007e0783074081e2c0c49072b83c081d2e024209810022836040b021ce10760821de3b021f850367c0a04015e06cf0c7c8350410d200808441c7404344a07d2842dc18841a0200a101408274410b60781009082b241f02098106c087f440a8205810c2082894044a02c9071c83b043c420d490078873241d721f610320876040ac208830ea28776434520dc9043b87094118a0c250062867143e8a0f450212820940fb2002505f08126c0b5e07050384810c4010201010fe28286406420217075883f043182074b026087fe40e5505af824083f140c0108778287866e43a021a2906e480f5c13120389009d8758410ee05af03e280d140fb2073301bc416be014205af043986f1410fd087785e2814a40fb20cc50399c3404050203c500c480f3c3b8a028900808020432821b0106e28171210e706210050821cc15e20c71039940f5e3a0219090ec4800040a121e0101eb861a210e7098902e581884384202810398816140f3e0d29033487c140d2e00810ea08110a0b5f0621005080bc439e20cf10d94813c40b5e04ca8441c1884014209d1044180bc439e20cf1079483da40e521b290ce2813c4138a01e28441c220c3eb208728441c143c33720b0103108028411060af10638807143d8a0ec503994220e01420c21044186d4437420b5103f0800443c621c010e888778411c20d1103d1c6f040f4601e68441c220c10ed088783b383f0211071c210610833240d8a1ac5056280b1411060989009d87314198a18c500f082ae40fc2074106f0800443c620f410260870043a2218a10e508134411c20d11003981d9c1c0908838dac8331210ef0877043fc2cc40b95087780508740410f619090000862e410a7073f0c388214a10f700a104c480e24027603850e30809cc106e1871039f819bc1e82008900e0821ec098a0ba1043b421ee318a01e1055c81cda10ef1c210f42828041bb20b8904e041cce16f21b5904c4804ec19a218c50e30819cc06be0ab9039940a7e01420c210e50832840be2029f0190421ce13a208c5006287d141e8a084785808172a10b71cc1026c82ce40c4200a1042b8216c1b92085f04318211c10df0af103a28772410d705c90433c1f8403260a088431c0284184209d10da886d14168a0c9903f083784098219e100e887b443c09085f8c54817240cee07e0842dc0d14195206a904234215e0c4200a1017883ca40b8603288423c7d64108e05bb042782c0410a7079f02e54213e1352084b00d881cda10970c6901d881cda108f1d4506e4814a41a5205ca82ddc708418420cc906a2864a40a5205c902dd40d3e3782041301a78210210870b8104dc806e40f020c110090836040a71083f83fb80a6210771d0103208250402560388841bc1afc0f25083380e483a02105f0d010dc0873640a8a19448287c740402420f81005b836040a821d610f108182a00af0b810fb080b840a821ce107c08338400ad06ab85c0826e4067204fe8405c2e0410160541009d80d043b1207810564801143fa21ce10e6487e140d55080b87c08251402c2078104058798210570b810415815041f020e810214808e40ac2050f01c4420ae17021f610320815841ac20388809bc2e04026e082b02a083e0401160e810214815843ee202e10fe887384028a0ce1042280e2210571d010fb0825040cad082785c081e0c0efe054103c080d040275080f8e80800043c42080f0db44208e17020c4500b087e141b0205410e708610433020e390320801140f020e8101a08207e0f5e0436840dc6f0406be033f008d8124e00e60492840bc340439b201c88209c6f043aa2041304204204e17020e8100908360433020d050d42806040b121c090f224203e1b021fd10f6083914086d07d7868082e0432c21f710fb0836043fa205410c208660439920f8100b081e041d021e6103eb8040437d20181026c8202e16721c288403c1e040f960e808401c161c09b2018083e5c2e040f96003e83ffc3a04074e1bd082c5c19140b15044b8e8086914089507fb8522804020fef0d0105c081fce028206c900bd817ca0fdf014102f941fae191207e7812281a120fc7054102808169a02771d010fb08190412820561009d80e220fbf078103edc1ebc1d0107d786e083804385107d38057863e200ef0073003b41dfe0502012100228360439c20ec10fc281dfa0f9f02810c20871141b021ce10622811140efd07cb8f4081eaa0f5f0d0105c0865040f5d07c78eb080a220f77004503dd87384308a1f850c7c41f0e17021d0103c083a041b8206c900c0810a40472056101c481efe01c2084483ddc0a040242004506c0873841d821f85004083e1431f107b783108028418421d010190872840722072107a08130438020aa10f28821040f0a1b85045083f043782082104f880964170a1c910e3082e843b8201390000800141dc203850ec241ece1a020b810f108250435c20d8102a08738402420501037081e041d0207af8080801840f5706c900c0403de1702198101cf803da0f4f0b810c20814041b0205410090839040f020e81059c80184030107a3831080b0409c20ac106c2874c40c09079f8310870840e6205850cc286a643cd20985016541e6e0e2e1b4083cbc68a41b92) (ReplayFast.packedGroup 6 0x1fd102a08160430820539007480b240eca19390d42838e40af21e2106a48141401e21905049c824141d721e410e82876040202000101408274436ca08e7061482a9416720b650475802041b8a036503424239e1a0202810484864240a1e08e704c482ce4089e0dc50eb2802041b4a01f3045d87a2211cf0d0105c080a0412120cd90473830440dde044f06e2875941aca00810d3c81514328a07ff0eb48742403c20565078041bbe11d606ef00fc867e403c21965017c423ae03e609f90cfc4239e121202d904b287a220dcf0d0105c08740413a219410582804040f6618410018814040f4e000106c087f440a821c6103b08048402ca03810f328399403b21ec1075481b44394a066503c08651409b20341066c81b9c0edd08d78d328014a0dcf0389009380e143d9219b903738061411ad08e380508308436a208a90c324237e050201f3013287c0418c20672846bc235c03e608db81048099211af02810040829943a8202648373c231c119608cf03738234e18521dc88373c175c160206e68467c30a4193108cb8614864a20dcf028104618020438ca06d700bfc05fc0dcd06d786148319211871f0500f9822ec118606d7023283692118f0c290c544230e050208bf07a0821041f820ad9033982a14090108bf80508308439420ca10190820840aa2029e845dc342408c508b381408740411661a25004087c141175004f868086584009e1f60845dc74040fae0e81009083e041b020541068286a143ec2064102b080d843ac21e4502c481f4c115f1d8901c441f4e13a21c25046283094018a19c50fa283d140d27002505dc8073a0faf0d0105c08028413a21941058280404308207a706c0810bc024219610f6087b240f020561026c80d0406c20389001287094118a19c50fa283d14154a0825021282ee41b9205c902e087d640e2e1bc10c328210410ca01ba8459c3404170209d10032804fc085e0dc50080861041b0201210f6081e041d0203410f6480e240edf0c290552410be1a021d010227836040242196107408158432821d61021780402027f0d010e8082ce40f4e07810080804841f02194106e2836040a821a850fb0804fc0d090733868080a043a02073303bd8225c0ede08ab845b822ac11661a450fd2863e43cc21f01004081f5c0f9205610eb0810bc020219410349410be006203b903d387f440b020fa503d2810ba11670833045981f4a11570d01062287e141b021ce10c20801140095044f8680861041a0a1a8500808162432821aa48459c0a040e4a088b044780202116f0ec10640811141b0205410e70804841c821c4503ef41dbe13a21e2503b7820cc116e08b304e88047c089e08aa845bc0a0413a208b70447802041d820d810090822ba111f0925044787982116f09d1044581dfc115d076f8e80869140edd08b38fc287384008a08ae83b7c1dbc13a208a70457c1e04167208ab85d282a92114f1d0107c081dfc0a821a2500a941dbe050209d10712816940fae056105d282a9416720781009081dbc1105089785c080d040e5506d78680824243d1200790dd2836040b021841071c82d84020206d701c4420ce3a020001041982504112e0541001f421ce3b920ba501d24216e10b60733043941dee0d9207810022873843f0a06c903c08048413020d8102c083b043b0206ce8399c3404104603e9036481e0402420ac907c0801141b021fd102a087384044a0e390760878841a920eb90f2087d843a0a06410fc2815840a1e073305c087404348a082702d280d84027607bb0451c110436b208a30ed283692114709090f4441cce05021d01000086424131203df040581ccc0101080b84928040c03c10733822581c940f76042a8411c7404104607330d228209c0b4a080b026c81caa0e670733045181dea089f06a50cd2820ca11471d010451800fc160a054104d2819041282044e8451c225c1066190904514104e034a0412808fc047c0501007b808080e2401be18408451c228c3282007b03608207c071205810f5280a2211470d010080814ce30821c4506c08738407020c450299420ce3a02051b000082ce43c420227811381e02112f1d01026c81e0402420ac906c087f4405921e2100788780400020ea5078440c1e1a020101018380722113f0f410e9241dee1a021d010740804841f02004506c08150439c21841068286a141c721e21032087e14020200010c8480e240512072503bd879840d4a058883bdc1c941b8a1aa4840fc340407721d81008082d041a8107338140802040e660ec1015283204088a190906c087f440a821ce1009087b041c8a0e410e2281e04103e0e8082abc0284378a05568411c0a041c4a08270399824943212088f041187982111f088b008180784071e06d1075c804941b021fd102a0866041cb20ac904038223c0f01082785c087404348a08270d1286ae40ac21f6101708150439c20f81067081e04068203888439c2744384a08c5061280314338a1f4507a282c0410e6087f82b08226e32c21f6106c0815041d82089a8439c04e410e50533822281b3a10e70d0105c0827440e561cc103648136406820b39041282a9410e60ec1015283204088a0d810fe88150439c20121075483114394a03690720871141d0201010cac81ebc14321b810f1281094364a1f590140874040a660e25043f868940ef5087f828d81894124a087e8299c74040a6604bf83d4868940c4a051b0ca287f1438c21f69025f414ce384200a106108740413a21e61055c870a4348a1c610ca287da4194a052b040d814cc104204a502a8862940e1603210e0083924180208a50052828043da2089f0f92421ce3a021f5904398691438c20897043bc7f1410ee08328297c1ffc3289083380578340431f20c45079287e141b0205810e70861043a7219810ec08011402020e810dc081ebc102e0d40843bc340413a207a9074281c94084a1b25043b804043082003106c087f4402420fd10419421de1432089b02a082c94328a1f69025f83a041302004502c08738410ed04bf8cac83084097e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x559035c826e406720d39015c8385410860781009082b241f0209810022836043fa2054102c087384308202250cc0803a405921a090c9c834141d821e210dfc83524320a09390482873243c821d050320876043f0a1d690000862e436ca06d280b3c061406f1008782d081854010e04a88369c27440da605770e1282314184a00c50ce287d141e8a0825058082f8402ce09d10d0a830a4154a1f8903e987084041e03db03db809643782033f04208128400e60f41006087c8408b702a1022d41ede0df60d008107c340405020909050a808541b4a08d900808705433f20f8904188159419f106d384e8817e40da61c25046283094018a19c50fa283d143c4a0825058082f843fb201678050837240e7e187100b381d44106d06d38e8081aac071219b90d5c82a240d2606d3002b82c040c421c21010781edc182a07a10d5486e840b95020f83108028415e2041500e287b141d8a03a503548083c05060dc903a881ada0f6f08b303db82b14365202c5040a864a40a520dc9029341ede0c4207b701e281b0c16b209370d4c81daa126f076b0055c2cc4126506c38050800541932034506e481b0a0f6f0d01037d802840f6e001505a883264015200ab0f248083a0f6f0d0104918155c0f6e05a90dc0804040bd2076b0499c18843842073102c2834a41b92077683dbc1884384205cb03988161435320669069486c940eed092383108028405e21cf10678813c4099508b38624824a40ed20e6902e541b4e0da602808349c1b3c0ddd073381628119c009219c100754216e10b607330349822cc122600570371c2ce43b120781027f8048415920d810fe8834141a9219050482873240bf206e2802bc7f6418521fa88489c244c1702005701a081e0402420f8106c0815043c421f6104914015e00ae08d380c28241a00af00570e20815843d820d810f108234a124708d302b04244e16721d8903c0804841f020d8102a0838e40c82044b009d4234e1a020b81046981e041d0206c901a082ce4122603070ff28248a125f04e5076481f9414c9092381408241c030a012702a083f94190204e5076481f94052d09138e80800fc0a1205410000826940c82044a8469c04841f02050f06c081504030a0e3903208112c02761d89048341dbe08921d5907344241e18ca1d590df2422ce13a21fd90f1241a4e1a0209d1045b823fc0d2619410582824ac009e0561009c822cc384a08c5061280314338a1f4507a28109434520907008081e9c0edd0907858082f84120d08b38e80822cc0d920781056483e043fa2054106a4824140c8208d30489864243b1200010d128248a12270d0104c480e2435f21f6505f281be4124508d38e808234c0dcf043b0d128000211671d01045981b9c00f700010c84801ea120f1d01036481e0402420ac904c0836043fa2058103b2839641a920905075c876041eca09070ca28689436ca08d28483c740413a2036100008241c1226090306148262416ca0aa48483c2744120e092f05524241e11e609068027c7d84009e0541036483e040f01092f8e80827440272092f0329c17a40d920781009082b241b021fd103b283414350a1e7906a4816240ca6002501b08000407ca1de500c4826220ca702810e8087da4042e19450c5c868943ac219890172802043e0a0717032981edc1fc208650c32424be3a0208b303518000411ee06e68495c01e43a0a0d8102a08610433020f8103d781e02124705fb00c28248c3a020909000081b9c124f1909036481e0402420ac907c0826041b021fd102a08160405920d4906f2873241d72064107b2878041312038900f280f4c3d9208df02f28719403c109238e808691406c208b30219c1b240f02012107c0826041b02054102c0867941a0a1a85009d87604086602e50f72827941a810653861082084066606528297c0d9c3d3108d38e808244c348a0361045981b240f020f8102a081f4c0a1e013b0cdc87624119608c704678242c177205d704698145a12271d0104e8800040dce06c903c082b241f0209810fe8815040b020d49048283ae43a0a1d81021d8241c0edd043b828786424087506938e80824241d020121056483e0413020d810fe8815040b020225029c803a405920765068286a141cb20d490c828241439920eb90fb0874140c821d8107b281584027206930287866e41226091f000081b9c321206c904c4806243e12052f0f444247e3a021a450eb0804ec3c8a1d8902c4414be1a0202810e80800040dce091b8c8480fa40d921bd904c486be403ca0b0906088246c354a08df013281624010219f9044087b8403f205450eb4814ba12371ee50c404244e1a0202810e80824240f521a250000871843212038901c283b940dca091303648262403121f090d7c87a24122f0265046f8192a122708ef014081bbc119608c70467822ec05020e25007281f641216090f85dc80d3e0b82034f06104242e185208488377c2ce40dc5069381408740413a21c25046283094018a19c50fa283d1418520aa5059c81a4c344a000105b281bba0d2709d1048380d840d250907868080a043a020001037380afe16ca0989047582c24057d0903868082c2403ae04810d728039211e7028105b2823ac15ca00810172823ca11ff1e2103d983604328208fb809083a0211ef0d0101408242411ee0e81009082b241f02098106c087f440a8205810c20828940eca0d050d42838e4120a1d0507b280404048a03650e728162416720b6504758020419ca0e6104348651404ca04e502e28236431ca08e4847bc340432820b0500808610400620d810fe880e04394a03690ca28235c01c906a3868081b441d720d810fe8861041592004a8477c642411de007b074082b240d4608f6803dc340432821f65003d423de1a020281009082b241302050f06c087f440b0201850c20864141eca010101228237c01020a650479c398404c908ef814082ce40f020ac904c087f440b020905075c876040ddf08eb045dc02041cc2086906a041b9e1a021d01037383a0402420ac907c0826041b02) (ReplayFast.packedGroup 6 0xd0101f4827240a0e0ec9018a80184160a07af0341813ea0fd70d0105c0866e4030a055503f58250e0f020e8104a180184328201810720815040a0207f783fb804021287094302038205c0c66050b00998191c1a020b810e80807bc08521be9009b820ac0ac219550cb087dc41b021fd10c2086a5412aa010103638050402a9013385c087a040fb201328319c1ae400b20d0105c0818cc03de02390df481adc1b0218410cc080404028205f302a087d8400aa064103e1418ce17021e810344818cc030101ef868082e0403021981021c836043fa20a9907e880a6407d201c8835bc7a543d8206b68359c24a4325204c90eac816ea102f0d0106e08205c37d20747008086454308200310e22836043fa21ce101c0839943caa0445046dc0a0411ae0081018a8236a102f0d0105c080604330204390720860e40dc20d810fe8815040b021ce101c0865843d820fd10f6c839140a02003f076c86b840202081707ac81acc03de0560821bc70841842063106a2824a4178a04c9051486f041caa0187042041ace0d661d008203c2e043a020407021b8253c03021981021c81b841b021fd10e70865843d820e450d70815840d67036103e3815aa080f0b8101408740412120407011c810a40caa06b3029f80e243d821d4906c087f44308205390074815e43972058706088244404220bd9033c8691434f106b381408740412120561009b86584348a0d81029c81aca080f0d0105c08242403021981021c860e41b021fd102c080e0432c21e950f60800e41fa21ed90e528391438aa0ed906088101c0ac207d901b0807241eb2082f046b869e2080f1d01035c81efc0f6e040701c44250e1352094b007b8250c0d72083f0662813243af2034e829fc14fc0f7e0587001b87a52086f1d010182810dc0116074702a080384332a0210821bc2e0403021981021c836043fa205950f6083914086d074785c0808e40e8e008a841fc2e0400b20c79041f837040ace093700c08022c0a82083a849bc3404050219810720860e41b02054102c08399434aa0ea90280829541902010102fc87f94126e0265012a87c0419f10567868082e043a020d890c8a8159c03021981021c839040dc20d810fe88150439c20e650e2a80da41e720501001f86b84020200010ff2824fc04ca0ee100b9824520acf0d01014087a0437d2008b00808150430820031062a811540c560d810fe88399406d2093f07708245430aa01730132424fe050209090322805cc10aa0264841fc3404170202810484820fc0f7e1e9500a2801543f2a0d810fe8815040b021981029c81a541f2a07950dca82e54072a0181064a80a640d8e1be900a082724127d083f868082e0405020909041f808e437d2083b01c4815043d821d490280876541fca0d810fe8804040a721f7906f280c24028209c9064a824fe3e2a0d95071283184127d083f85c08060433020d81054c820fa069f0b810e8080d3c03021981021c839041b021fd102a0816543d2a1ec10722810dc18ca090703df80e24051218b90d22808440056095b039f8152c0e1d04378e8080c1404221a4504ac810da069f0b81011c86fa4069e008b018281504332a064102b380842069f034f02c3830e43082050106c0815043d2a096b83df820ea069f0d01029f80e243d82064106c0815043082034e829fc740401c207bf01088265439c2019484a1c34041702094302b0865843ec20d8102a086104330201810df480d3e0fde010084a1c2e040272042900c08660408720e4106c087f440a820a990f4a87b04394a0e4503e380e2412860305026480d3c33620e9481a7c0d3c1b920e9483e3c1f1c3a0109438e8082114348a19450015820fa0fd70b81009082b241f02098106c087f440a8205810c208089433021a61029c803a405921a09034a83414350a0ec102bc839643c421e790dfc86a543ef200f10e5c82414028a0a950e6487d840c821d8107b28060435b2096302fc82c040fd605610e1c8250a0fd706b903f581efc0712070304a141fae06ae094384a1803de365204c904914250e098a094284b1c340405021d010030870240712096304a7825640ade0001007b81fac0a7e010106e082b9412d6008102238077c162a09670f808620212d7017301728099212cf028100408111c142202950104872520fd70d010140832543a2a03e903f58091411f20065024a8739401021e010c4a82254012a02650fc0831840c121f1501084258e3a020589040981efc108a1ce502b08691405ca095787fc80392128705f905808250c12ae095f8e1c81c0c0ac206b783df80e2212af094b04ab815841ff21d79035b8256e34520d1484abc0284184206b903df80e241076038504b0830e43ad2053b004381adc12a70dc90d14861a21287035704a58253c198a094284a7c04dc12b2082a84a1c1ae41285094b8264814ba12871d79035b818be1e2a1d010317824ec0002094304b08286437d20fa1028a80864128f05c1006540d5e3a021c390381814fc0ac2038900708250a0d6f06b702c5c15640d720cc502c54250e1a02010106e08250a0b1704c902c581efc10761c61061c80d5a0f7f07bf0e804162e1a021d010317824ec0002096102c5814fc02020943857281c5412860cf9002c86c54162a083084a1c0a041c4a1f01049fc0c5404c9058b81a7814540b1605c10ce087a0401960fa1050c8745212771d010e7c803841df1034f828a8170405d61bc08317c34043a02030506e0875a402021be9031780844348a1c610070814ec0712038503818162c069e1be482c5c345400a2051481a7c34540a2a0a2901a7418be1a020909063c818ac0c5e083b04b082fa43aca00190c8a8099431120173048a8162a126f02810572804543c2a06c3840f802020d6f0b8102b0835840ade0cc504838172a06af0907041b80c6c10960eb101ab4216e17021b3907dc8132410b507d385c0826e406720e1503e94083e05020c6102b2862020fa70781056483e043fa2054106a4819040aee09888369c01cc08ad085b85c08740410b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f59040bc1324102e093b049986ca4092609288499c1884014209330178873c419e20f2907b481ca409e209c5062487f6403c61d4502e9424ce126604ef058081c1a09df1fd901d24124e3fb20932849dc340417021d01045b823fc0f4e008f009083e041b0205410cc086984350a1e790e828190402ae01810030870240ade038907d082564127600008383c2e040e0e01810cc0810e41c8218390370836043fa2054102c08738402421961003c87b043db20e45028083b6435c2078107408023c1b8205cb02ff8124c00761fb901c4871040f8e0561037f87f6432d20e690277878a20e0f0d010e808022c0a821b550e82819041282045500ab8110c129e06b90249822dc0f4e00610e048023c1f4203890090825641b0200010d42824ee127607070d6a82b5402020dc10223424ee050200650770821540d09044781408020405aa04468221c340405021d010fdc8110c0e8e082b041d80e241d020c790e7c8702402420ac904c0836043fa20581068283b040a0a09050ec0817e404aa093b04e4873540dd505ff8fec81da20b971fd906b44124e3fb21be48047c023c1a01093384998124c0b95060783108028418420af10638807143d8a0cd101af8194431c20d1107a0870043a220ca10470878c40c0d05cb831080284184205cb0578831c4038a1ec506688194431c20d1107a0870043a220ca10470878c40fc21b41058080d7c0bfe0fc082e5c172c358a0b010429833143f7200ab068082e0403021981021c839041b021fd102a0804843d821ed90722814040f020e8101c48370432b20101001f865041252043703e381ccc04b205b68429c33143f7208530045820ac0a8206b90c2c821640c820c5501c4870240e06073304944214e1a020b8100c08660408720e410c1c836043fa2054102c0804843d821ed90722814041db20781074080e2418220dc10080865041eb21cd9049481f1c1222073282e5c2e043a0205cb018281e0402420f8106c08150433021e2100c08110c12b200010c5c8214c166208468429c2c0410a600a082e5c2c040b9500ab8045820ac0a820c79041d4172e0c4205cb0d4c802aa0887083b061c820aa09271d450eec8372434520493031082e0401420c21022182bc418e21ec5035481d5419a2002300158194431c2035f02a083d043802025907208328411c2018107e083fe40086036f0f4c4110e0c421c2102e581cc40b0a0b310d4c80d540156044303cf4124e1702052905e2800ac0a820e410fb0806041ff20561061c820ec3f720cc48499c028418420cd50da8822a4374207a385a887ca400221e310e00874443bc208e10688826a40f450817805083084102e0933066a8005436a208a90dd083264119e1f2903a0878c41e821d110c50834441352049300f3424ce0c4200a104998090c05e21cf1067883ca41ed21b2902788175c03c5024385808188401420c2101218255c00ae08b30578831c43d8a1dc901d28334407ce0651068883f041e821d110650878c40fc21b410d48815ea116708b302ab80f8e0f1e079a801dc0f1402ae003b01f18051c0fc509578e80822dc11fe095700ab819ec0a820f8103c083a040f5e198106c087b043882024106448000415c204c505bc81b5c0ed50957831083404170200a1040983604024203810cb0807640f020e810e608656400c20b050ca08060408720e410c1c87f440a820581026a879541f4a0501052a81b640202058902f483804061209c900a08255c15e207450ee481aa41852086a84abc172c118e0c290c24831a418ca071704ab815840c420281061087404038e0481004082d5431aa020f02318362401c21989000081ea43172186506b88133c10421a01003980544170a1a8902608235401a90957835c80a04038e005b02408020413ca0c610f8080d8405c50813840982e0204870b810d6280714058a08cb0c948090c12ae0e81009083604102719810d308204c03010957868082e0400c2194100c0866041c820d8102a0804840a0207810080873041c0205ba8121c149c11650933868082e043a021d4506e4868a4074609330d6280714058a08cb029482f1400560541072086d5430b208590fb0801541282015700c08204c3d020ff9045983a040ac201210564830e41b021fd10000820ec30821a090dfc825840f7e03f707d087d541eaa02190185803ac0e660101012c801ba074703a3007b424ce0c420b810050824cc15e20c710f62877240d5207550614800ac00460cd102a080d7c1c82025900c083fe4008602430f4c424ce1702093302a08390436aa018104098015c0b9503f7868080fdc1c0200128409c3404050200610e0483a041026012106c081a541a0a1a85072c8162439ca185504ab8759416a9095787d0803cc12ad09338680814041f02078107408172c00ae19410582804041c021868840bc188438420f310eaa81cc40b0a1985021082cc416a21a990f3480d54130a044906148205c3a8a1dd90d14824cc059604438221819a2102f0b0103bb41fae0c421c2103f5807ae1e621d55021082cc416a204c900f587d64102e09a9038b81dbc0f0e078a83b7c39a40ede078f0da04205e0f0e081680f5c1e5c0a82078700ab41fae0fd6096b826487d6412d60167040bc055c0a82050107c083f940f02069f0740425ae12d609a9040b425ae17020dc90d1480d140f8a002b02a0839043ec2005500ab80604030a0ff902b0830e412d50817847180044380208e10de081704102e00a883c5c340402ae067b02a0828e41f021d9507f281e041d02068303c54010e0d12048100218150430b208590fb08104403d60560840bc0de4030a01570289815040a020795051c83e043b2a0fe502f981e041d020683052c80a620fd707eb027dc055c0a82050103ca828e41f020d550eca83f940f020e81034f813ea080f1d5901f341a7e1a020b8106e08022c020201810ff2866041d920d810c8a81a7a09f70d0105c0813ec0d060101014c86fa40302016f052c817ca09f706830497c3404050201010ff2824ba0d07) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb510cbc81bac1352076a81b7c2f8406dd076b84ea8094c12f109af84d78751413aa0a3505f081daa00ef0077008d426be01420c2104d78065e36a208a9051a826a4032e02030005c62841e820741011a4065e3eb2075307a0808d40946001084d7c0284184209af02d086684386a09a90df082f84008208e1008d87004032e000a84d7c26a4135704c904d5407be3a6201ee84d5c2f840e3509a78e10828043eb200ba8129c22440122022f07a0803043e2207e1012981a1a09471c0100efc778403bd07538310870841542089104908770414a205110e3886fc435e2195100034103e0fb2040e8133c2ce41311099384c98099c0ea509978cbc80f24132d0277813b802843e82022b0251409de014218a10fa083d040182084103a082304368207e1033f8624404ed02678050861c4380a02930270403ae0b820f51007582e4404ce0096817dc1324051e08410c60823841e8204c10e008628432e2017101f08004404461b41017d81f82132f099702244268e0d1202a383ec871e20337089103288066a084705c10075408fe0c421c21011f81f840e821f11019383d04018218510cc8862843e4200910d008108c1401023f8310870841fc203b100c7808fc0456031f011980a8c133f185104cdc66440535099784c983a44131d0993874881c5a131f07e107f080ec4106d098b87a086284040509878203875641f82098383c786d040e820f4104bfc7284194202b684bdc210409420f41006080a8403bd097787e080ade056e0c208253c129c01cd02b7825380ada01cf0c2105508039c083d04a7805086f041f8205510253425ce11421b210e008030404020f210239425be0e4208c10e008030418021f410239c188438421c1905fc811ca12cf06210e1081c8411821c010060830043e820a01005d8680203bf09210ee08706417f204de849fc1884127e00a083c5c1404186a061b021a424fe15e20c7103a2824fa0eef083503bb424fe3c22093f03c5405ce3e42027307a08188a127f0fd5032883d041942009700ffc2754006a01fe83c5c708418421fd5026482de41faa065102b88638406be0f410260870043e420ca10cf08778411c209210ee083f040c36050102a08376417120821050087184020a1a9107dc871c40f1607d50fdc877220f170b81072081e2a0daf0e410320825040dae012683f5c1fac102d063384ea878440c0d056b8e80819041282056a821fc2e243b82043f0319424de3d82064102b3c36040a82198101a7c3e0410d5083f8ce0817040741082f8cc0839040dc20d8102a087384188a0c810d708255a0a7f01210370821aa052700a10328863841a220f410e0087444394208e10f1880c8405261bc0835bc205c0056041b820d8000a06df09a901b7421ae0792086a8141c340417020e8103c081f0c0505064782808106c0c8d06c78e8287a24025501ef8330868020c8f18410e228360439c20c4502228255a0ecf07670ee04102e0c420ac10270874c408150133826787f040ec5019b8310829441582033100cd41d3e0c420ac103a7813820a171bd503a54255e17aa00af04ab424ee10b6093a8319c308403820ca1041080f541bb209c083c5c20ec030102cb8310870840f4203710d108288435520b0101654205e10b60816836fc2a8405420f41006087284194204a1036f41d9e15421de101508107c1e821c0100608728431c204a103b340b2e04420aa1015083d0401821ca1065081284012e06de8435c095c0f0107eb842d81faa0daf0847012041f8e1f821bc107588031a028f18f9011bc08dc30c109578c7c8203e101e18608141c2ce4015502378140874043f4a072502e94203e05021d010eea81a94010205a50000424ce12660d40844fc6ac40a2107df862287e141b021ce10c2086604008a07de8173c23fc0005041386ec8104a0cc719810720836040a820662804fc026c0656072683bbc200c0f01066381c083114190206ce8401c200c1701025785c08022c167201808393c188401421cf106788166a02f7074b00bd83a0202ef054102808186a0fa70b8104ac80e2438120181059c81f4c11d501fb8050807ec1ba9017b85c087a0402f601768091c2c04024501fb835883e42024701230cbc81bac0f3e09d50758807ea024701230459c2e6400060941047f815041cd2079701f14048e0e6604c903cf41cce014218710f82832943eb204c90399802843a0209d10db28048c3bb208b30708839240baa05310698811241f821e8504208630411c21fb907a08130438020ca10014807440f6203e10cea83c141ec2072706948028c32f203050c5c81e0402420ac906c087f443c4209050000807e433f108b384ea865e40f2e0541075883f04318204c10cf080c8c08921e850fdc822ca024701230cbc80dbe37c2036e8091c028406360123039f8095c0cc60777038b86ee40fc21b41009486244022e084107a080ac41b2219c1000d4048e3d0a012302248027c318204c10cf080b9c03aa0a08804fc02841842009f0de083f041bb2089e8091c0a043f7208b302a0814041f020c8100b08048c0116008f0040802bc0d4a18f902d28203a11670b810720819040712038504598027c046e028304ab804a211670b810420823841e821c0100448070431c20ba10049833440252088904abc6ee41cd2085b01cf41cce17020479039982384380203e10c7080a1432f2061b0c2081404158204e106c0815041c220e490090869543d820e41022487a143f7203890444839a438120181059c8090e0df20be506dc40dbe32f20285002181bae1e2a06ea8021c224407c2031107a0870043a221ca1047083444110d084785c08111c3a0107338de083f04013e00d3021bc37640145089f8c48820841412089f0650402ae03021be90080404ae17021d01072081904128201270120825643b12012a8429c7f840c921ed48375c025c194202f703534111e36b20ae10095c04ac03010707876a80c820ba70081049280002092702030288424ce1a020281036a86c040ff707fb0040424ee0fd6) (ReplayFast.packedGroup 6 0xae8243c0ad4396a048705da41f7e11fe08b703ef8051a0e8705ff0279c78440e8d05ff82ff83cd40e6a1b350279417fe0bfe0743029f87844105e0135049b824ec076a048f04ed82d6410b5048f86da8123a105f1db50323c24dc0c8e082f01a7815043ec2005504a08255c011e09db0141836d40c2d048f8ddc823fc116e048f03d38048415920f8106c087f440a820a250112866041a9219050482873241d721d05009581b1c1a020b810140874043f7203890e048322403021dc5000082ce40dde042b03e982f940b6a0101004082d040b89061784178185c069d09578090801141b021ce1076087e1412ad074383a18099c02ef017700014099e026a0267030d861e40c2e05008133c7ee40c3618410280836040a821ec101c48702419120b810e80839043c720941036b8060400020b39013382be40c36184106c08048434aa024283a1c1d0c09920b5904ed816640802080103b341d0e0e860b9902cc810041002042283a1c276c10b5061782a081b1e121206c6842dc216c37c9047b8f08826ba0bff19e9077481ba435d202e902ff4276e3f7209da82ffc06ec0bfe047a83b3c74040ece04230d9a8185a0ecf1d01059a8185a08470423029f83cd40e6a04f3819a874d43c2201ba8211c2e043a020479021183cd4336a0735019a874d4136a1e110fec8033c09e6076700da87ad40432040f030d81abc3db1042382118740210b71e110fec826ba0c2f053f0211c000402ef017704a04276e3c2209da8369c11ec394208c107a08030415421f41003981b4c3b8105ff8e50823041e8200c1055087d0400e6046f8ee0825bc124106d38369803ae170a096684edc1d1c13b60eb5035a86ad4156a02b50e5a806ea13b709db065a812d4316a08b5005a87cd4037509db84ed83cd40e6a1b35059a80cd43a6a01ba84edc276c33d20ee9037486ba415d202e900dd4276e0c4200a104ed834d41d3202f10e78833c41e5207290d9481a6409e209c5075083124026a00eb0fec811ba01d700eb02ff8092201d719c10075411be099201e30d14831641112046f049d86ee4049219c10211411be08f2061b0237813840c2e003101248638406be1fd103ec81a24380202590f6c83e643bc202190ee04276e0c4200a104ed8266418e20471029a80664038a1ec50762806a4074a085b071a813243fb20606842dc24fc10b61bb90f4c81704107e01c103c283d040982084100a881d0a127f0479049f4276e13b602810e808268437520ba90f5081a84354203a9026487f64019e04f3038d87aa41b520e3506e4866a4060a09a3037b826fc341109db84ed826ba0bff1bb903238186c10b509db84ed817fc0b9601bb0fec839a213b71fd9049441d1e3ae21ba101654216e1702085b049d8142c105e0e8103a38060204cf0b810e808691412b2056b0e0480604057202668247c1e9c011d00578173814fc00ad0123824d81f8a0f4702030251405ee126618808173c366405cd053f86cc8000c3c4209410d70836040a821ce1029f426be135e0b9906cc8000c3c4209410d70836040a821ce10090814040dc21f5900508308402f61b51045481e8a02f706210e10805ec0e621b3100b48161408420f19038c82cc435321e6901aa8048c052709a903b58186c32f1088784438275403fe040b00f780c6c37820fc107a080a4c3942048e80bdc05ec13b5040b84ea8080c139509db85808276a132709d504c94276e037606b3818c834640d66063504ea8271a0d67061b03c0823fc0eee086b03b9873040d6501bb80dd81cca135f09af04ed87d640816071f078c80c64363207568205c1c641a320b1903abc26a40eae09cf00398102a0e3f071f00bdc26a40235071f858081c7a0e6707330099c1b7c0e970621005087704170a0b8904b381d2c1e8208410de081b6c09f21b2101908030402660f2104e941d2e0c4218a10f908274a0e67062100108025c099e0ca10d9083d0401820aa1079087704170a0b8904e9c269c3401071f831081c7c08f203c101608274c340218a10c9a808043e820f4102608700401820935042082e443d7208a10460804d438420b810050830840e660cc90318835140d8a04670ddc824ec0a66085b03a58198c02f6018103bb81e041d020bc502948730432b200610d92807ec1caa0707049441cce012e097684e9c70840842013504e941c7e0c421c21005081c7c0e621b3100b48161408421a990f3480d54026a073303ab82b0409c21c050190872840e420f410e00839443a4a0841045082644012e0fc10de08086c086d071f826481c7a03df0aa1032882b0403de04e083b9c68a41b920bc50015814a2056f18a1010087d040ec60f410e0080304108208a1046080ada13a7062104e987082023700a106108168433420b310020823840942011b0e0080304058218e1015081dcc158109d3839886cc402d2058504e941c6e0992071a84edc028418421b510454878d416a200990f8c826a413b60e35078a87d640fd609e3825187ca20fd704790d0a81fac001709df0f944276e13b6000b00394277e00221c01047086f04377205c100544276e17c209d680f7c1884124201ef0ee04275e046a04a383a0800441e8204a284e3c270c3ca2098b04e34274e35321e6901aa8048a08cf00490233867043b2101bb84e7801ca0e9f00370cb04058e0ee60162838fc1884110e040b0c70870043bc21dc105c281c7c340108878c5087d041e8200c1032882104118208868205c02840816074f027082484380a01bb05504273e314202010fa080cfc1e821c01006082104114208c1036d4272e11c204a10e008030407c202a104db4227e384208e100a787004140203e1044f4271e3ca201310ce883d0438021d110c5080f84346a09b78288826dc14a109c38e10830840c6204ea84dfc360434a909af84d7826ee38420c210664818c4158a063504d48132413aa1c910f28804c433a20f410e0087444314203e10d1a8080c09260a510fac826de0c4209210ee086fc406a509af831087084135e09b3839886cc41662)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c702b1413ce01420c2104e8813cc13421b510454878d437421f3505a8873d401321f190e5a8231405660a350e3a826a417c208ce8159c2754006a02b3047181d0400221f1107a087004018218a10ef08024417c209b68279c0284184209d10279875c4016a0b31067a86c64163202b50d50821c4001204f5077887094118e1c3504ea800d4135202fa8463c71d413520be10463413ce09e6004304438191c31ea05568323c27440c8e0c2502ab4221e13a21ab5032387d12008709d1075a8191c018904f38d3a82754006a09a905f086f8409e6004303538221a0c8f06470e3a815d432f2063502abc26a40aad064785c0874040c8e0f35047a866d401ea1f75039a83dd40eea1b7505ba80dd40a8e0bc901e4835643aea09b504d482f840905054782a381ee403de0c2903ef875d20a8f05470eba830a413520be100e781c6c103601b5071a868a41b9202590f5a835d40d1204110f6c821643fa2054100188186c0055054784d481f7a0c8f0b010323815d432f2063502ab4191e0c8e05470cba825d402ea05568323c79d4196a06468241c120c0675054782a381d7c10e60719068c8155a10e70873056280c6435d20be102a9826bc0e8608ca82a9c2f2407920d590c94824a40aa6052b02418149c37820523071a8372404b20bc5029480b5c0f161bb903f1801220f17078b02a08616410b207e3002481f640d12072300e140b5e0b3202d68439c188438420557039886cc40b0a0f19077482f8410e609af01e48356408920e6901d98265c34520dc90334834a410a602d700f34214e01421bb900948081c0246049b0420863041e8204c1073a8678410a603bf01ff40ece1c6a0675041a80ecc08fd02d7820d81e2a0a8f01a10f5081a840aad033b82a9814ac1036033b02a383f0206df1e1101b781ca4138a087504ea800d437c202d70344832e418220343020740dbe0142036f066a82d44146a09d503d140dbe06de06330fea40dbe06de011b001a870d206df036f001a806ea06df036f00ddc65e40375036f84ea80dba047f0875011f817fe179205ff02eb4079e01420c210f0881d3c19aa1b51045482d44119f08cf0f9481d04002201e707a087004058201de83a7c1d3c0a6a06330fea808fc17920177049d41d3e0e9e1a7504ea800d406df036f0111812ec1325036f8310870840e621b3101b741d3e03761979011f821ce179208728463c0284378a0a7504638784402360bc9001a817fc386908cf85e4800d4119e0743051a418ce006a06328391c01640e46056103a78186a0f4708e303a080abc0f4509ab84d58129a00af09d104cc809d4116a05350fda80664166a0ab507a282ba4035200570e3a87f54006a0606802bc6d9417c20607001a82f243faa0057009a824fc102e1bb902454015e02ee005684d5c25cc0c4200a104d58157e05e21cf106788157a0c070c2103358227c1f820603041080e6c0c3d0603861083f6400c504a784b98129c0c0f0be103034129e047e0c7504d5408fe0c4200a106108274436ca023f0c5c83f64094e0d35074c80bc439e20cf1079483da40e520699035a867140dd20fb10e1082f84013e02490301821d413aa1be1032f805cc03361e5907a08280401120ba1021f4180e0c0601e3809a8078a0c070e350d148372418b20b2903ec8179c0c360603035b4179e3a0218410280836040a82196104a08000c0bcd04a7825383a440d960dd901af4129e13a204a706128031403dd04a78253801cc0ebf0be103a34088e13aa02770111401ce0c421c2105f080adc00e607310d9883ad40ed609af0cbc80f241ab2044907348261c08b218d902094129e3dd20ee900f7c2f84056e00738039807bc094d023f811f87ba41dd206e9057481d7c17c202b703cf408fe047e0e9101f9c0fcc0d95023f831080284184209d1011f82084194208a1023a83d0438021d1105508210404021875006983a6405e21cf1067883ca41ed20729034c81ad4338a0be107e08158c174203c7012482e24087e019f023c821d4026a05cf00f1816ac34520dc9062c81adc165100d38e108034c330a0be103cf83f0201a70be103af81d1c00e600d28111c27540445023f83a880fc4047e075b075a81ad40ebd023f84e880314338a075e83adc18840142075b0178833c41d2202c683adc18843842075f039886cc4330a09af03b5865e41ab2075b07344088e0446023e83afc2f840e8e00e707e081d7c02c5078b83c58092a0eb70c2105f081d1c07e606cb04d780adc0792079f03ad83f04108218c1047083d0409821c0106508678400220821003b818843842073102c2811241fc203fe83cfc30840ea20eb104108034c0f3e00728365c18840d9600a081f9c30840ca203f30c704092e0502050107c08720400ea0c810125800bc02f61b810d808398403ae03030660400be050205010e40832040496017b004086c04005d06d38369806ea0eb71ca103ad81c82033f09a900cf421ce17c207430614811220fbf0be103a1405de116a1fb500e287b1417c20177049f4191e316a00b502abc2f84037509738fac81d1a136f09a904db407be394208c107a0803043e8201ee8443c13243c2208868253c25ec12ee04a70ee0825cc1241034382088086404b2034300cf41c6e1852071a8463c231c09921e1102ab4122e0c4200a104e88122c15e20c7103a282ad41e8a1ec5076287a643c220c21024b83ed40c8e1dc903ef821cc19a2065102b88638406be0f4102608700435020ca10cf082384104201170d48804140f690497824b813bc00ae0c29040b87724076a093702474125e18420cd103288638406be0f410e0086a04194208e1024b4122e0916082f022983ad416620b5103a1878440a2e09ae8417c2ed4105e1e110485826ba08a700a106108114c09b61bb502d0866843c2201da826dc136c028e1cb50467811ea091709d10e1282314018a048b00124051e13a20147026d8121c13b5014784e88051c019e09db83a182312105f09d1001282ed40e850147815a872d4019e0bb483efc1f7c116e) (ReplayFast.packedGroup 6 0x87385708000212770b050253c02dc1d01047f83108028418420d910e5080c84018e0809023f8764205df0ba10e06412ee39621c010e0840dde3e2200c1004840dee190200808127c3d0406cf08910528426ae13560740800dc3834020101df8fdc8077a1327024101cf4003e0c4200a100778302403e20fb1020480b3a01df00a10610803bc001e03af03108708414421bb10eb887fc40b6202ab0167806ca001f06210e1080284184205a101d58288437621ff102d880aac057602ce8077c188401420af107f887bc43f6207f1007740e5e08a207e08167c188401420393016740b6e184207e103a0837841e8204c1065081ec41ec2082081c9c1884384200a104e8803bc05e21cf1067883da4096a0c750d9a81a640d6a19c5027881ba41d42039300068084c05b60681002880e5c1e82089100ac8294438e2000e81cbc3084081a0ca1041080e5c0fc21f1101938030439821991004880ca40a221ff505ac812e43f72018500efc3fd431ca01de81cbc3084352203968077c1884384200a10610803bc06fe021f031080284184209d104cc831c408e20745045a87ed4166a0ab507a287b1415d201a904c982ae40036036701b583d041942082103408093c06c71e590e484093e14e2013102608700402e203e1012740d9e18421a9107f0877241fea0367052880d8c07c1001b8e108308400360fe10628835c406f61db105288224407c20f410e0087c8402620376800dc70841842001b04108328436420f410060822440e820f210288812ec3681001b834086a0438420c21000d83d04112207490f28821040e8205110e48820443682020503c8811643ce20df10e5880bbc38020c0103068129c140102ef8e10868341a4a1ff50dc88654410c20a0d0060808343819001b8e1087c8405620d9105008006c05de081101358238432a21ab10e008007c3b221b910e08824ea00371c2102538724402621c0101f087044002205110da08654400361d910606872c2094f0df10f988764213271c21061081f840e820de1000887c44064e0f4102608700401821cc1020687c841b220ca10d3886784026208e100488144413260a01046886544392204a7041086a0410e608108253c3084101a075903da876c213271c2100068664415221dc90e4883fd400a21ff5025c82de431ca1fb900ef412ee14021ab10111c2ac40695093b8ef8872c203ff0c2107f086a443b920fc107fa82384380203e1052880d9e16f21cc1008dc63943f72011a8077c66e401de0367010b403be0c420371007740d8e380208e101b14077e03be00c300938150414aa07f500ff4077e33020e4106c08150434aa0a5500ffc17e40df1007f82e0867043eb21dc104e0801fc1541011b8cfc8046c34aa01ff006141d0e1b62074103a181f820baf09d10ed883c140eb20f608077c1884384207a1051086ec435521d7101598097c154202a107a08030439420ca10250803ba03770d810fe8864e412720556808dc049c33f2063382a081fd20f470501008040d0e394202f6823fc6fd410c103ff8f2c8280203cf0d7104104214e3f120bf484cbc308402a203b381f8820820387081100d781f820e471ab1050041e2e3f22082106b883e4205af01810080839040a4f05410280414ae38421b7104b88280404e206708465c680415620591050041d0e076201b10ed8426be08b21d5082a9c05441041087386f8876420ebf1c01039040cee392203e10e00804c21037032101d881f820e370bf90d0041f7e07ea0fe107b0407be07ea1df480e9c04c403a504838340820820a8f1fb902abc7e241be9064782fa828a433e908878e88827d2008701f505204056e39620fc10e088056a05f701ff00c04054e0a8201528463c15043ec109b78e1087bd41dea0f608467c01440dea0e548159c188438421a21051081812013f00a1075881d4406421ca1039083d043802084104508026c014503f38fe88241201f70151007d405de38020200808bc7f443a91035f8fe8803c2039f06210050873c419e2077083a7c708435d20a00824bc708413a21f4505004015e33821dc08301c2fe41241019b82e086f0213570f41073a407fe1b021980801bc0484006d06d3864286bd4396104f383ac86c943921036f85dc81dc203c7075101f882fc20bff00510c6c87e441ba9023f84e8808fc1d3204b5063a86ca4338a06e90750817fa047f1c2104e8808fc32ea0421065a83c64018a0ee90f50817fa047f023f00f180dbc15d204f281b7c0dbc0da61fb5067a873d403fd06d384e881b4c1e8a04f28369c1b4c09e601a902ff4078e13a21e7504ba86264184a1ee900d0817fe135205ff0c7a83ad40d6a0ab5015a872d403fd05ff8310817fc014201e30310826ac0142019b030182cd409e506038db28180c09e609990f088685409920057024b868a41b920e350fea81d540d521c7503a780e640b32040100018179c1282061b02a08092a0e9f0be103a786ee4039e1e98802bc132400ad049784ea8015e09e61a15002b4073e36ca062102ff81884384200a10610827440da601cf04cc82bc418e207450fda80664166a0ab507a287f5417c21c75024b811e41faa065102b88638406be0f4102608700435021f210650867843bc208e104108045c124200bf0d488041414021c7103ea8772407920176824bc685409920057071a8125c17920cd101af86a0407e506d3845a879d4196a18b50f9a87d64016a06d2811fc071409e501e3866a813ca1357037102794180e0c421d55027940dbe033204f280cdc6f1409e501ff85f081b4a0bff0d350279c6d9409e506d384d481b4a09e70621005082744342a04c90f08813cc1d3202f10e78833c41e520f69025a81ca418ea1b290d9a81a640d6a19c5027881ba4138a0ea1060483ec40bfe0af5017a871d401860875021c860e413520be10df082754006a1fd102c0805cc03fe1ed9076c8066c1e82036f06508180c18b105ff82ff821d413aa00350580826aa0bff1a7504d482f840bfe01e30eec808fc37720249016381d44013e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c105388378413ed0513828982d620b870f2105004135e027207d90013831620037001b068040dce18421e5103a08724436820e7903d48158c3e9205f3062c82e3402d706890e3c4189e0492062700b581564058e075102cd80e2c1e8201590e0c80c020b8f001702cd80e2c1e820271049a8375202d705ef0e1082e0416b2016f00c086b6402d60a0101208796419c202c70e7081d4405c2059b02b083d0402721e510e4840a2e3eb2028a821bc10dc050105ef80c282d620ab70b810e80804e40d721c3901b081f6403020c590cc081b841b021ce1036886b8400021c6102ad4006e14821a41046c8006a0c971f810325412de001e024880e9c074c392106c78e1081d04064e0f41013881b1a00df0f4105508770205170d0105c0876341fea0c49019480d6c07ce05730de083f0416520259014586b64030203c70cc0810e41c8218390124836043fa2054102c0812bc32c21ed90280817cc1db204310037804020517028b0fb48038a04f7027b0c40410de06b2043680f1c2904348202190e628078a0ae705c901c6816fa01c71c2100718280206b70c210f9083c841e8200c103a086c840fc21b4107f0815ea01c70c210f2c87064060200e300ac81344031a0f410260824c414e20de1007fc724436820e7901184078e18421d8d07fa83124065201e3007f81dc401a2030100ac81344034f0f410260832841bc201a680f1c30841b220b9107a08130402b2074100a88078c3682057a8071c79643322030104bc813440b0704c106c64184e0c26087902c182c043eb200e302658672406b5028b812480a2a0c270b810d9c83ee40c26059900018788412820d8102a0804840a02061b02b9822e4096d06138309817bc0b8d060b84a08182a0b271c21009c8164c06e60a0082f7c17bc09ae05c300a58178a0b870d5901e483124065204af02e1833041f0205410fb0815841a720b29000b82c0402be05da826bc26a433920d01026b834043372198d02c68040409ee05f70257831220bef05f705c0417be1a020b810cac817bc095605b904d48147c337205eb0cc6804040bef18410280836040a82196100938280e0672056082f5c3404095e0c49027b80984020104ab8ce4812aa02bf19b9025b412ae0956015f00a5c66e40295058f86e482ca41a72058e825bc12dc3392014b80a58160c0bd504b785e4812dc0b060a02825bc2e04367204b702fb8165a0b1f1a29062c81f640ac21f6102a086724005502fb8cb086b6405f50583868082e0400061e2104a086b841b0205410e70804840a0206e100c086b640b06058e8501c340405020bc900ab815040a020f8107f2832041d02078105018040413921bc90283809ea14070d0105c086fa43fca194100c08312433021d5906c080ca43d820ec90c8a8710213ff05c90e94427ee1e820d910f9880dba06e70c210f9083c841e8200c1042086c8406e5058386808000c3c42094106c081504024205010ce48160a13ef0c2106e487f240fc21b410e48835c41cf2082084f9c172413df19b107c8427ae3f020080821bc075c3102043704c64279e14521ed483f5c0a0437920507021bc31840101070782908280203f70b810c20814041b020541009087b041c8207810259871020d9706cb031041d5e3682074107a0820a40bc2008d01a440a9e031a0a2901534242e02420f810022836040a821ce10760878840c821f85048541c6e0e3606208261c2f043401000780508109c3962041f0de0836843692026901904172e1cca0fe507b2836040a8205810760878840c820f250485424de12421c19049b4121e0e3e048705fc8248415421a3507a0874443e421e8d041481784194219d102e54121e0c420487000341c7e0402071f0e008130a0c3f03810e40876041b02054102c0878840c82012707928187a0e3f18a10c9a80804151a0f410260870043a221e51074687ae4180208a10446872440847008d02114172e011a00970211872420def05c10d864108e38420c210f2c80fc4140208210d58814841caa02050f9241d9e15421a3507a087444194219d1004b8724210b71935026081a32000f1c21000382f44069e0f4105508224412421dc10d468712438e2085b05004001e0c421c210d0086284326a0201054683d0409821c010e8882a843ca21eb9045082234124200970046872441e921ef500034090e3dea1c908443c221c3961095781408711412ae1ce107c286114088a00808133c13e4064107d3841080fc4392106ef8c5083d04051906c78f90828020c2f1c8d05004187e0c3e024084abc61040a0200b306c081504188a0941030f8049a10b71b7106008130438021eb906468216a069f082902f08216e011a0f488067c0604191203ba84edc78041b0202c88243c12343401047b817281392000f1ab100034051e0c4203910c468230409821d11006087ae4111a1f4100a3411fe08fe062080a3c6804011a0bd107a44076e07a20bd10f8640d9e3942048f07a08664406cd04db8e0c82802121702810786871040482061f028bc61141f0a008080b1c3a9402c5047f8c50811fc3401048f8e10872840e420f410e00822441802048e8229c1c343401082f8050830840b4219a10d864123e14020ab102884067e13ea019f0288424de3b820921005f82f0417f200068277c1884394208c107a08030415421f41038dc770412420bc1038d405de02ee08a08181c15041901002f80398049a00ef01010d0883c0206bf0b0d026c81e040b56035f05644058e061a000083adc36441942001f0410416ae1a02028103c4874340c0105cf8e2886802033f1d11018841e7e1842082103a881e7a01a71c21065086c841e8200c1068683c84140219910efa41e7e1fc202da8039c15041fc906cb828686434043e022b0d0041ade3a02198103708360439c219610f6086b840ac20241061c80fea102f0781074081364102d061f8e808618431f2090d0d5c800020737070900404122e39c20444840bc7a0403010247812380562127f0081052c8075a0c0f010d05f8870043c19) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cf033540a2e05020909034480a2c08221a590d3c4192e049219b101c54176e05020c210e8080e3c0ac219610fb887d841b021fd102a080b2434120ec10f1083ae439021d6902ed8208431720001033783d040cd60c59034480a2c311207a90cac86d043e2200c100488144408f204810325835020bb71c2106508054436420f410260803040e821eb9079086d04140207a902ed40e3e38420c2103ec80e3c0cce0c588167c3d04059d0337869c82c04066d04af87a081d04368207910333c208402a21b210260803043d720f21033340cde1a021c21061080cdc07160249025782084058e0ca100a886c8408f20f410260803043ca207410f5c83c8436820a0103d48724409a60139062c815840c8606890cb080d64086205b28257c70843a0218b901c78158432c21f7106c087f4430821a090f1083ae400021909033783d043e42066b050083164149a068900e9812ba071f04d703ec83d0418b202cf83a08009e0f221b40819bc308401a203370c5c8009c09ae0f41042081d040fc21b41055c81e4412a20459062c8204437820c4903ec82b6433720249016782d6408f21b5901c78171c082e066f075c804943fa2054101268240409020fc503804105e3a020417000081c043c420fc506c080e04090105c7868080a043a0207090218804043602044d02e3819bc00021e210db4825041b021fd102a081d8407021ec10e26800e419020d410e20802040f9201e282e3c0a040da20eb906c087f44144a02250760831343a9200810e208371403c701e30ee28171209af04d702cd80922004f1c210140874040ac219610fb880b841b021fd10e70861040a7200e90d0483b043c420eb90670800043212066f07a087c843d1a002702cd8280418b202490344812bc00221c010470832e41822091102088086404b208110de082b64337201e1031c87424070a00810f928696432b208188257c34040fc21b41055c81ea408b201e1040c8312415b219590226809ac0202047902188190a066f0d010e1083084104202c70650805443642047907a0813040182074105c887ae41e421b410500832e40f5204d3062c80d2c066e0249025781a240c8605610218865840b670d810c20814e401d21a090080830440b66081884fdc30841fb21c61000b82ca41a7203f10e1080a043a020b0104fd83164082e05c707a087c8412620a01049f87244027208d102b08092432c2068906c0814e401d20ec10f108000413b603590384830440102184d02084276e0c86047904ed81f8415720fe100b7424fe127e0a7080b7c3c04109a0328820bc740411e202d306c081424082d09fb833580b8e1e8205c682f1c2c040bc5028b8c80801d43ad21c7882f1c30840bc6028b01718034413f60f4100b7820843642004d0fc68030418b20b29079080e5a13f70c210650827ec104102e38171830841042016f07a080b7c0192062681cbc708401a21fc90013828041e821ab1044881d04072e097884fdc05bc1e8202df80138189a02df07410da081e440c4f004d062c40b8e38420ca100a886c841e8204c10060824d43d720f21002687e3418b20b2902698375404e20a008145c005c3f1a0b2882f1c7084184205e301248003c08f2028b017183f6438c2001705948189c02de00d107b8827c418a202df03f08280413f6074080b7c66e402ae05410e40829540fea0c8100b783784127f04c102688131a02df0c2103f086d0415721a9107f080ca40b8e0f410cb8805bc31a204d10260829c4392200510ee8812e40bf20b59014087ee404aa0ef90e6a824fa02df0b810e8082d6402de1fb900c0871043d820ce106c0873843c4202e1032b4171e02b204c68171c34040b360f4104488794410821a5103a081f8436820ab903d48189c3372015702a08140400ea02e30e488171c07160139002882ca410a21991062c825e432b208190d8080404086205f28171c30840ab200d101718208402a204c105c883e3406dd02e385c0862e435020791022c8204418b20c49056c8264c0ac20ff900c080b8c16b1099385c08658405c20d810e708660419c2099282f1c7da40bc6028b023c8144c058e065f02ac80bec368204590ec68312205f71c2105c081d04064e0f41054887c8409ae0a01017d815820cbf1f59032f40b1e1842082106508054436420f41026080304112207410f5c83c840fc202230da04144e18420fd90fac80c5c0a2604c684edc708400221f1101938700401821cc100988024439220511009c809440ac202d30118865840c02078d04ed4144e38420159026883d040982093106c6829c41bc205110e488144c368105e382f181d443eb2031707e0823843802001103f083084352202c68289c68c404a20230818bc308413e20c51018b4178e38420b8102f1815640a2619b902ad83d043e4204d701374156e38420b810610821040e821bc103f086d0412a20ab903d48208402a21b210260803043d720cb107908156c04df05610cb083604330201810d6c80ffa0ab71c2105c0870e4095e07d902ad809bc03020c490ee88362432b21981021c8390409a60d810fe881504140208f107d28640414aa1fc90f228780416520589044a83c2204471c2101b581444140204d301114178e0bc605ef02894178e17020281061087404121206b902f78055c0a821901003a8178c02be0f410650820843172014b059480164187200010f1086da433b21ae106c087f440b021ce10f6087b6438aa0ed90370809041822018106208196a02971c2105c0815cc0296032904ac871043d820d810cc0827da02bf1c2106108224402b209350f2881d04392207e10da0839e40f52082100a8813043d72015f023c80dcc16521d6906ea809c4140205db8269805ac18b1037381b98634202bf1c2101b58144404a20a0082f1c2e0418421f21079083d04018207410d9086d04104207a903c88116418b20c490344871e410321d690dc681adc0301014b8e1082e0418421d010f9083284104218b9000086b8439c206e104fbc060435b20a010138837540052) (ReplayFast.packedGroup 6 0xf41006081a1c3e22002682ffc30841ae209790448802441e8200c10e50832843e2201c280bbc188402ee05ff01478028c11c204cd025d417fe0bfe025b0115c08ac0c4200ef026681bc4033e1cb08077c188401de0f4103a481b4c0a1a06cb0d008216c1d9900ef83108628405621a0107668143401dd022b8310802843ea2022b0ce686d0434021e3102868221a04b7096904e682aa20bff06210e108028418420d7100d8817fc0da604cd02868096c04d21f5100e6808ac36821a0103a0800441442049907a08700403820ca100988208405b61ecd0e064096e0c421c210050830840642039103908230409821c01006081a3411421f41076682084340203330340828843762025a80bbc1b34359a00a300bb4033e381200ce80bbc1884384200a10610805dc34421bb10ff882ec413f61b41066681e44399a068707a0822443ca209790e4881d0c18a2011284fdc02840e820de107a081304394204d101908624402f101778310805dc368207410f1883d043a2218a104fa827ea02ef06210610833340f221ccd034383d0411221e510288872440a1a0c510d00805dc104100a38310875c4051e0841047083d04380218a10e08827ee3402050d0369412be095e030f01b18082c13f61f8d06544134e0f2204d284fdc1884014209fb0fa8833340f2200a3011d8123401de021f0566825e20147062100508308401460f110c488208404d601510266813040d1a1c6884fdc028418421b4103a0800441e821c010f90820a40bc20ca1009882384011a09fb006480144104203470d48809a4102109fb8e10872441caa1ab101ff412be01420c2106b8806c4095e09fb017f87d443682074100088018c1e821c010650804c410420681016d40bfe0c4200a1019080e440982068d016686e44099a02fe84fdc308413f60821006481e44066f1b41000887004026202da8257c0a3c009a08e102e8815a438021d1101f08004433a21b410e6683334072f1c910228825e2068f062103a087c441e8200c1015880244068e1c688051c188401421f51066680c843942039107a0813041122068d005140d8e009a1f8d0c344028e38d204cd02884018e0c4207410f8883d04018202b1004886214068f04cd0378814420cd706210e10819ac3aaa0169059880d1c0416004d03348018c13f600a282ffc30840e9209f507a08744439420ca10f188070a068f0017010540bbe0b7e020a82ebc06c40b7d020b8fc6834a20cd706210e10819ac06e21a210510812643ae21ff102d882ec4319a0677010580c3e3f1a0aa88105c0284184209fb010583f641ae2075903f081d041bc2001107a081304380205e100e08721439421a710014807440f621de1047087534071a030f04668175c10ca02ef01904175e13a203f900c6822140bae00cd03a68270205df1fc102eb40c3e0bae030f0fa680882061f1f590de04082e1842082103c88018c01921b4103a08378400220f410260870040bc20f4d00e0872840be200290c78804c411c203f900c6802840416030f0c3880b6c329a1d4d01c68376405de0e4d01a340bbe0e9a1b4d01d040c3e0142032102a880c3c3aa20b4d058086f020417094d04d48724213f700a10650822841e821c0103a081c840fc209fb0da0419de009a096880e1c046c104106238311818820cd700a10610801343f1a066b00e1819dc30d206a90046820a4191a088d07a0870043a2207410450862340fc21b41043281e44041506778e10819dc05de094d01a687f240fc20a0103a087c441e8200c10414802443f221ab104bc40bbe05de05ff03c88032406c61b4082ffc1d543f220829044683d043a2207410c468046a05df0c21017787e4410520c8d07a0870040e8208a100f381f8205df1c21061080bbc1e820ca10410835c40fc20de10008813043802002900988753404e20a010fa4826a409e502ef844881d040fc21b4100a68153412f10677861087c8418020f2107a08700401820741064686c840fc21b410fc8835c40bbd01c38050830840b4219a102b4832a40386067706a68153405dd01c38ca682534038502ef8177805340fc2036381b18004205df097901f080d8e380201310580872420cef1b41033b419ae1602066a8311c16443bea1ff905284134e01420c21060083c84380200c1039086c840415066b8e10830840cd604d307ec8018c0eaa1869031183d043e421ca1008d83784002204c10e00800a4026219b106ea8724404e20a4d05004046e014207e10da0806c40d2203208311c30843ca207410da0839e405b719b10e48419ae051e056906548210431820f410260819ac00521fc901388375209a7062100508308409a60f410c508178439420ca104108005c30d206a9033583dc405b60321043286d0434d20de1000887c4417a204c10e008030434021e4d0470802440b220a510ffc877d4020a04f9040840b6e0c421c21078887f040fc20347016d8378407ea0291026080c9c31e2080507264134e18420891049a879440e8207e10da082ae409a6001706288188c1fc218690634866e40a4604690d8287244346209790e608046c1d2904d38e1083084104201510450811d4364204c10e008744401821eb903c280804191a07210c3a83c8409a60a0101b1861a405de1fc90138817fc3921036381b180144072d09fb80d882194064103978e108134c140202ef01cb87244346209790288809c40d52020281cbc7084072e0a9103548080c14a102ef831d87f2430d104d38e108028409a607550c34806c406420d5103bc866c43922064d0d2680bba0bc706210e1082e0401420c21074c873c419e20f2907b481ca40d3204f10604807c41f62040902f186ce41f7209fb002687e3418b20b2903358005c095d09fb84fd8708417020c21019b82ca40ae603290ec482c040c96038f02ed826e4057201b9014582084194201510d9083d04098200c103a087ae41e421b4105008134c16b2034b025c817bc03bd028b8e80862e400021b6904a0867643fa2054102c087b6438aa0ed9060880a2c18b2)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe106d480ea4160a0e8100908360433021a0902d4804e41ff207d900c087aa41f720a810f988280209ff04ff02d1c672413a207930ff082cb43c490793805081cec184100b780508308413a2052d06ac824b40c1f04590ff08183c104104ff85c08740413a204ff03ffc0cb43a5a0d2d029680e240c82054107c083a0401de192d0582800ac125a012d06e481e3a09ff0d010140813fc37121d0d03ff803bc3c5907ff83ff82c141fd2078f06e4838b408be035f8011834e406bd04ff805080a04184209d1027f803bc084a00b70740804841f02098106c0815040b0218410cc0868241d821e210fb0876040f261fc506a881a4401021bc104108210431820f410260820a400521f9102d141e4e1702028104e881e4c02160dc900c0820941ff205a9040c81584171a06d5013d402de170209d10f4082c143c4a1fe103c783724104a002b02a0839043ec2094100c08042e01420c210e8082744064207930e50837241e8208250420834e43782056104a881424021504ff80508308409fe073b8190872841e82084107e081cec378103c382a087d84128203c283d5c7a04370207aa8077c68a401dd04ff805087f141aa21bc10420863041e8204c10414800a410ca1f910140830843fc2069104108718409fe00b7024f83a02016f0d0105c0802dc0fde1f0d0dc087a04020207f283f7c34040f5e19410720804040a8207ee805bc2e043a0218410280836040a8219610f608390412820001005b87c3419120061025980e22016f0b810f4081424030209b902b0413fe05020781024fc048413020d8102c0861041d821d8100408168e1a0202090c40835040e0a0a4503848168c02021b010c344183e0642060f0e5041abe1a020b8100c0807240d920fd1035780402067f00a10fa080cfc01820d51024f41eae0f5601008085c042c1041072f85c2810b2080700a10650822841e821c01042081c8408061bc08079c18b434590797814086104388a0d810e7083114088a05170c7c4067e02c20783010dc611431f10313802882a02069f0a2d0fa480d3a0c9f1c2103ac813cc045a0d4d0fa483e441f920a00835fc2e14074100ef843281e4a030706210e10827440e621b3100b4816141e320eb5006283ba43d42098500c1803bc1c6a06bf033a819a40f260865032741afe0142064f03c9835443ea21bc10420823841e821c0102f080f840022031707a4819a4139a0d29035f835c40fc1064f832780c4c368101838ec683fd433920e690224865e413aa0793035f81e3c07ce1b4107e0837840306021a8077c03bc00061e2104a0836040a82012100cf83a040f2e079303cd821943fc206690582839a2033f197904ea81e4c045e019e8077c028401de1bc10420823841e821c0102f0807041cea1c850e50832840be203e1000880c8401e6072f03c38308409fe0fd9005b839a404fe18d90d14875440cd20385049d402de1a0200a1061087b54385a0c2d00e680e143d9a0241005b820b40c8207810334815041fca003f04e483b2209ff0c21041087ca41ae20fe10da0834a408921a290182819a409fe002b0ec48150402ad00f38050830840ef2072f034887f8410421c6104e8839a4110a042d010c86704025200f302a083e041d020b050432819a201e70b810e808390436aa1f61032082504000203610644803cc0ac2057700c041cbe32f2019f84ea81a9a01df00a10610803bc1aa209510190872840e420f410e0087494108208a107e08208415b2021b0f4281124030a08538fdc8639438821ec10ea4836043fa21939049c8214a01df00ef07e08067c01420267039783082033f00a1061086a4409f203210e5083d040e821f288077c028410820f410e508099a04b70d010c72837041d9204bb8ff2804020417082d0c6c869a2062f18d903534193e18420e350327830840d7e03170d4881f841bc204c1001483e44041500a381d8862c20e5f0721039741c3e13aa1a2902fa409fe04fe070e8013c71e401be0068800bc1b540101012f85c083364088207810e20804bc1f0105ff82a08720408bd00df8e8080d840cb21ab902088090401be00e88187c3fd41931017787fa800b20b7f0ff50ee4406ae0142067703f086d04036201aa833bc19dc0141036383c886ac40f9a097900a683952045700a1008d819de3f9a0fcd01904018e3b1a0ff50fd440f6e3c4209410d70836040a821ce103b0814040dc203da82e7c17240f9906c7831080c9c0a2206c706e88173a04bf18e50fdc82fd2066f0821016d8708401a200c9052680cda072f0c2106c88328410421a81034087642066f1f910500809c41f210553813c8020203870c210e50832840385075b83ad8308205df1c210610835143f2104af87f0828220cd706210050819ac095e1ec50f7881fc405de004d03aa40bbe05de055303f081d0400220f410e0080ac402620ca50e3487e3400a202db03544154e194a1f8d0354835c40aa60051019b830840f220ccd0410832841e8208910f2880e5a0aa70c210e3480d1c0d1a1b41026081e440aa502ef861082ee43b9a1c6901a381a343f1a07e10da0813040d52079100a88079a095f00a1025781f840e820de1000887c441e8204c10e008030431421f210158820a439420ca102f8822c4026208e1004880bbc0012025f014740bbe05de068f0fc88018c0cee022a8031c2ee43b9a00628115c1884045603630031816fc1ba203ab02668680205df02ef00bb86f34135206210e1080c3c340205ff0566825e4179a03ff8d5880ffc3921030f861080c3c002e0821006480b6a002f04f301e68005a0bff1c210193814440b22072280bbc028406420177012fc2ee43b9a034680bbc188418420ca500bb80d1c091a021f002880eac100a1c910566862c412f21fc106f8833341042025f0d408026c1b9a1d5080bbc188438420c21051086ec40b62030f0e348097c00a204f3041040bbe0c421c210398805a405dd04af831087084160204af00bb81cc436620b3102ff834a4139a06690d6681a1c0b9a03508343c22440122) (ReplayFast.packedGroup 6 0xd010e8081f5c1d02012107c0836040a8218410d4287d84020205610eb081f9a0ef70065009f80b94085d080b868080a043a0209d1040587094118a0c250062867143e8a0f45058081dec112e08ab010d820cc38c2088b0fe28047c1e4a05810c228207a023f09d1008f83a94104a18450c7c81ea41d0a04250d9281c2c104e09808385c3a0432b20307050c87d640c420ca5040f81604175a03ad02b0804e4328a1f6903858133c38021a010ef083004067e04970ffc8115a11170d0101408222c111e0081076080a94088a0d810fe887384024203690e2283a0402021b8103128224a11170d010140831143b5a0f250445836043fa2058103bf81f3c1d820eb907b283a040202008100f987f94124a088300f04086e1a0202810e808691404360c4500b083c943f0a0d8102a08160439c21841076087d843b0200450080815841d021cd90ff2868940b5a03b7004083e141a81021b810d8340405021d01045381e041d0204d9059c8112c1f0a18f90c3086894061a191102b080c1c3ec21fe502a083f9404c9044b81408740401020ec106c0865841d5205610e14868943cc1021b82d28086a0e5702690ea840e9e074e080b03954209e0b02081e8405c208c0d920781009082b241f02004506c087f440a821ce1071c83b043c420eb9032087e141016082702d281eea101702810e80800043212080b00408112c0e4a07ba81f5c7204190203ea8395c2744384a08c5061280314338a1f4507a282c0410fe0139068082e0413a2072b03648136406820b3904128146c1d8202a50640811141b021fd102a08738402420c450e5280da41c821c450740804040f5e0a190dc081094364a1f590e80812fc11270dad0c7c4146e3a021f59028d8691438c20893043b40cfe38421de1060080cfa1127028100408249411260d01014081e0c0efe07cf0f30815041d0201010792804943fca058100f9807841eca08838630809920a370d010140874040a3605ad0d128220c1d0207970080873643fca03b7004083e1431f20f2502c0876041a8103b78c22863e4335a0c4506c0826b20f27092507c28618201b70f410e0087284194208e1006d40e9e050209d101d381e0402420ac907c0826041b021fd102a081604308202c9076087884352a0d490fbc803c439920eb90fb0819043b020561009c81e4c34520dc901db81094104a05af0384802040daa005281dbc143c34520dc901eb82624030a03b7001f81554035a00ef021b40ede1a020281058480eda099702e50d524163e0c4200a10178873c419e21b2902788163c0995079383108028413a207930178873c419e20f2907b481ca4365219c50278827140c25079384e881e4c384a08c50612803143e8a0f45058087d64384200a10e80827440396075783ab8000438c208370139861c41402073f03378107e3bca03e48337c18841a0209d104c4819bc398a0f410c5083de407ca0189008083ac414320fc1020f86804318202210f56813040a4204d106bc805e20eaf09d10c5c8142406c2073f02128009410ca0ead03ab41e4e0a1e19b90580809ec02ce079303f7c06141989079383c98127e030a1d7883c9c02843a02087b0c84800043172073f0c3881e4a04f7018505bc4042e3a0219090dac8000406c2051480e5c2744384a08c5006287d141e8a0b01027f8050e0e82001107a087004394208e107e086f041d621d0104e8820dc018e1c6100a1800920b470d7100d8820da09ff07e10da0806c409fd074f835680402074f1c2105c082744398206c9026c80d04167203a7046283094018a19c50fa282094154a0dc902e481f840e820de1000883d0409821c010f90820a400520131050082c0433620f910fc887d24392103a783108028410ae03a706e48217c10c6074f043740e9e068a0ca9035481d3e3eb2003f02dd8213c1602079380c1813fc0f35003f8d148372430d2003f02a08049c030a0e948077c34043a020781009082b241f020d810fe88150430820a25029c838e43c420d490fb081904192a056101b086ab4155a00010c848112c131201e5008080914328205c4814bc0824052d06bb84848089401d2076502bc86f64328a1a7902a240cfe14020b8901104150e0a8604a082c3c61043302058700c0413fe05021d0104e881ea4026a0403027f80ab4395a0cad0f74812b4067e06bb0077813a20d7719c90050830840d760793035c81cec170200a104e8835440ef21fe1034886f0439d20841058283d041d0201c10e42804841b0219810d3080b24341205a90eb4834e403021ad90e04822141f420219021641e4e170200a103c9835443ea21fe10de0873a410820b0507a083a043e420d91009083e041b0205410cc087d840ac2013907fc81f64030218e907dc82a040a42074e835dc18841a021c2100508308407321d9903c9835443ea21fe1034886f0439d2082104208630411c20b0507a08130438020e810f908364412e204d103d88004402420ac906c087f44308202c90d04803c4103205a90eb48726407e20751035d86364090a0c85034486c0431d201010540817a4340206710c5682fc4136e0a00835dc34040d7607e1067482ae4060a0f010d80810c4020104ff827f80e643b3203a705c0874040b4600b78e96822b4016e00ef0c9681e4c3fc2092d058283a0403961e4482d1c3404050209d102d181f2e37121d0d00568000c36d200ef0fe8878b416d21c7882d1c168c00ef007700018788412821ae106c08150439c20121028081b840f020e8103d781f2c01de07930ff087c3200ef00a106108274401de0425039d8340405020c210e80827443f8a1fe103488789410420b050e3083a0402420ac906c087f44308202c90d0483414350a0ec10f10803c40b5208190040800043ad21f2d0f2281a140b120d65079680c1400ed03a781408740413a20ba90d96803bc1b5219c903c987f8407520b05074080e9c0b5104ff805080a0418421d0104e8813fc1752072d00d086cb43392073b0e1082e0401420d510fa886f0410820f410f908364401de)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70f00438254c18e207450fea87724074a06a903aa81724031a0a2904d581f3212a7062100508254c06ee03170794821d418920b29062c81724031a0a2903e68062c04150317818b8028206ef1c350654835a40ad205c901c680634145207cd01bb825e212a700a10194862a4062f03210e5080e4411820f41026080304112207410f5c87d04062d008784ad800b40cda1fa884adc756434da19f4818bc18843842058b00ed86cc402d20669018b83d220b1718490cb482aa412d2053b82e48252e145207cc80edc076c005a0fa90fd480634092501db83108191c0406049305288076c12bf18510d004191e0c8e05cf053641b0e05020431038481b0a129f00c104a1c7d040405096383e38158209f705690291835a2065f04590197425ae35b2018080f5c1884384201eb04b5813ec1a020b810cdc806140aaa096304a1403de104207910c324161e0b0e0b808433c188401420af103a280e943b9206a902e48756410cd035783108028418e2074501d281d543ab20a290291826ae13561ed484b1c2e0402420ac907c0826041b021fd102a081604308202250cc0869840a7200e90164868240d2a0d050d4283b040af20e590f10879e437f21a950fbc803c43972090500a282a5439921f610320876041eca01810d6c8258c0bf20b0101ab81584387200f681abc1ae406ae07bf01c481c0c01ed035781ab803de01ee04c502fc82c04129e095f04a5814ec0ac20ff90ebc8162c12b5053b8050830840d7207bf01c4820ec070a0961061c875a40a76008702c58254a129f035704a58253c198a06b90ebc818bc0b17058b05c087404026e056104158718402720ff906b0815bc121a1e0106628014c120e0f09026487084106e027304258280409fe1fc900e94014e050209070264820dc3e0a0081002f8014a074f0b810d9c83ee4099203a683ddc09b4340103a785c087404074e0559035c826e406720d39015c8385410860781009082b241f0209810022836043fa2054102c087384308202250074864e41a0a1a8507608788437f209390482873243c821d05032083d943f0a0001058087d640f76010304e887d140fde06aa83ddc2744118a016703554040e01420c210e808040c0d56057701c4806140aaa05f901c286ae4151207b703dd814bc1016092300438241c12060e690094834a40e2e049b06e4806aa12070e9506e481c5c09fd010384e887094184a00c50ce283d14104a0d0101408740413a21f89038b8040c1b9204ff017580094120604b9048987eb400da05c902c4861940f5203e5035181edc309a0a8900408662438da024507c4804040aca08308351c31b43481091387d681c4c0f59090384e8817e43c4a1d5905528202e0df20ef90f0a833e205d71c2100838170414021bc1046880baa02070d010140824240f7605a500408040c1f0a18610c8882a141f120831013286f24020208e50eb283692074f03a704058240c122609d10f1287564154a0b3903c08048415920d810fe883414120a05f901f281dee31ca046d037c4240e13a204b9045b823fc1206194105828013c0ac2013903bd87094118a0c250062867143e8a0f450212868a40d46028104e881b240f020ac904c087f440b021bf907b282c0411e619b901f281ab4031205070de4827ac1061077b8e8081dec0d920781056483e043fa2054106a4824140c8208970c848762400021a2502194225e1a02098901c486be43eca0be5037c810ca0ef71d0103bd8225c00f508f384e881b240f0201210564826041b021fd102c081d941a920905075c876041eca08f3001286514317200db0fd6801b40ca500db87d68036c0f5908f38e8080d84000209d104798194c154908f3847980afa0ca71d0104e8804e40ca606a38e8081dec0d460001047b8225a086705fb00c2810cc3a02090900008225c124d04338e808691406c2077b02194240e3a020e81009082b241f02098106c087f440a8205810112814e401d202c903b283414350a0e39072c83524120a0eb90fb0819043b020f6502b0804e41206050f04778247c000208970c8481b2413121f09068080a043a020001044b8246a11df0d01014087404344a00010c8480e240dca08ef03648262435f209168481c2744384a08c5061280314338a1f4507a28240a057f0d0101408740400020897015f4240e120608eb03bd8225a11d71d0102f481b2411d606850eb080d9211d706210140830843a0209d10172802043e0a08eb0c5c80d840a121d610012810943c8a0bb90d148162400da1fad07d6861b41e8200c10c5087c841942047f0f8886804092e0821043283ab430ca0d7101a7423ae3a02000101b2879140b120b6504754240e3a0209d10d128000411ee06c904818107c1311089786808740413a2089707408048415920f8104c0836043fa2054102c086104144a022503b286a141c721e2106a483ae40c821d8107b28040400021c6102c7822ac32120389012280e14089e006d059c87eb413120fad03d6873141e821c0100e0832840d3508ab84e8823141e8a08aa834dc30840a1e19b9034d822ac3c6a1ba105a8826a4067d058f80508308413a205a10cd0870940a1e19b90122821b4089e08e10036870040f5a1fac8455c1884014209d10455873c419e20f290d9486714048a044f0036826a43f5a058f07d683d0409ad08ab84e8822ac3e8a07ef0287422ae13a20245022781a1400da0b3905b280e143f5a098907d681eb41e821c01065082384184208210455827440fb2012f001282ee40435012f8140804bc11be0555004087714375a05c4810dc2744004a1a81040883ac4053d08ab8ca280a0406ca08df046b80202112f0d0105c080a043a0219410582804040f6618410018800041b021fd1009080e040da21ca503c086514068208d700408082431020565054280782117f0c2103f3861940e82001107a087004194208bf047082084314a1bc083f3c30840f220403041041a6e0c4200a10610831c408e201c50f6283b140d36008483bdc0a043a02077b0d12802043e0a) (ReplayFast.packedGroup 6 0x1bf03f1821041e8204568447c0cb43a5a0d2d03f686fb417da038900c28047e3d82064106c08150430820ec1008f4115e0c42008900e082e84104e0bf90d0080014107d08278ce0808820e1719e9005a833d436320335058c80ad435421c350ebc871d4030a0847009a8207e069e06d7022381504023f0fe5047b4222e09de04c90417825ea0ebf075f033b413be126e04ef033b806fa01f71c2100838126c04421c1905008234400a60d9105c883d04098200fa8419c1bbc11bf0bf901104086e1a0201010c20800c40a020d810fe8815041cca1e5501cf80c5409c906ef8310868040dde0b6c8229c26040eed07038ce0801fc3b820ba1038182a8202b70c81047b4242e1a020b8101f6877b41bda05ed0cf6827b403da1eed0776806143b6a090b06dc4109e1b5a06ec8003c37c43619012f80978001c12421dc104b78109c02b604528097c025c194208a10d9083d04380200c10550808041e42047384908770408e503378610872840e4203370c464135e39420721046083d04380200c10448830043e82029a8455c249c046d069b84e881a6c1d321b350ce281ba41d420b59043a8061433920879009a822aa0d37058f033b8113e13a20199059a83d1415d201a905bc87f54026a0185043c822ae069e023682c7c27440cee0f45020fc67243fa9034f82cc8000c3c4209410475c36040a820e65048140e7e17020e41032080e7c38810917811b82de2033f0fe500cf4246e3f7218e50e2086f2400e606408301c188418420821065083d041542060304908770434021aed0576871240ac501038644870240205023780c28111c0dae084702a083f940ca507cf8c2081404388a07cf06c08150439c20c4504a081114046d08ef87a0872840ced060385508180a04871fb90c728095204af1d010176873b40001033787a0870043a2209350f28830041142088d019b4249e074e08478280802cc0a820e4104a08211c024d00f786108210411c20f410e0083284002200f6821fc70841842043f04938095c1bb21bc104208174409420f410e8880304038219d101508021412421ecd01214249e38420c2104108328436420f41006082a841e4204db04904214e31ca07eb04294193e108218c10470817441e8204c10e00874443e4200290008867440c9e1864847bc0a04074e0297032940afe01560cec8329c340405021bc90272871b40d5a082b84158020206af1dc900c680d5a074f03a706804036e064601850280815040dad043385bc83404030a06d702a081404074d006f841f8670400de01c0844bc011c13d705410479c3f941205037781bb83402122703e707e0406ae18421c9101c38120a1207073702f9402ae380204ec83e1c700431d903a78cb6815b40201060b83058055a0a170621005080bc40bc5018782888082c030e0890827fc0abc1081070387a0802220ff70d0103fd80a0212c70e610e3c4226e3f3201008331c242412220bd90d32869e20a670b810e80823b411ea0560814dc144405360a5082ebc1a240bad029b83108708404e20dd1014d40fae07d6053303318226a07770b8107208616410b21f61002a826940c820c5501dd8258c03021c3903814258e17021b3900dc8258a07771d0101dd80e24348a0361027f82112119706210e1080f441195089b844d8150400aa0641068082e040c36050b01d383a040f8600aa8405c11e43b81073781408064c041200ed0de44168e0b46073683d1c07ac0ae905cb8eda8172a03d703a700f54001e15421de1015083d04380200c10e50870440942000681edc3404128203db02a0839b43cda07a28297c360403b206108229c02840642045307e086f040ea21c21005083084064205510134836840e921c1107a087004194201310410833240c621c908229c1884108208e107a08700431421c1106d0872c4339a045280adc3ac43eda015a8081c182c030103eb82808186c07d5095f81e88257a01f70841007d413fe037205608425c0e343a5107fb8fcc869940ff505838504829440b0619e08305c182c3a01062b81a68023209171c45024580202077703bb0e1c818aa04e702390144420de099a02168347c70640441025783108708401420c710238814d41bb21bc1042083d043e4201c1050080f540109080380018788412821ae1047f836040a821ce10090814040dc2078104018095c39820866804fc3db4340101f783b6814843e4900a7831087084149a00a705004175e0fb2188880ebc172430c9018387c083f940d3d03bb85c0874041c82064104a08060407760388818dc2e04094e01270e0486424030108b3858080a0411661979037580c6c0b32000300c187884128219d90f82827541b02054102c080e041902008100eb81c140bae0d290ea081b0a0637031b00508060c03ee03210e5083d0410820fc10ddc8027c025101f784ea86ee402520b210de0807dc0d1d090780408015e38da1bc88459c69d4194a08b3018d8132403061bb900948126c018e1bc1047081284380200c10db680a8416da0056818dc7c143eb20787018d4014e0b8219c1054040c6e0636005302a08064a00a70e41032082504024e005301204064e1a0202810280872041fca0c8100408141c3a8204e504b680db402021d6d06b640c6e1a02087902b6865b432f20101028081504025604c904ea80c6c032604488029c211c3d09056f859c837040155082b84b6804020d3f032303c083a041672069e809bc0c8c0b970b8104858172c033e07810740815041c8206410093809040682062f811c806020a970c2107ec81d440a96081080c5c0b94048a008100b68040206470323068040e7e04821b5901cf40c8e0b1a198d00804064e0762019303f04067e1902016100cf4111e17021d010760832041b0205410f60839041282012701208111a03270193019140c5e0ea20e0481bbc79b41cda010080cfc0a040a2e019f0c3081394379218550c88802020a2f0517014040efe01421b4103f087f84077d05d38140874041d0a030d02e9426ae0c4200a1026483f343f9a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d2d0e8e4011e0a36061d0479405ae136a044b01ba40f6e07b6064f04da40f6e07b6064f01d440f6e07b6016b075a824b43ab20173022580dea02d7016b038587a14008e1a6d00eb8256a008f01730df28112c03e60a1c80b5c3ba439d21d5900b98112c02d6061c81edc0f6c008e064f0e7440f6e130e092c8023c011c0a820fe501ed8000c02a6064f0df2417ee0e2e098e81edc0f6c130e1e288253c23fc094e19410030804040bf601810cc0810e41b021fd1009083f443caa068303c04129e3a020e810253804841f020c8906c08150400021981018d4062e1a0202810de48062c09c90153814381cd40f05028781438054c1e6a078280a9c054c01ef088b007b4054e0f060db505c08740411da08f501ba804d402a609028143c223c0f060f350143812fc3ae902878fdc871043d820d8107608214a0f070b0103c180bd40b320b1d0ddc8223c103e18e90f7483ba40dd21ae9057480ba4050d078381408740413d609e900f487ba41dd206e90d7482ba405d20783071a800fc38ea09d5030e400fe13aa0dc90d148187411d204e900158150410b2088b0c74816be0fb2050283c1c18bc05ea0599058e86ee4111e081f0c7487ba41dd206e9057480a1e006601bf049b814be0406088a8317c0a043a0209eb0cf48307413d2041d00f4832b43dd20ee9037482ba40c5e1c7500618187433020d8100ec8097c19d204c9025f418be0992062f030e868e4111618e9029780a1a0e9f0d010280872041fca0d41027286f241aca074e8317c18bc020f003300df8041c040600ba843bc69b4131d062f8317863a20fcf02410e2086d6403021c3903f3418be347204bf0674863943f720bf5049c87f443a92062f01cc87102097f1a6d04c78146e0e820011045383d04380218510cc8862843bc204df0101877020897078f0da081d043e2208a707a0803043142009104658124a114f074101938262a0c5f0b810c7287ee417ea01d9049c836043fa2022500748752417b2001d062081eda13d70b810e80823ac065a1d2d01db8223c003a0d9904f540ede063a0d1d04f58747211d7070b068e823ac0185070b838580a02006f1c75009a83a0203e70bed0e0e8207403e501d7809a8075a050f02810e8080a1c37720135060e827a4083a01e9065683a04006e03b68297c0a043a0202870ddc804d413d201e90656814bc3082003106c087f443d8200390f6c80f4c073205b682abc63a4050d052f814087404050e0c1d04f48107403d203b6802bc1dd41a5a051d0c8e82474161a1d19036b804d4377205fe807bc0a0406f6011d05ba8787406ea01b5009a86ee411060e8103c0803dc30821c4506c08738407020e6502228235c01020209002b403de01ee09b504c3875d41b82049b012d403de1a02008f0582865043aea1eb500808380401ee0d748441c048413020d8102c0861041d820f65047b40dee06f61bed04418387206f7028100b581874343a0a1d0385c1b5c0e1605410ea08082406f5016b868080a043a0208830efc86ea41bf20ba9010e870743d52013500b5814bc1d0201210564836043fa21a8504828090c3b52064f01d486a943c8a02450e04804040d5a05568327c756407c5052f829780ea40c9e0ac90fe8824140486062e8327c1e040c9e062f8ed48261a13070b81021c824e403021b59066c808a20c9f025b012180fce07e60f948297c3404160a19410030836a4020206ad02ab81e04011e052f0700876a415b219a907e0817240c9d055785c08048415920d810fe8866043272093900c086d64031205568297c1e040a5e07af0c1c816040db21f8880b5c2e04308200310280836043fa2054100908076434aa1ec105b4839040cca0e8103c080f4c073202430ed4805ac1b5209830030806043f121b59026c833643352022902e482b640c9e0fc084c1c0ea43ab2069f838b8148a07a70b810120808e403f5088381408740411060c1d04f48107403d20cad040e863a4026a1bb901db8610400620d810fe88048400721ed90740816dc07321c3900fd416de17020bd902db8195437b103b781db81284018202a101e980e640d3e0e8103c0814bc0d5e1ce902a08101c1fca025b067441a7e1a0201210564836043fa200e9049c82f6408220219000c8088402021cc50356818420a5f0e81029781e0207a703d302a083e041fca069f074081e0419d2052f0203873a207a7064101cf8710439d21fb90203833a2076f0b810de083f04076e0121056483e041b021fd102a08660401d202c9049c8190407a61c41012086d6403020d6103f3c310417b103d3868080e643b320bd90208800640d1201010f00813a40d5a0bf5030887ee407a60ce90474817240fcd03b7874081e04076e03990357815041fca025b0674814bc39d21d5904c1414be1a02194103d780404330206ad0184814ba0d5f0b810720821640f5e0bd902db810440caa0689035740ede170203b702a0839040c821c41012086d640c5d03b7851c876541fca069f0674834040d060dd9027c804040e7e19410eac873a21107028705f6807ce0a2a01350ddc8075e069e01ea836dc7284194206da8143c2e043a020135040f80cb43a5a0bb5000e86ee413d500f782e481f9c0c9f064f007b41f9e18421bc107e081d441d6208bf03f387164050e01d68097c3214025d077f82a081b5a112701850449402ee38421dc1005f82f0414020967005d819dc042d09eb84f58190211270847036b8150402b70fe500ad41b5e128206d6824dc340405020e6507b287fb41b0205810e70861041d82098107f6804041d021cd9014b835020917048b008041c2e046e084700018788412820d8102a083994190206528445c222c08f2070b024d4115e1d920e6507f2836040a821e21036bc000c0dad08eb8cc0823ac1c81081f84238207a093704c9024d41f8e154208ef00df4035e1802075f0083420ce1aca0d40824dc126c35ea06770e5080e440e420f41026087004154207850dc282e84107f0621041f86704000a08328447c2e04111e1d00824dc126c01ae) (ReplayFast.packedGroup 6 0x4ff0da8878d416a20a350fc680d14099207e104698262c0e8104ff84d487d6409fd09c7818c823dc198904ff80508308412f605a10cd082cc4386a0041027f82104055e09ca84bdc25ec158a063504e3425ee12f606db026487e340b460a6c836dc053c0db5045b80c281c2a12f706210e1081cc436621979037581daa0fe706210e1081fcc3372097b023c8116c0e62016902c2810841e320719059882d440c071a990f34822ca08b704ff03f78059c08b504ff8050830840b4219a10e1a826a409fe0202822dc26a4029e045a8267c6de40601014f84e78080a12f70b0104bd4134e0c421c210343829440a220bd10d58868040b220a010f9083d040e821b4103f08219409a506878048803043e221b41034381f8212f7078704bd8059c029d097b8050830840b4219a10e54825ec0081014f80a783c540fde04cf03014206e030a091c8301c25ec37820fc106ec81d440c0507cf83e781e5a029f014f022dc06141439014f80c2833140db71c2103a983d043e420ca1004b81b6c0942014f00608116a0db706db0de040bce1d821d8103fd41fce0fe609bb031087084136602f304ea8206a04670a03035dc15040a0206ba8501c7d840c82012701208182e17021d0103058055c3ac20a028179c028418420197017982c64386a09a901198267c0992000f0095812a40a821bb902fb81aee074e08f28119c11e40e161d788179c0bcc10370d9d0455c2874088f0447014b822aa05e702f303f5c26a4040618a1010087d041e821c01006082104114208c1004b87d6412ed073786808140439020fe5064081cdc0202029703f5835b205e70b01017941a1e10ca06868179c1b1c0d1706210e1081324001e022f8129829440a2204b10df881644045e0f410f9083de439420a0106bc8654416e20a050ef080a8409821c0100608134402e20011025081f843682067f034580bca0d8f00ff02648009c0d8d00ff8310872840e4208c1012783d04380200c105508224418021f410288803fc340106c78310809dc340202530363403fe38421c5101a9828020d8f0a5102888714417a206c703a1803fc1e820aa106d880d4c3b6100ff8e10830843e420931050082a4406a61de10d1a870043a2200110ce8803fa045f1f5903a941d0e014207430048808bc0182081a83a1c708401420a5102888664438a20a010f9083d040e8207430da080c841aa20232806fc09b43a99035383108708438e2059101a982dc2004f1f590ce0806fc3b81064f868080a040b3a199d076441ade3772051883bfc6ee40a2907f3868080a040f121b8904ce874341e3203190d8c80264033a1e9d0586826a403ce07f303bf81adc3772064e835bc13240b570277010141dfe08be1c8103bf824720fe7047903f98193c099206c70ddc838b40b5606b9061c834e402ae05410e40801d41d3a069d054e86a740d6e0fe901538009c3c5906b785c0874040d6e01810e04809043d820d8100748788412220001032a8037c0d0905ab82d5823c405a60d810e1c81f6406c206ba82d5c1c040b560ab90e608229c0fc107f386d681fcc0c3e0a9c83f9c6ee43a32066f8fac806fc126d01cb8fac81c5a086f004d02fa403be379204e50077875b401da082a8077c340401de029d06b28040201df0281014b86f2409ca029d00b6808ae06da0080814bc0a5c0501010f81008043c045507cf839281f3a0bef050102a08182c02ae036102fb4267e01420c2102d086684395218a90e1a81324133d01838095815040a020182844bc15541b6a1c9d044b402be308205010e22836040a821ce1062282504088a00af0c308174c31f104bf8c688046c0ce1018f80c7808ca09170d01014081c240862048a8481c140406371c81064081fee1a8207fb0c40408ae04560c2084b1c0a04308200310e22836043fa21ce101c0823c416d20445031f802040daa096306a0418fe0c7e028080f3c275416190043868083d640085022b8c5087d041e8200c103a0823040fc2022b00f3418fe0e12063f0c4041a0e1a020e81040381d8e39b209e48267c133c0ea207628197c30840fc21b4101df83f84065d04ff827f8010203771ec100dd8752208970c9d0d82824b2008f0f41026081d240d1a016a840dc7c441035016b8766836820d4f1c2105c081ae41ff2018107dc86d641402098905588730412f1076f8181839020a0f0dad0c4e863e20fd70d6502724214e001e049c8329c145c0ca5095b84ad8097a10ff189d043f40dde3f721c410f60819041b0205410c2083b041fca037704294006e003618410280871141b0205410e708399403b20665022281fac3f12025e800dc340412120101000d823640ec21e4106c08150401d2057907f282f640a0e1a78843bc340417020ded044e807b40c66009c84adc24e4022f01170e2040c7e30a20327012780c7a0c671fb907fa863940df20633009340c7e014207e101d883f840642018f018f4093e049e1ca08327c7464038704c900074046e0c420e050f8e86342133f06210e1082044108208e107a08700431421f2101f0829440a22099e8465c232c0a2106c7861081b1c09ae07e1008d835c4104201c3045086c841e821c0100608224404020f21014d4234e01420cd5000a86e8416a208e3051a81b1e0e821f1107a0803043142009103634081e0c560e548497c234403a5079f8e1083084336201d30fa4803241402082101fa81e7a053f083500f58000c3c421ae106c087384024206e103bb4120e18420ca1024180a7a0b0f0e01026c8161c1b021e650732824ba059709d101658081c0bf61d59046987892040f09d101038193c3c4902078103817ec10f2095a81edc21e41e390207810380f6c0c9e071c8103c193c363903db81ed8081c10ee076f044540f6e07b6064f0ff440f6e07b6064f07f440f6e07b606a70eac86ee43c5106a784c781d0400220f410e0087284194208e104bb40f6e07b6031d068e871d4010e098f00b987c44018200910353805ac02a60541002380ea408961a1c80a9c2e043a020e4103208030c065a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6890fcc8122c084a053b041241dbe18421d8102c08260419720c1103b78724411b6096b01f8833041042195905c48278a0edf0c2104e8804e40ede082104a581d443e921b0d0212809640a05076f84e881dbc014d094b861083f641fc2094b01184236e1842049707b88208408b20dd90179c06943aa1058f82c787f3401ae07e30e5081c841e821c0100ac87944108208a1017941e2e17020c5d022e8060205b70b8104e881eec05ea0c5d022e8060433020e410c1c836040a82058101c081404190209030264819dc004a1ca107a08794405b507bb84e886854099206770fe6872840e420f410e0082a8402b21e510420830041142004b001280bce05e604970468814843922022101f8838c406661b0c8179c308438321e5901108724430ba0681018b8208205870c210cd8872440d020051041080bbc0ea20d71016183e4205b709d10c40805ec0d86042504128014405b5004b8fb486ee4009607810090826041b0205810c2080bca00971cc1002541f6e116e055301c0876041b0205810c20826040fb5055381408235c0aa618808025c32e4088e0c2104e8825dc10ba06770fe6872840e42188d046083d0438021d11006082a8400ba0159049a879443f3a08a1044687d041af2090302a08390430b208590608825ac3922004b041281eec38320497005387d240f1507bb8310808841242030103fc81eea00970b81061082744393204d9025f806040ea21ad904108125c0edf00c90e0c81094044202190207425ae170209d10cd887964104a0497026c825aa12ef0d0105c08274412ee076f0e48866c43cb20825024b80c1409b20e010d6c82a940302062f0cc0839041b0205410090814040095076f868082e04050209d100fd8360402420381073283a0411ae076f014b8020431020d4103fd803b40d121cd9001881404084a1fd102a087d243caa0e41024b83ee403020061046d41dbe1a0209d10222822dc39c2062f0e2282a941b820b3903b78040212ef1e510ce883d043a221ca106508174412ed04478f90830041e420f410e0080304108207210d90819dc12ed00df87ce8037a0ec70d01014080fa402820d6d04348279209770d010de481394139204ba824dc34043fda049b0e70805041fda18808075c2e2401d5005f802f81d8a006709d10462800cc004901378050830840c2a0ba082b3c0a043a020c1d020e81e7404be01d902b386e7204e702730740400be030a002f03764045e05021d010efc837e404860185008b4256e05021d01060e81074030a095a834fc1a7c1a010117808b824120d3f1bc90eb68620208bf024501444145e050218410e2281e5c1b021ce10732811140a2e1bc90272871b430aa0080827dc0484130209d786c0816041d820f65032941dbe17021f990df4835040302076f014b407ee1a020b8104e88610433020ec1014b81fec3b02058104c083a040f0207af0317815be0ade0aa480cdc04d4173901d78ddc82ed20a5f09d10ddc80092105719c900bb4040e13a20aa501ce878920c5f006d016541cae01420c210158832840be2075b041086e443ea2072a81fdc090415c203fa8147c68541602028f0fac818ba03170b8100c5815041c82064104a08000c0256024100818021a03170d010140814041fca0c81014b8062c09ca1bc900438785415ca082a8317c18bc0a5e078301bc418be0f060cc48297c1e0c3af21e85029781d2c0c5e01d7050e41d2e0dbe09cf010181d2a0a5f0b1d040f86ee40a2a02b70297813ba051f19b900c280a3c03360cc50ebc87a1406f21bb903998053c0ee5019b81bc80fae3af203ea8499c7204190205f3014b824ca0ad70b81072087d840c82094102b0815dc0ab201810e4886b64381202310c5c815aa07d71e85066281ccc139e0203050e804d407d5028f86cc8166400061e2104a0836040a820381028083204051e0cc500cd87a140e6609cf014b8080c0ff60773844581452033708e3000880a5c380207fb00cd41a0e0d0607808147c028418420809014782104052e0f4103fd835041b2204a90c6a867040ee504a786808129c170104a38fac8128a025f1f5904e78138c025d041b82808106c03f507f383f982e641b320599000183ed43c421b6904a086b841b021fd102a087384024203810732813540a020c81037087d6413ad0293843c8079a1167076b0cbc41d0e0c42031f0d00803fc0e8509d780508308413ae1b510454878d416a200990f8c87ca40e820f410c50826a4094604790101828d4052e078103fd835040d07005f03414275e0c421c2104eb81cc43662016902c2810841e320719059886a643cd208b301494275e01420c2104eb8168433421b19058c821b4108208e107a0870043142001104d48102c386a0323047f8201c09f509d7858081acc13ae073284bfc275404ee075304e583d0412fe0fc084ebc11e413ae014f022f81a7c143a028780c2823da0d3f08ff04038075c030a0d15034f86f9213af0d01014081674333a0457822b876720fe71a3903f9869d413ae1f590143804dc1e32031904d48111a0bff05ff05014111e1036088b0005c21e400ad0287868080a040b3a199d0301c767410f2045780c28115a026f0137024f82c040c06028703f781cca050f047903f7804d4050e0185047dc222c0efd05cb82668172c044102878d0a807aa07d703eb00f54172e3ff206ee83b9c17041ea10603843c87084084201350301404de13520879009a807ec026e0ac50162833140dae054107f281dcc099205cb0143404de026e07830ebc404de0c0601368383c79640e0d0137809b807ce103e088b00f94180e0c4206030e10407ee1702184100fd802cc1b020239047d4180e0e62016902c28180a0b0f083500c181e040b0e0e8080f7c3dc403dd09e3852681db43e4909d780508308436a208a90f1a82d4401321f1904d48275c1c6a0f150fac8278c08f21a1500f58002a033708e100cd802a213af09d7023c804d4088e1a1500f581324046a09de84ebc275c088f19b9022380de20fe700a1061081fcc1c6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cf1067883ca418ea061284c7c263c0fe6082b026580cbc06b6074107a083284026a04370fc6829b2086f079f021b4132e3392078f8ec6867d2131f013507764007e1a020b8101408007c3bda0ded02f68227418ea0eed0ce4836e402420ac906c087f44350a0ec1048287d640396098f0da081f84013a07a903c782ae40e2a1e15038e8132c010105af8178873c419e20f290309c1a640c260874800fc0a7c034f07f30ce48763402ee19f50071c7d64130d09338280824ca078f1c91030bc39543cb206168499c0e9c12650393861083294126e0ff50ec6816fc074a040701ad80d5c11b605410c2c821643ec2094106088000c10ce1c9901c980f1c01c60671002e8069c12e103938e80862e408b200010da0830e40e82001102b083d043802013903ec8364419421de100e987a640726039707c68007a078f1f59007386f041f820aed01108086431ba02830f4c4038e01c61f590de083f0404b2056301e3816bc3d310867835480e3410cd035781ab81d5201c70c2107ec811643682074107a0839d40b3608dd03b68038a0f6f062103f98094c04ee005f824983fd43b1a020303a187ea40d1703d1034586802053f06210050827441a6a0e990178873c419e20f2907b481ca40d3206b50ce281ba41f620409014f821d413aa05e306cc8000c128219d902a0816040a020c8102f78254e074e09370499817cc052e0ff50ec681b0c12a5029f8d3a867240c260e3506e482ca410f2096f014f80e64080205e68309c04d40c25096f843c825ba122f1f59027740bce065e074107a0832840be202f2835fc796403a502f38610817040a9602f284b7c672403d5041b842e867240835033f861081704361a07510179c208408b20681017941f4e1af2062103e980cfc3bb20dc905fc825bc097e1a010ee080374000a06be820dc21e4083619b9048b8225e046e0378848bc245c112d041b86808280c0836054107c087d7439020c810481800dc0f020d4100bd8017a112f089704d481edc0cee1ca107a080a34154208ab03b9808dc198908ab8455818820ee702370f4281dca0f6f0c210e54875c41662088b02544225e3ed20897011b875e40c4206770e5080e440e4208c107a081304380200c1014682a8402b20785060087e74370a1f4104d481edc11571ff102d882db4056507b784d4833141af21e8505d081eda05af0d0105c08380409b202d681a7c06dc154100eb8075877020307097300f9822d43f6a1fd50e3a821e4103e0b7880f9c07cc0bea0f1d07768060c0a8205010e4083204074e029701a7805ec05ea08aa80c1c3904128200c30001822aa03e71c75043c807cc3e6a1cf501a281fcc0836081f01a78060c0b0e0c9904c0875640b02076907b28129a03e70d0105c0807cc1eba075d0c5a86d74050607db836b8397205071bb903448103c01d21ed906c087f44070202a5014b83502002f001706a0407ce1a020b8100f9837b40bda0b5d00ba80d740f02012106c0868240bae049d036bc7d64111501f380f98207c198901f38fac807ca0c6f18a1031b864d200e70073036b4257e0c42049304af829420aa7055303c080a0c0fb603ba82a9c04840aa60980844bc7574112d09e780c68279a0f9f0dad03e780e9a11b705010499414ee3942063701c840efe31421f4107a0803040e8208c101df4133e17021d0100a98133c1405006b80da82ed40daf0153036b4133e065a1c40844dc0614103909438e80808740e5a037b004b8250c04061f41015b803041182067684a1c13bc3d521bb904a187072012f0d5d02ae83c54012e0767045086c84380200c1010083c8408e7020302394250e0a8e0bc904ea825fc0cee1ca1046083d040182094303a9425fe04ee020304bf4151e0e96085d04ea819dc394208c103a783d0401820541055087d040cca1b9d0101824840ea61cc50d36876a431ca054681bdc0614383907e78d3a82c04342a04c90d1c87d64383a0185044587aa4194a07e70d14837241b5219a904d1800ac34120b6902a0836043fa20e410090800c40eed07e783f380dea0d3f0d010090826041b0205810c20876041eca0d41034f8226a08af0d01014081674333a195d04ae8115a0aa70d8102c083b043b0205528085c6104388a0d810e7080e04088a055283f3c19dc088e1ca101c881c8411820f4102608700401820aa100ac879440f0a1f9d0dc2822843e820d79009b81f4a0aaf0e5d0f548155c0a290907846b8241a0fa706210e1083084067e096f0e0c82fe43b820a010d008001407421d8506ec819340fa507b785c080a043a0207b704f4807a4103a018503a7815041c820859032081f9a0f6f0b810e8081edc02ba1c1d00c281d3c0a820e410c2c821640c820c5506088710404821b5900c0870e41882066283dbc188438420b810481815043cba0e410c2c821640c820941060880cfc12de1c1905fc8770414021a010d6c80014030203a10ec280964070a07b7008580e22067f0621019f8088412421e5903fc8133c0ddd032b833b872840e4200d703f180caa126f034f01194163e0b321bb902c781d7c1801058f82c7863a40d6e0e5d05da87aa433920237028a40cae1e821c010f2882284000e03970e484163e0b1e0ca100a8811d41e8204c10e8882a840f0a18750195824da0b1f058f0003c7084184200d1046881a04140208210e0c81d44000e02210c2e828c41c0a006b0d864001e140a02a102608030409a204a1018b839c43619058f8e10830840b1e0aa1015081d9c1e8200c101f8879641b2204a1041082804350205210003876420b1f093701cb872443ca20f4100448070406570137041f40e5e38420c2101f88796410420a010d40814840442065d071880e5c06561b0c816dc2744095a1b2d0d2e829740a5a02db05e4819dc0e421c0104508025c0edf09d103b786ee40b1e002483b7c27440b1e00250481815041c821859042c81e2c13a206770e5080e440e42025d059683d0409821c0105528789415421e51042081d041d1a0a790e2e830041142076f06a08620411ae) (ReplayFast.packedGroup 6 0x96302cc80a240481000b800586e8416a21cf5004c874d411c6062f023c826a40945000b85c087404001608ed047a87774336a00f5039a83dd40eea033506ee8177433ba09dd01bb871d406ea068784d48241a0d17068b031040dde160203770343803dc0d45068b83368094c04ee0493010181a2a01ef1a750fac803da0d0f08790351c241c06e903778e4e836d41106037706cc823cc0a821e5d0f20826940c8206a30520838340d0e0d81054c80e0411e20e650754819fc3f7218e5000e83b240036045f0ed2419fe3aea067f01ba81e041d02029902d38010c0c7e1c4504b186c2439c2030703808111409160297023d419fe34ea1a6d0129809dc0cfe031f0099835d40c7e05328343c340430820ec1047b80404052e1fed000c873841fda0d408299c2a6411e20ea900ee86c241e1108f78c2083b0411ed037781bb875d40a660135002687e3406ea1eb506ba869b40d0e05c901c68043c0fc201330193414ce0a6608c70479404ce0c4205c901c681f8412f219b106f087b7409821a0100148037a00170b010005862641e3204dd0d8c8241c02650057836b8015a0017000b035f865d419ea0522818fc18843842031f05288266c0a21067f805087c8418020f410e00821040e8207210da081f840762067f00c780c820d7f097303174069e034e06be8005c11e400160cf502694002e0c421c210005865d40e621b310fac81c4c351a197901f7c71d4108e03228389c22440e2603e08005c148c09a70927018e8184e02a6039b82a08235e0a0203a68317c0a3c11d702f50475416ae34da05ab0d36809dc0e850133868082e0402660edd036e83d740eba1add056e83c7438ea0879031740c0e3f7218e506fa418be05ba0185009a87d6411160e5d0ddc818bc07320401000186da43fa21ed90e2a8198a0c5f062f0fdc8246c024e0303014b418be05021cdd031780fec0a82079507c087204190205f303c08235c0736029881fdc74040c82094101fd8049a02670d01014087d640266059d0cce836740c071c750301404ce0266073300c2811e4143a1c750309404ce02661c7502698211c1116000b01f74134e10f20613848e80a3a02670b0d050e804cc08f2078281f7c0c8c051d063385e48672404a60277002f868741e3a01768291c3404170203ed0ef6837b40bda0b5d044e8337433da0975063a807b40a46017703194148e179205230483c7d640e9505238776871d4026a052306dc8048413020d8102c083b043b020f65043c80a5c3eb202810f768222c030a0907024e418ce04ee06330776871d407de06128319c18cc0406074302698347410a6009d01ae87bb40bae18e50fdc86824137e06f880bbc2f241fea1d8d0ce48094c04ee017704ba8017c1dd9017783108708402ee1a21051086ec4313200f5044c815d43092196900d380cbc0bc6074100088347401860f410e00866041c820d910ef0836040a820b7101c08140419020479049980a5c0ff6096906a080aa431aa005101b7405de00be037506ce82c3402ee078f01ad80cbc0e820f4106508069c131e0d1d0061866041c82183906c0815040b020381028083204126603a7014b817d4310206c303cf829b2034f02f500d34017e00be0620806dc1884014209d104cc809d4116a05350fda80664166a0ab507a282ba403520ff10f7887ec40fe200db068e80bd438ea00c30fea866041c820d8102a0839940a020c81014383fd43b1a03a5049980d5a01b700db05e48219c3faa07b706cc8200a10cf1a75033680e9404f6067b01d38062a00df1f5900374036e184206bf02cc8036c3faa07b702df83fd43b1a03a504338101c06ae1c9903c6805ac37721e990fac8244c3782009b03a88039c10420ca107a0801743ca206710023808841c621c1900d54011e0a4218dd02b1405ae184205cd0007805ac368207e1022c83f8410420ca10023805420f6f0b7902198116a01b719c902f38036c16f101a784b981884014201a703db8157a034f01a70310802841d3205ae80e5c072c065d03ef84ba831d43f6a0277031983bb4339205238fac86ee41116049c8319c25fc040607430cdc821dc3dd906bf868082e040c261a75035f837b4113a0975063a87ed412fe0277010181d0c3372009d031987bb20d7f062100508178c13320af10638811c40e8a0415013a806641fe21ef10fd881fc40d7e052303aa80fbc009a093302a08250400060393813d808ca07df0c2107fa816fc3b1a03a5043380d6c139a03ef04108328402a208a107a0813043802089103a081a343d720c8d0da081f8405de0393000783b3404450393823c817343722027b065c80e4a07df0fe10fac80fba0a47078d029180a9c08f20b79022d83fd43b1a035701d240a9e384202a701d28763412a6066b00b9837843c621f110193813043a2200c104cb827d4012201d3028880944179a0da10295405ce184207e10d4887d6402e6089f07e04254e12a6001f03f082ae404f61f5900ff4007e38420741000887c44064e0f410e00803043e421de1009880244003e1c9102888094414021c71049080dae3372023284a9c000c3c42094106c0815041cca0501064080a1e050e0b788291c708418420821065086c841e8200c1044881d041e4207e1029180e943b1a0953028880dac0e4506bf861083f640d7e043e800fc7084064e0511054881c8a0d7f1c210610816fc3b1a03a5022c80d6c3682074107a0839d43daa08dd055887b340d7e0a00821fc10fc12a7047902f3c116c16f1029f8001825040a820932821fc7d64087d016b83a0878c41e821d110158827d402d505e382f1825cc053e07f282f1c3fd412e605e281e1c74040786093282f1c1884014207b7074c80bc439e20f29034c83ec4081205e30194815cc07320d9902008000c11720b2904a0867640bce054102c08320412a50613830983a64313204dd00cc82c34339207f28309c25cc0c26098f04cc87ed43faa19c9000f4200e1006000304a08149c0645001f809a821e41006096e84c7c263c003d061383108028405e2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2970de486394154a1f5901654056e1a020b8104e88056c0a820e4103bb820943362056f0eac80cbc125e026283fbc27440fed025b84e88096c11e60541072081e2c0fed025b84e88096c0fef068b05ce4096e13a20883074081e0411e605410720823dc1b0203810732808ac088a1ce10e2281ddc04b608248115c0a04052e1bc902728350438da022a812dc340413a2025b05528756406b6032f03a083d041942079f021286e043d0207f6847bc3b0411ee0297024d4135e13a2085d033b87284072207210c468230411060f410260870043a2200c1055082244126a1e5103a0810f43d720c010450822343e8204d7041280234078e074f02a08390413a2005b03c58123a00b709d1002d8123e06a60b9c802dc3a040f0204d9002d40f1e13a202f50ddc80094078e042501a982e741d020781010dc6e040435035383368080c0926024f01a98123a078f1c21051480144078d04d784e88135c37720336826bc27440e9e054107208135c0f160b9d03368080c053504d784e88135c154a18e50de4839943fda0d810e70861041d820fed03fd80cde05860024826bc27440b921d5903e6866c4145202ef07c887304071a078105ce4066e160209d100cd82744009a1f8d021282094120e06770e5081c8411820f410e0080304112209350f28830043e820203026b868f4066e04f303ac87d24092e02710d46828f41f21065383298095c0f56189d068080a0413a2051700cf813ec13ae05410720836b410660507011e81d9c30c202f50ddc82e740ba60777074081e0409760e6507ca87fb41b021fd10e70867940a0a0fed03b18040439b20d6d054287be20ecf09d106d6820cc0a0e023d0c3081ee43772002502e98109400a20767038f8080c3eb2048683b3c66c40ece071b0e488025e3eb20096838dc79441e8218a1010187d640e3505d3868087404387a030d07428174c00020ec1015283a940f260d810fe88059407020e650f2a81394379206ad018a87be41aca0d6c83d5c740413a20e35028b8067c09f609d702a0839040f560b9d037a830f4084a082506d68141c02c6186083d5c3404170209d103c581ddc1d020781041286c940f5506538f10825041b0205410732814041902065283d5c1eac084909d786228275c1e490037801b809cc01ea0735059a82c040bbd00378d9a809ca0bbf0703013982e04307a0f35019a874d41bba03750e3a868540992062f033b8217439420391039086234026a088307a08130438021d1103c083a04126a1e51021e87ae4180208a104468656400b61bb900da8177c34520dc9001b4177e184202c30046800dc00a21c91072a80fc40bbd005b868080a04093608f70de4813941b0218e50ff280e0400b60d410c4080db4091507038e1082e0413aa02730c1e83cd4066a1d35038182e641b32059907da818bc0cee085d0e5080e440e4208c107a081304380200c105508794417220c010fa08080c073e1d750c7286f241cca1fed06c08738430820ec107f681fec02f60d4100da87ad431aa00bb0028820f439220707018941c0e0e0604c90317819dc10ba072104608700401821b850fa082e840406039f0eba87ee431ca091b0de48347405ea0e6507f287fb4076e0d8102a087384070a1841076083fb40ff6007f003541c0e1b5a189d028b8067c0a820641041980bd437720241003580e140e0602030c9a8080409821c0103c286e1417421f59004941c0e3eb207028367c00f4012d08338419839941eca1fed06c08160439c20ec1079283fb40d9d011f82648047a04e70273017a827aa04e70273044781c2a04e7059904f5420ce1a0208f70de4813941b0206ad01c0820cc0201069b81408740413a219e9060e827a4083a01e9065681e743dd20ee9037486ba415d202e9048c87f74095a0b01034d80c741a3a02f50e3a8030c02a6061d0cc0815041b0201d9012f833a413aa0783042e81d3a0d37069b030e809cc0b6e095b0674827540f0505b785cc8241a04e7085d013980f4e19d2069f84ea80e7a04e718e5012f86f2412721fd107ca40e7e34da06770e50823041e8200c1044887d0404060a510c28803fa0acf094f046041e0e099205aa84adc7ee412b5069b8d3a868e40d361f5903c141a6e1a02085d034d8132435ea1ca10c46823041e821d110060804d4154209350e92822343e820567067480e7c04e61bc9027281ab40d3e18410018836043fa2012101c087b04007204d50f6c83a040f0203d30ff2873040732059902db83504310209e5038281e343d0202ef016b827fc11d1069f8680804043fca1f5907408222c0b1e069f02ab409ce1a020e6507ca83f941eca1fed0139836043fa2054102c087384073205990c208679413020fed074081e041a8209830357873643d0209e481cfc68a41b920fdd03ee813a411d2002b02a083904134a064101cf839941eca0d8102c08610408a5039f8de4838440d5a039f02cc87d64007d021b8f4080b5a073f062101cf871040482021b0dee80a2414321f59019286b6434020acd04b3409ce17020e6507f283d941b02054102c0838e40c82039f04c0809cc0481011f85c08740411d6032d0e9682f741a5a195d008f80a4e003a031d0e8e40fbe3d820d810c2080e9a11d700a1034382664082a1fb500cc80714166a1ec50762823ac07de1fd504d48207e13aa00da8343c18bc1d320c750d9a81a64138f04d30475c23ac0e1509278e6287d641241062f830183cd4358a0175018c834640c5e0927018e8054c0a82050107f283204138d062f8317818d438ea070a8317c27540c5d0603868080a0403e6059d0cce822640e3203dd0dba82c643e32060303438367203e7000b071a8751413aa1a2906e4807cc103e005704b180a4c03050963843c865e200af087901ba407ce1a020b8101f6865d433da097500f94207e103e1899078c8026403ce1c75002b4207e006e01830cbc871d4103d0037868082e043a0208ed047a877740bba09dd01ba87ad41aea08830e3a800dc0f02002b0dc082c141c0205410080826940c82) (ReplayFast.packedGroup 6 0x3cf04d48270a079f03cf031a4270e13aa028f04e1819dc036e1e50844bc1884384208970eaa81cc4366201690cc281c6416620b510f348042c09921979010982754051e085d07e6819dc12061ca101c8826a40a820f41026080d0c3ca2068d0f5c829e434da066d0e9e871a408920e690105819a40fb2056a844bc115c01420c21044b86ed4378a05a10cd0875c4099209a904e58167c386909cb84ea80a3c10ba09370481866e40a821b0d0320821041e8218a104e54225e0c421c2100858225c0aa603710d1082884069f09a903a3866e4006e04c483a3c1d1c0442034f033b4154e07d6045b050e4084e190a1af5014740fae13521f5901f582de404f6003681f5c116c07d606770e50823041e8200c1055087d040406046e844bc028419aa1ba1051a8132413aa028f042e8225a02171a7501e74167e0142059f053a86c6416321aa10d0a80f3e03d6085d0d7a80f3c046e010b04814167e05021d0102cf834f40a7a1ba905d4806843d420ea101094167e0b3e05ff840d817fa0b3f04570d0a807ac10ba059f011b82d6202170541072087d8400aa064100858154a0b3f0ca5020dc32e40835021380d481f9a071706f5061e861a205370c3d014d4166e05c604c702cd83d0402b203010c6887064327a038a826dc708409b6021301f88166c0b3e0f41050082a84017d04db8e1080b8c098e059b07a082a84124200bf026d4131e004204c700ac813441e8204c10650829c4000d02e38f9080b8c0b3d04cf8d14837240e1e04cf0536426be1842039103908130438021c5d0450826bc1041097f82cf828020a370d9903f34133e17021d0101e180cb43a5a18f5075a81ad4156a02b50e5a813241266054103208133c1c3a09d5028d825fc12de0bc901494133e38ea19c901c44146e13aa096f014983fd4073e0c9c84b7c061417d903c38499815041c821e390c2c824f410b21f61032082504024a00c301e1813c4138a04c901cb40f0e01420c21026480f0c072e0cd50da8822a437420b5104b7827540a36016702674146e1792030f028d81f3212df096f051a40f0e01421bc50eb882cc4105e084107a08628413961c3504b7c672412de087901e78217400b2035902b080f0c310207d90011832540d2d09cb84ea8080c13960bc90ebc80614099d039785c087404072e0559035c801641a720c3906088060400021ad904b0862e40c76057f031087084104e004b01b8806fa104f06210e10875540e621b31000b8275406860bc903c38133a00971c21002580f3c3faa00d703f182804383208268025c188401420c2104ea8012c15e20745013d8133c0c720bc902df86f7401a6082103a883f841ec202bf03da415fe0c4200a10178833c41ed2072902b1815fc0ded063787fa80ca20c7706210050818ec05e20cf107b481ca4049206890208809640ac6057f0d86418ee0c7603cf0cbc87f540aea1c21031b825bc027a040f02238039c0432068f0500418de3842041b033b804f43942040f022383d0404320a01055081a3a0c7706210e10827540c760637029d8020c0cee074702a781cc43662012903b58103c01ce0bc90147808641015008383108028418e204710f4c81d44081e068902088086404b203a1004186c320a9f0677010181cca072f0b8102b080f0c027207d907fc87184192a018107dc86424072e02a90094809243d32054f04ea81454030a006b07fa805dc073e084882a7c04f412de085d034b8106a072f0621005080e5c10ba029703a38111439c21c4502a7873c419e2072902c94153e0a9e09d5006d804bc092d054f8310834043842096f0cbc87f5401ae07e30500802fc0a4202210e6287fe4131206ef02a48153a072f0621005081a5c072e05cb063881d1404ea05350f78815ec079e1fd482bdc708413aa027b05bc8133c0c720bc90ec680e14074a057b050081a9c0a420aa107a081caa0af70c210db883c84098200c10f1e86c840af608dc8353c7084140205210395808841e821cc5044881a9a072f06210e108028439e20cf107b481ca4181201f103938167c1e820a01014682a840a4200bf00e782db4172209d501c58130402a2039682e5c172c11ed03cf820d825ba11ef08f7006b81f8c079e00178cbc8258c3392041b00f540f3e0c420d010e1080a04140200bb0290811e404421cc50ffc826240dde04d902a482864020218410e22828741b021ce101e780e04088a0016847bc1884037e1c2082e5c18843842012f024b806fe34420a2103f1808820d2f0b810e8080d641c7a098d066c818f41e0208f10078836043fa21841012680e9c0d2d049784ea8012e065601068097c1884384207310d98827540fc603430d3681124109a09890ce0873140441034383b5819dc0686097882e1c0e7c0f0500d38e1086c8401a600c10e0c8170a04b7069b040e40e0e030a05de8141c2e0405060689032a835041032038301c04108e3ca2013107a087004314203e104afc080c12bd0007800387242062f00c90fa48208414021c19018b40cee031a0051019d825e20fef014f03994135e13a203e503298066e033604d703fb80bd4084609d10479815041c82078b012d4108e13a2085d033b87284072207210c46823cc1e8204c10e00874440a8209350f28810f41d1a1eb9060082284111a0e4103c582e74073e0aa50c7286f241cca1fed06c08738430820ec107f6805ec0a5e0425001280144392202c3021141fde384209d103fb8217435ea06770e5081c841182088307a08700401820aa10448830043e82012f0cac87d6406560025002582e7404061a8d04908770438e20b89024b404be13a20e8105ce8080c073e0aa50c7286f241cca1fed06c08738430820ec107f6814bc004a1f59005d414be377207fa83fbc1fdc0a5e1f690097800ce0c421f590ce081ccc006601bf007d8080c0b9507f783fb822dc11060781047b80a5c1b02049b01c0808aa0fef09d1012dc241c173904d784e88789409ae025b017a8274411061bb9001281fdc1d02078100ad86104388a0d810e7083994088a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52f0341c69d408ad052f814b80e9c0a5e0d410341828720bbf05df0483819dc394208c107a08030415421f41010187d6408dd0457846d8115a0bbf06bb02ef821e411260a1c82efc177c143a0135049b86ee40dae05148039c3404050209d102ce8667436ea195d052e8132400e60d9d0e3a8079a00e71d9d00c2801cc11d609d501cf82174183206ed0fdc83f94005e054100a9401ce1f6a007302134236e0f4608db05f6806140e0603ef81f780a4a11b708db02b3875e4138f018504e341aee1a3a02f5035d8054a11b7033502b341e8e3a6a1cb503d180bd411b507a383d1839040a820501064080e9c052e016700774115e13aa06b7868080a0407fe059d0cce86dd432ba0b190f8c81adc08ae047904d4813240c9e00b30c4e801341c3201470ece806140c5d00b38d0a810cc00061d9d0f108061411d60d81042e839940dd9064f8061866041b020e65032787674030a08eb042e81bb20c9f042700c28767208af045700618660413520d8107328193c04ca19b9042e81fda07ff03ff0e9a872d401521bb9005980e9c0a020541072081e8e018608db844980de2016708f3022d80de207ff03ff00598236c056a04a90ddc81e8c11e70d1d0061839040a82031b828083204052e031a846dc236c13520bed00c281c0a11b70b0102648236c1a3a02f50061839040a820c81047980a5c030a0903028a4236e08b6028f046d81454377203ea846dc36640b32000300a3825040a8208db068a402ce08f200b3017a8075c1126077e8059c0e9c3082050106c08150432c21ec1072082504016619b900c282c043af2084705f68030a108f0bed00018203c009a04c9068a8051c0e6500b380a980a4c0166067b00938211c00061f59030580dac3f1a004d04d4875e40992008704bd819dc028e024f07d480e3430d1029385c087404065a1d2d01494054e063a015281ffc2e043a0208f50cda8177413ba01b50ddc80ffc393a066281ffc26a43c3a0185038187872028f0147033b874f43942039103908623411820f410260870043a2200c105508224402b21e510f5c830043f3a08a1044687d0407fe0d7904e9c080c13a6031700688081a13a7062105e886ac413a50207810386a3207ff00510e10819dc3a7a1ca101c881c84311a0f410260870043a221e510f5c83004111a1c910cd88023407fe08ce84d3c72840e4208c107a08700401820aa10448830043e820493010186ac4134e00fe80a3c1884384206770fe687284072207210c46823041e8204c10e0087444018208910686879443a4a1a5103a0810f43d720785025e83004370a08a10446862f43e82014705e88063435621a01045e828040b22024f04028188c392204f307b8802f41da202328311c308401a200c90d188188c10421f3d03e64051e0c421c210610827440a220979056686804099a07f900a38034401921f4904108280404e2029100468082c14520f3d044283d840e7a00dd009b8270203770063044986f92028f04f300a340d8e071a19b1019d413ce38420c21033b872840722072107a081304380208910f2881d043d720c0104508724409e61fc9041080d8c1401092780468206a0ebf075f0450408ce18420821042881e440f99081b80c6828a4119d00ef868080a0439020fe50640803ba03cf0879022b4005e1a02028104e880cf40f121b890d9e813740eea0d2d005681474323a0017042e8079c0cee1ca1046083d0401820aa10fa08206c33920ff5058680e7c0831081b840d808cc1a3a0d99009a82c34073e0203048e8106431ca1fb90e208249c037501e7871a8079c13aa0dc90d14871d41c5a1e2d0ce480d7a002f0017020d8132410360392820dc3ed4313a081b020d4005e002e04c90ce483fd4161a05ab020c4005e339201e68119c106c1732059907da8000c3c420d8101c0808ca08371a150264826a4083605ff0ddc874640726085d000b827541b921a2900f3838b43c5a035f843c80d7c1ad90393830182472002f1f5901954106e05ea015302a0872040467091d01198180a089f0d8102c083b043b020f650115408de1a020b8106f6817b4167a0eec84abc061405b9066381d3865b400621fd1001c87b6438aa1bd90331427be05de09ee8309c184c12ad039b806180e6c1c81095784ab80e9a08cf087905ce403ae0242098106c08160430820ec10ec080a5c02f5025782a08250404ad089781d386104388a0d810e7083994088a0297037640dae02a6012a8407c68540bfd07978c2081404388a079706c08150439c20c4504a081114101d0233842e82a72001706210e1081cc436621a8c80d1c068c0a2105ff82ff811e400160433068c81fbc046504338264810cc0d3205ef01194280e10f208748219c10cc3e3201670119410ce08660b19024f808ca062f1c21061080c5c392104338580834040502043302ce866743b3a018504758280c10ba054107f281bb2086706210e10810cc06e21a21051080dac0e8d043382198225c3d0904338119866e408660733033b872841e820aa100754225e030a02328465c19b411960a508005c34040502033d074c81e243712031900cc8132410f201e7048e8206c00160a03042e8150439020a9c82ffc17fc112e069900f5c116c16b101b78fac8270e0fee06770e50823041e8200c1055087d04040600ea82b3c7d64020d00d7849a87944087a0c0104508223405850107808381f8c01ae00bb02b3819da112f089704e18115c38420c2104d4806dc0c6206c500e280b14102a063500f5819dc072204c105c88119a0f47045b0ebc406de036e07a3042e808dc098901b780db87f5403d6085d0227406de036e0ca5049b866e408360cb9000b4106e1116013d020d807aa138706210e108132413aa09c301b886884144208990eb886e84069d09c384d48115c13860393014782174046e1d7901e7806de02ce093681e7c19dc39420721046083d04380200c10550830043e821e85010181454126e19b9005d4270e038a02c5040a8270a112f1f69044b86b14038a0d190162820540992) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bbd0e56836f413da04ad030e8672410f2025b844d8096a08ef04d7023b81c3c033200168387c1884014209d103878266418e20471055a83d143faa19c901bd811e400dd070f84e881c3c07ba0a5d04b7c01cc33920d9c8387c194c1286095705e481c3c194a096e8387c67241e1a04cb041580dd41dda04c90319838d43bb20dc90387829b401460a1d00c280ccc018e0607031087d64004e19c1036f820dc01f5060785fc8181a018f05c10408821041e821ca1006383f8408fe05e9024140cce0ea20eb10199811fc0bd2009f0241c028418421d010e508328409060321041080e143f8a18b90009411fe08fe009f87a0821043eb20122823fc18843142047f004f8130a0147059902f98000a0c0f0bbd0f568181c014500c7805080c84018e1fe10408806bc3e5100138009815041282087301df4004e1a02050100098051a128709d105ee8250c0a590653823c8009a08cf09d102334135e13a20e99034c81ad4338a06bb843a8085e3392087901bd419be0cde0479058886c440c4200a104e88085c1a6a0e99017883ca4096a0c750d9a81a640d6a19c5037483a8406f60ff505e483c34065204c904ea815cc034e0b2903adc34740f2d0217840f8085a028f02810e4083204052e014700404085e3eb2021683cbc0bd40d8600c2823bc2e043b7a08b503a5419be13a2066f074c812d418ea1b35034c81ad4338a06e90750811dc099209d5000782f2406f604d3826982d6208ef19b9023b419be0c4200a10337831c408e2006e840fc68540992081e812bc0ef412ae03a702808095c0f2d04c38310862840986075a81fdc0fec0a3505c3843c83bb212170eed0e3a8242a07f70f0d0039408ae00e6052e801bc2e043b7a011786de81d2a0be7094102f986762028f070906b640efe1c8206410061818e2015700ab02de41d2e1a0209d1076e81b743cea0cb50c5a86974016a1f3503a582f243b1a19c907fa86c741e3a1cdd026482754065e03bf0f888030412bf009104af41d2e16021f5903a54151e0992090683a5c0dec10f20f1d026481d2a0a370f0d02974250e1c3a19c9029741f9e13a204ad0d96814b412ad010784e8832f4023a0b7500834222e37721f590445863a206f702810e808274412ae09a10dd482ea4337a01a104de87a8403da0ea10350806a435421b2d04d48132406f607e7068e871d412861a1c83f3c70740fce0d9902cc8146c343a1f5902a341f9e0fce0e350026804d41b521a1d00a381e0c3b521fb9008b41f9e0fce09438fac8250a0fcf07e70d0e4255e13a2095701a7862d402ea1f45001b8331206071ca1046083d04018208910fa08257a069f09d101a787cd439ea07a3046240d3e13a2034f005a833d4384a00370ebc40d3e099201eb80f582c041a020b8104e880d3c3cea01bd07ae81d743d7a0ebd065a812d4116a1a5d035e80c0c026a01b7078e40c0e06060f1d0e3a80b743a02022b02a082164134a064104a08049c00060ae101fd8090400021f59044581f1c15120bd9072e40c0e13aa02dd011581504373a030302e187372069f09d101a781aec018a1cbd0ce2832f41e8a04d70329827440c06019b04ea8372434520b9d0412803ac0849060384e880f9209af0e35026b41aee1a020b81035d865d41bda089d0cf6831d43f6a1eed0301838d41a3a0d990d5e82af410ee087f00f9819dc39421f8d0026804d41e8202bd01ae83bb41122074101c68172434da097903e6868c409e506038301808dc0242044f04c04180e13aa1a1503018217407e6039f004e408ae39020fe50640808aa07e71fb90c7281be407e61bc8835dc188401420037008381aec0bbe1cf1040783664126d080f8407838d401de0135043a403be34ea1f8d0026803bc031605410285839040c8209410093804ac048200cf04d54177e16f205de8077c140401dd00cf85c08033c3a0105df8f428177a020f07350d9a82cd40a5d034f83108708413a207a101b880d3a03d707b9017a82c7413a21bb900f58041c32ea0cb5039a8031408b61e8480f5c1884384209d103d080dc43cea034f8d108288412ea034f06124041e13a20107025a831d4366a01eb0ce2403be1fca0c8100774041e13a20107045a87ed4166a05e707a24041e170209d100838337433da1cbd024e87bb410ee1a15034381a7c0dad010784e88041c110607db0d2e4220e13a2052f026b832f4173a03e504418372434520781074082094043604248083c69d43eb2010681ffc0e7c0b5504d784e8814bc197a04d68083c2744020e09d5072e80ffc0049095784e8866e412ae1cbd00c287bb212af1a1505808274412ae07ef0fa241b0e1c82183902f9c15040b020c8102f980a5c0d85095784e88255c02ce08c484abc274412ae05ef0ce24255e0c421c2104ab8270c06e21a210510875c40e8d09c384e88270c04f60f4484e1c27441386049f0e124270e13a209c303c380312138709d10297832f4099209c305ce83294026a081701f782744173a07bb03c5866041c820d8102a080e040a020c81014b81fec05b60033001241eee0f7609d10223825bc004a01fb04bb8089a12df1f69001940fbe13a21bb9001280cac006508178310827441c6a18d904ea8372434520b9d04128109401d61bb9001281f8c09de05c10ce0800cc044206770ffc80e440dde04c1026682e44150100eb85c0824cc01d60541072081e2c102d07bb842e81eea12af09d104ab869720ca709d1032980f920a5f052f01f7825bc05261ec10320836040a821841076083f9401df0297007786f24163a073700b68064a07df096f01f7414be0a5e0683002b80e0c3c39052f82648177c337201850297838d4190a1a1504ea83724345208fb02ff817d4053e04ce82ffc71d40bfe00030f108250435c20d8102a08738402420501037080c8c0eee08070c34414be0a5e1c75046d828720a5f052f06528236c143a0135043c8203c051e085d02c74236e34ea08db035b414be1b32059900018788436d209410d70836043fa205410e7080484070204d50280832040dc2) (ReplayFast.packedGroup 6 0xff50ec6866041c820d8102a080e0419020933014b8350431aa040b01c580abc06e204c901b140abe09920621005080abc18e207450f4c80e940c5607548205c15d41055036381c580abc30921969015482aa406c609688157c26ac0a8d082f8fac820bc108202af02054150e13a20543009b8035e13a2094301bd82f243392025d059683094018a1f45065e82a943c4a04c9065c8035c393201ca82a1c740413a2021d00d087a840d42082b0d96404de095a04478ce48096a039709d104a180dec179219c9012e82cb4184a00c50fa2832f4154a1e2502648072c3452042504998150430b2085902234250e31ea0eb50d5a8250a088f09d101bd86724165a0c25006287d143c4a04c9065c83044088e06770fe68728407220721046083d0409821c01006082a8400ba01590f28821040f0a1c5d060087e74370a08a10fa0804dc3eb2033f03e94111e0fbe068903ec8103c08220219012c8188438421f590de08111c056e0543042082fe438320f410d00828040382062d013e81cba039701cb042e819dc3f9a1ca1039083d043802005d00ac87944087a0c010fce8228406560d7903b781cf4107a04bf0068826ba01af1c21061082744104a0dc902e4866c401ae0025018d815043cba1859042c8304401be032f01ad81d041bc20f4102608074c10520ca10014804e40f3e0425017781a241f22041107e4809641402054b05268208201bf062104e8821740cee1ca1046083d040182093503a087d0401be07cd0d0081ea414520a19021281f64081e02830d1c86f6201af02f3033b872840e42188d07a0870043a2200d683efc27440cde00248415c20ac3392096f03ef80dec156a006e84b7c266412dd082b8d0e8387406ea0d9d0fea83c741dda03fb01bd813241792082b0ec68132c13c61c9906e481724336200f3068e80bd4018601770720819dc0a821ca1049983d040e8206468079c188438420c2100d3819dc3942039103908623411820f410260870043a2200c1049a879440e82043d053c878f4180208a1044687d0401be064703e6868040f1a045901958724405de0821011883e440ea20f6101288193438fa00f284f1c29b43f1a079700518278c034e06770e5080e440e42188d07a08130438021d1100ac87944087a1eb9060087e741142088d0195804f41af21bb9018d81b0c0be605410f1c86164127a08590fb081904024a031684f1c68a413c6013d033781d7c07b509e38ddc80c6c0d8605f302a0878e430b2093d042c87d840c82012504f140f6e027a066f033b8728407220f4102608210438ba033e802bc11e400ae03db02e18136c0676081b0233825bc07f6052f04a182f2433920ff50415876340996039b026480e9c30820031028080ee41b021fd102a08160413b200f90cb087b040da21ed905b48390430b209410edc8000c0c660e350d148372414da09e3048b804f213c71bb904f1418ce0c6606770e5080e440e42188d046083d0409821c010e8880304112201590f2881d04087a1eb9060087e741142088d0fa080cac027a0d790ddc80c5c393205c900ed875a40f9a004d03d48268a062f1c210046829b43f1a09e3051480c5c01a2061684f1c17d4072f1f5901cb4206e10f21fd4819dc21e40c3907df85c0876f41e3a19c901bd40cae38420c21019581cf4107a09af006881a0411a2082103ef82802135f1c210610872443cb203f10500820840eda09ae826dc21e43439096f863e80f7408fa096e8037c6fb41285034f835d82ba4073d06bb83108028413a204c90d7a83f343f9a056704cc82bc418e2047103a2822d43f6a0b35055a83d1403520ff10f7881aec34da034f01d2801bc09b6033a8315c0144031a09e7073a878f430fa0f4102608030411221e51043e801f412f21c9103158206a06771c21019d8280411a2052105588278c070e09e7073a878f430fa0f41026080304126a1e51021e821f402a2007d01618249a070f0c2101c38208407e2005281c3c328402a2038707a0813041542068d05c886e440ee20a81032e820f4044109e3822c8278c3daa07c3045240cee3842000d0cc8870643cb2033b02578166c00a71c910f2883d0405620d910dc88014a0b370c2103408166c104104af8257802ac03dd059b8650805441e8204c1002e805643a4a068d03c282824372205c903388166c17e20e710c2e81cf4074104db8f9086dc41e420f4102608030410821c5d0d9080cfe3eb2033e81a7c7634006d06bb82df800de138e0b7882f7c1884014209d1074c80bc439e20cf1025a831d4366a0699035a867140dd20ea102f781324006e09d5035d400de006e034f05e4867241fea1d8d043a80ca4189204db00e781c9c01a2068102cdc166c0ac6083d07c686344048e0f508393c70840e4e0f410f28825fc392107278f90836440e4e086101f8820f4098d084b82e48212a039f0c21046881484156201cf06c882e443f7a0f410260874443ca2015107de8724403ee03b2801bc11e410f203a7043a814040a820e410061800dc17920ff50ec680ca4189204db826d81cf4107a02e3046882ac410c20511017b8364205c71c210171825fe3cb203f104bf40b8e384218d1017181344140204c10cc88363414a10037844982d620cdf062104e8819bc31b20d5d0468800dc1a6a0e99025a831d4366a0699035a867140dd20ea102f78135c342a075b023c8003c179204d283adc0d3c17920ff500d381d6c0a6d0037801b8036e342a00da801bc0a0413a20037000b811dc055a1bbd04f6812b40ca60bc90ce4808ec04ee005f030e4194e0ca6025a823bc274408ee01c301ee8657414ba007301fd818ca03870b8104e88070c0f7a1cbd0d0a8148a0387065304e88685403861a7504a18255c179219c9012e82cb4154a01cb0f124070e13a201c30296838740a5e05ab03458112a038709d104ab82f240c66027705ce8080c0385047781408740413a20d3d039686cb40ca6037b0786818ca0cdf02810e80827440cde0477069e814f4043a072d0d968085c3439047781408274408ee)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x621001b8305406e200f5044c875c4022e085d0309807ac1f6a0f0d01bd811e4313a0257043c80e9c0f9e184902ba802bc32d202b304b4865f43bc206f500c68068a03d704c902978085c0ae906138cdc800f40c26052f02ba8672410f201ea8309c3ed41e1a01eb0c4e8184a006f00a1001b86f1416620b19022b8085c386904578d3a8097c1e1a0456801bc00dc0e6a0b350dba8041c13aa022a8083c0dd433920106801bc1884384200370eaa81cc436620719008b823bc32f219c904b180dea11df09d504778224412f20bc901bd811e400150037801b8266407f604c904b7400de006e032a8211c108c39210037801b8146c0d9e082b8d7a820aa0d9f06cf0297400de0c4200a1057881d143de207f1001b836640b320fb500018250435ea054104158140434ea09d501d38255c1792068a801bc00dc17920f0d07fa87634339205bf020f80e9413aa04c90d7a80d3c3ed21bb904d581a2c08f20353035480e340b92058284d5c01343f1a075504d581aa41452034702e740cae0992032b03c18096a022f0b8104e88045c088e197503de825d418ea1cbd04f6807b43dda0185006d8047c1f6a090b004b8241a01b719c9006d83bb2088f09d1022381ca40d3206b50ce281ba414070a0307868672404be08748501c0dec342a04c902978280a088f028104e88111c055a1bbd0f7483ba4095a089b040e81a6c3392061d006dc13240f05069b834d81324342a00db03c18321400ad044784e88111c365a0c250062829740fbe1a1504e8813240a5e032b05ce838d4190a00570ddc8035a088f04470c7a83ad432ba1bed04a1c132412850447831087084088e07310d9881c643d421a150264822cc0f0e01f30f42422ce179219c904594111e12e604c90d0a8111c01b5025f8264814ba065704c901954045e17021dbd025a8045a0f0709d501954250e1286051b02974111e342a052f012dc32141055032b8d0a8036e01b602810e808274412de0ca5019580ab4183a041d04f6812b404b6005702238187204b7025b01d3861040f060d81044d8097a04b70783012d83fd419d1032b84e880cac397a052d0337c14bc0cdd032b85c080cac0f7a05228195c14bc1286066e84b7c274407ba0a5d04ae814bc12dd025f840e833a403b2025e8415c015c1055066f84e88329400ae037b041582e74026a025d05968150c154a1e250ddc800940cde06770e5081c841e821c010f28810f4180208a101954250e37da09428297c274434ea09d50375863d40d6a195d029680ad437da052f05e4876341fea092d064e81e0c060606768375c028413a206eb053a875c416321aa10e128236c1792082e8375c1884014209d1037580bc439e20f2907b486cd40d3219c5075080f0c138e0bc90ec683fd41892032902b982ca43f1a04b7023c81e5c034d04b7825b8061c37720c590499815041c8200c302f140f0e35ea03c302f78271c17921d8d07fa831241096032884e3c271c16b105ef859487e340bde1bb90051831243b1a037b01d3814040a820e4104a08030c000604328051c19b4014603a70c20800c40a020d810fe88150413b200f90cb087b040da21ed9072086164128200c300018061c072e0c5880c3c0634145201868051c0dec0146063681e1c11e406f60bc90ec683fd4189203290051c70841842084b059487e34014603c300c6828a4041605e10f5c801f41e8204c10060822440e821b7100a8861f412f207cd0cc8825f41fc20a010e1681db4104103c3862c817bc377203c282f7c17bc0491084b8e10830841096038d02e4824d40052067d07a08130401821f210650836341bc20e7d04bc81f341562045900be82804104203f50f0241bae13a206eb0d9683094197a0a5d02a3821740cee1ca101c881c84311a08c107a08130438021d11006082a84112201590f2887ae418021f9d0450822343e820203046541a2e0d16040a8465c2e0413a208cb0f128040c3932029b05e4869b43a7a07e7055280e9c0d7618410018814040772056706c087f440a82058101f2835e434aa0b690720876e413a61d690212801340d1205d7015186564371a1e7d0d46806043982077a8081c2744104a1f8d00818159c084a0d7904e9874f4134d010384e881aec073e1bb9034480f94154a01030499863940fce05410cb680e9c30b208590c208360407020a9d01ac8122c182202e502078225c043219b90ee041bae194a06210e1081bac34420a210dd8803d4113201a10ff881d1c098a09c705e483fd43b1a01770c2487f340cee073d0e50862341e821d11002e80564126a074104468162c3932067100bc4162e1552058b04f981e3405dd06eb81408740404560d3d0efc837e40dd61c1d01bd80e9c30820d810d2a8090c07fe1da88115c08ac0dd70547037580e7c394208c107a080304052e00628205c1884014209d1020582bc418e2074507a287bc40fe205bf040f87634074a034f0fb480c6c0a820941000180d4c0d52038d02e4828243a4a0e7d07a08030410520e75033e8279c13dd03538e4c80d4c0d3e07550f1e869f430fa018d0514813043a2200c1043e829f400fa008d0e348082a06a7078d01e1c7d640785034f81a787a620817054703758728411820f41006082a8411221f41020587634073e035300dd41bae0cee0546834fc188401420c7103a280e9413ce075484f9c0e3413e5068b8e80827440d16072d00d087a840d4201a90d968687406f60ff50ed481a7c0a8d068b84e8823cc31ea0eb50d5a82ad40a5a0e1d029783fd43b1a04c904ea83274125a039f0345423ce13a2037b05e4823cc1e6a00f5039a82cd4197a037507fa827540a8e039f0eba423ce0c421c2104e8823cc3aaa07310d9881084018a06eb0cbc81e5c1a520c3d01a1423ce38420c2104e8823cc199206310d62807143e8a063503cb83fd43b1a05290c94824a4187a04230273423ce13a208f3061283d14173a09d50205c151c073e067700818728411820f41006080a5e154208910fa080d4a0d7709d1035d8009211e7062103cb8030c11e6) (ReplayFast.packedGroup 6 0x9d102fc81df43a0206ab01c4866e41512069300d982c041afa1b7d027e81bec078a1cfc837dc34040df60cfd0491863f416fa037d047e8372407cd0857842b8208c0a1e006700d981b8a0a1f09d1045b823fc0a1e092b0027815840272077d009f81b240f020ac90fe8835243a02043b0373404fe3a02013f03d9801ea08771d01021d86914027e06c903c083e040a820067009d86d6439f9043b8e8082744000207b3036481e0415920f810fe8815041a921d0503be810ea0a1f1d01048483a0402420ac907c0826041b021fd102a0816041a0a1a85072c835243ec21d050320876040ac2013900338143c337208bb048f800040f6619090487422ee3a0207a90d128000438c2190901c480e141175090f83648262403121f090f44422ee050204fd0c7e833f4117602810712803940fb20b7d048741ece1a021d0103d983a0402420ac907c0826041b021fd102a08160430820539007480b240eca193902bc878841a92050500788641412720905075c879043a0a1d8100808000413a2077d047341ece1a020b810e808274432820b05008081ecc30820031028081e9c00020d810fe88150438c20761009080594070201d90f6083aa40da21ca5033281e04328a04d901a0833640efa0389009380e14337218fd027e833f41afa1d7d058080a04118600810e32873f402fd013f814087404027e1a25004087c143a0207d70740804841f020d8102a083414350a1f610320815843ac21e4502c48019c115d013f868082e0413a20065009f810bc1b8a01010c208360402421ec103c083a0406821ec901c481df210af08570411c019c1a02082301f481b240f020121056483e041b021fd102a0808943c420d490f2087d843a0a0561028780f7c17021d010d2280d84027608a281efc74040002190904c480f7c0855085784e88215c0f020121056483e0413020d810fe8815040b021841016483414350a0e390760878841a920505007886414120a1cc9075c87d843a0a06410ec0815840272087b03be8143c34520dc901eb8740413120389009d8758439fa0d01014080f14031218c5005b80a240de6010103398742432820589004083714354a0ce507be421ee3afa09d1043d87094118a0c25006287d141e8a0b010fac8708401421d0104e88050c0ead087b8287866e416020d7d067e813f431fa00a10e80821ec321200010c5c81cfc30e2079a80a1c2744384a08c50fa283d141602014303f086d0403620402842bc730409b20b3903108028410ae084f06e48217c10c605bb04374213e068a0ca90354816ee3eb200b702dd8213c1602079b820181e6a016f0dc9047e400ae34520dc907be800ac11f907ff8e1081d441f8208410c6083d0409821f2103d88280407ea0f608201c1ea4026a0403007e81ffc07321d990fbe82e043a0200b7068080a0413a207cb0307801da0fff1f7d03ff8183e00ce00a10610835640c1e1b7c83ffc2e043a0209d103ff8019c01420c21039d87f1410ca0c210ff081a4410421c610680874041efa1b7d058283a0402420d810d0481a54350a1e210000832240a120685040c8359416a9006784e881df201371b0501be40f9e07ce1bc107e08026c00ce00a1061086d040fc2095106a88087c08d501b381be8756436f902ab8ddc82df2075f027d0f9240eae0792037c810fc3f8406f9037f83108028406fe0c0900f883ec40812021e81bfc02841842037f01d580ebc0c421c21051086ec43ae21ff102d880aac043e01b281d5c1884384200a106108168407560a210dd887fc40b6202ab015d8087a06ff0621005083fc43de21fb103f880dfa043f1d7d01bfc1884384200a1061080dfc1afa021e83d1c27440f460e99025a831d4365219c5037483a84140507a38e10827440f4619750210832d41e3200c5077487a84140507a38e108308413a207a3079a833240c621ac50c5a805d4063201c5068c86ad43e8a02c50d74820540d420ca5010b818d411ae04c90275819dc0fe508d7868e80bd401860e4104d48150411ae08f28275c72841e821e5104ea826a409d507f383f982f2411260cc483f9c1fcc33920ff50ec6818d43252092904ea826a4084507a383d182f2407a61899000b40f4e170209d101e9879d43b7a08b50d2e802d41b7a1f3503a5867241fea1d8d078e87374363a09d504a740f4e13a203d304ba87ed4397a0cf50e7a867241fea1d8d0776802740e3a09d505808045c129f067704608253c06cd03d381e981fb4128503d384e880f4c14ba095d023e8280a07a709d101e980c3c13420a03046240c3e13a2030f0e1286cb4184a0f4504e8832940dd6046703dc86ee4022e0025033783c54342a06770297872840722072105ce83d0409821c0105968210438ba08a1019f878920cdf1a150264819ba0dd709d1071a804d4313a0b9d026482c040dd504678d0a81324160209d1029782e7408ce00d68187c0c3c33920b010309868741e1a025e81e9c274433d21ee9057480ba4095a09a9008b867240c3a0ff501e941e8e050209d103d1800dc377a1cad0cf4836f413da0ae90174812b408ae061d04d48045c35ea0135019d8222c0a850037801b834b412850037801b8005e03320099000b400de1a0200370ef687ed439ea045702e180dea006f09d1001b823141e8a0a5d03f38115c08cd0037801b80c3c05020a03069e8268406f60457026d400de116a00b50f9a81d2c006e09a90d3a820aa006f0037078e40c3e03520a0283d1c27443cea09750c4c830943dd201a10501c26a40c25003784e88115c116a1fb500cc82ad41e8a0ae900d4800da128709a904a1400de13520036800bc2c04002d0457858082744002e01b70cf4802d419ea0456800bc6c64002d0457858c86a8408ae1c2484a1c27440afa0bdd029686fb40c2706130c7a83ad40d6a0ab50cae80ad4396a09428309c18840c260d35039481a64138a0a028309c028418420613066a86d4411521ba105a887c64099207a305e4867243b1a030f051a81da413aa07cd03a087c441e8200c10c508257a0c27)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1b7d04c3863643bb20413013383f04108218c107a0813043d1a0f790650813440f620d7904108381402360fe104db868040ffe04df01d74099e01420c2103a883ac410420ca10133822820fa704790399420fe3f9a0d7d0d7e80bf419fa18fd027e82c040cee1ca101c881c8411820f4102608700401820aa1002e805643ca20785060087e74370a08a10fa087d641742083f0fb481f4a107f0b7d041f813ba0fc70857023c826a40fc5012b8d7e81f8a0cf7061b0280819ec0a8209410001804ac036509cf83998273c09c50413822c8104a05cf02e7029f806ca0d67066d0dbe426ce13660b9906cc8000c3c4209410d70836040a821ce10090814040dc21f59067e86bf431fa0b01035981ccc08f205fd00a7867f403fa08ff040381ddc10d60f7d047e80df4364a05fa84d9c26cc34ea0cfd0fac817f433fa18fd058086bf4137607e3827e81cca137704790652813f4026a09bb0155c1884055607e30ce0803ec11be04cd0377426ee342a0856841fc20fc16f909b384d9826ea00570d0104fe800aa136706210e10826cc032e09d500fe4065e01420c2100cb863f403fa07eb058081b1c06ff06210e108132406fe022e81e5c000401021efd04fc80f2a00570efd078040e8e1a0201f5037e820620bf701b302fd4215e10ae03a28133c3d043802084103908099c378103a38fac81324074604fd0ebe835f416020d0105c0800ac011601810cc0810e41c8218390370836043fa2054102c08738402421961003c87b043db20e45028083b6435c2078107408023c1b820cfd00808286439fa003b0fdc80e24388207c702b0815640dfe1c210d7e80bf416fa05c10ce080bac001a00ca8045c022c0a8206410e7e8110a00570b8106e4868a4005608fd07be815041c821f6100c083fe40ac20c39041d87ee439f903a38d7e833f407461d7d0580822da075f0afd01d7422de09fa08b700d9835f436fa18fd01f1422de1a0202810e80822dc11fe081300ab8264c0cf6054107c0872040f020e810582865040f5e01010cc08380402820d810f608710404820c8900008718401c20ae102b0875e402720b79047e83df406fa05c900e3822fc3e0a00808409c34041702081306c080484070201d903c083a0400c2194100c0810e41c8218390fe8815040b021e5507d28140414aa06d90080816241c02030904e4805041afa18fd0140823f406fa05c9038b861940f521cfd00e38020416aa020f023183624331103a38ea283724345203a3027e835f41a020b810e80800ac0a820e410daa87d8400aa094100ab8060435b20f7d0f4083fe411fa02fd07408158402420ac9061c836043fa20001041d8610434121bf904b081efc1f421f5507aa8086407ee030b00808286417d2094705be4215e17021b3907dc8132417021d01042b81ae413720339069c80ae410860781009082b241f0209810022836043fa2054102c087384044a00e9068283b043c420d490c8282414399206410ec087e14000206ab02bb8019a0d57) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xca50264820fa00071afd017e807f401fa0dfd0cfe817f43efa07fd0dfe813f438ea09a90001804ac139e1f59015581cca0257012b01d5838d4056d03ab81d582f24026a067b042b404ae3372012b023c804d410ae097305e480eaa00070d9902cc8000c1282054102808092c07560bc9030d80b9a04971a2906e48186c1efa024b047e425ce190a1a2906e483df411fa0bfd026480bf412e60af501fe8030c38ea02d30cc0810e41c8206e106c087f440a821ce101c081b4416d20501064086b8435fa0cfd0c7e875f41afa01fd04ea873f40fee085d033b80e7c06fa017b0e5081c8408f20f410e0081d4c15420c010359802ec07960b7d04d180e8c0d121dfd054e425ce31fa1d7d0d7e833f41afa097305e4811cc120e07e300fe411ce0cee1ca10390823041e821c01006082a8418021f410239820fa12e70973033b8728411820f41006087d04107e09d5010181d4a12e7097304ea80ade056e01fc81e5c0a043a020ce5024a80f2a139f1f5904e7425ce12e60dfd06be8094a07470d0101d1800ac02010253817e875f40c420253013b826cc0926020303a18026c06fe1b7c84b9c25cc1afa03ab86fe875f4136601fd06ac80eac36fa00e281bfc0f4406fe1a00815bc6bf405fa0d7d015b80bcc08f209168179c215c17920d5901d586df405e618d90eec87d640246084107a08022403820ca106108104c0b82082107f082e840ffe027d0f9882702056f0621061087d64056e07d3042b835640756) (ReplayFast.packedGroup 1 0x678ebe8019c17fa1a1504d48132400060d7d0c7e80bf435fa0cfd027e806da00070d7d0c7e833f40006)))))))

private def bank4 : ReplayFast.Store4 := ReplayFast.fromStore2 bank
private def certifiedSet : List Nat := [0x4002000002000000000002020000040092020000200100020000, 0x4202000002000000000002020000040091020000200100020000, 0x4102000002000000000002020000040091020000200100020000, 0x1000000000000000000000000000000000000000000000000, 0x10000000000000000]
private def outputSlots : List Nat := [287, 977, 51, 2046, 4094]

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem checkOutputs :
    List.map (ReplayFast.get4 (ReplayFast.runProg 8 (ReplayFast.evenMask 8)
      (bank4, ReplayFast.get4 bank4 0) pr).1) outputSlots = certifiedSet := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem certifiedValid {p : Path} {w : List Nat}
    (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w)
    (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56))
    (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    ∀ c ∈ certifiedSet, Valid (CertH5.Sinz.extAssign p w) c := by
  intro c hc
  have hg : ReplayFast.Good4 (CertH5.Sinz.extAssign p w) bank4 :=
    ReplayFast.good4_fromStore2 (Replay.init (bankLink m sz extraU0 extraU1))
  have hs := (ReplayFast.runProg_sound (st := (bank4, ReplayFast.get4 bank4 0))
    8 8 hg (hg 0) pr).1
  rw [← checkOutputs] at hc
  rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
  exact hs i
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 73, 76, 79, 90, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h45, h65, h73, h76, h79, h90, h113, h121, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R2.H1 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| neg 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b36 b38 b39 b45 b56 b60 b84 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 72, 76, 79, 90, 113, 121, 169, 193, 201, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h45, h65, h72, h76, h79, h90, h113, h121, h169, h193, h201, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R3.H1 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 103) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b36 b38 b39 b45 b56 b60 b84 b96 b100 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 45, 65, 72, 76, 79, 90, 113, 121, 169, 193, 200, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 32 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h32, h45, h65, h72, h76, h79, h90, h113, h121, h169, h193, h200, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R3.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (neg 8 ||| pos 16 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 103) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b36 b38 b39 b45 b56 b60 b84 b96 b100 b103


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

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

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R1.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 96) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed33Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed33Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L4Proof : Packed33Bank.R0.H2 := by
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
  have result : Valid (CertH5.Sinz.extAssign p w) (pos 32) :=
    Packed33Bank.Shared0.certifiedValid m sz extraU0 extraU1 _ (by decide +kernel)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L0Proof (Packed33Bank.R3.main Packed33Bank.L1Proof Packed33Bank.L2Proof)) Packed33Bank.L3Proof) Packed33Bank.L4Proof)
