import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  (∀ z ∈ ([(7,true,true),(59,false,true),(59,true,false),(11,false,false),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(7,true,false),(59,false,true),(59,true,false),(11,false,false),(25,false,false),(21,true,false),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087432835))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))))) (.fork (.fork (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 118482109704489460334379140))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 113811198828687))) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561)))))) (.fork (.fork (.fork (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832447049751))) (.fork (leaf 47832446984199) (.fork (leaf 84023517546408279781031942) (leaf 100615985488007)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554)) (.fork (leaf 122713866717087114120544390) (leaf 31337759301653)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 121506840682651) (.fork (leaf 103914386186389) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 125736550106432867944038544)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 97318121824393) (.fork (leaf 128104984289447) (leaf 128104984289445))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460059301) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751766697)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 33538661834773) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 1499191)))) (.fork (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 65424633159703))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 35737953443865) (.fork (leaf 136902151184567) (leaf 136902151184553))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (leaf 35738221977629)))))) (.fork (.fork (.fork (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (leaf 4362592289)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))) (.fork (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729259986953))) (.fork (.fork (leaf 57729259970569) (leaf 57730333810761)) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))))) (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59928551661581) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 121509793849485) (leaf 130306960629901)) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 131405666967751) (.fork (leaf 131405666967695) (leaf 122609439694991))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 123709085573321)))))) (.fork (.fork (.fork (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 123709085524113))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 51132995625029) (.fork (leaf 64327672045651) (leaf 51132995624981))) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 64327135158293))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 134705007206597))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 1761367) (leaf 65427317907539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 135804653068487))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 136904298930391)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 136903762026697) (leaf 136904298930377)) (.fork (leaf 138003542139035) (leaf 138003676356763)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))))) (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 123710025097375))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025179297) (leaf 123709622460577)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (leaf 134705812644067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 61030211084387)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 138004750229731)) (.fork (leaf 138004481728715) (leaf 138004481728683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148707174052606756504830124))))) (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))) (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 62129722695761) (.fork (leaf 70926084186193) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329300565))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310192311))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554777) (leaf 136905775456473)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615675))) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980598971) (leaf 17114816699))))) (.fork (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (leaf 68727731888189))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (leaf 4260113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4342047) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (leaf 4309289)))))) (.fork (.fork (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (leaf 4309321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (.fork (leaf 4358527) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4407687) (leaf 4424073))) (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4538761))))) (.fork (.fork (.fork (leaf 4489613) (.fork (leaf 4489615) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4489633) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4473255) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (leaf 4407731))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4473285))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))) (.fork (leaf 4489693) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549))) (.fork (leaf 4407783) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (leaf 4407807)))))) (.fork (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (leaf 1138755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (leaf 1335443)))))) (.fork (.fork (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (.fork (leaf 14362501206) (leaf 1794067)) (.fork (leaf 1794195) (leaf 15033171987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (leaf 10201423896)))))) (.fork (.fork (.fork (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (leaf 15033172003)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 14698250284)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206)))))) (.fork (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 14698315828))) (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (leaf 12080537652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467))) (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (leaf 15033917536)))))) (.fork (.fork (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (leaf 1597555)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 117661166649416))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676))))) (.fork (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38119047188))))) (.fork (.fork (.fork (leaf 38253281302) (.fork (leaf 38656098346) (leaf 38790381618))) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 39998783592) (leaf 5046837))) (.fork (.fork (leaf 5128759) (leaf 5128809)) (.fork (leaf 5210681) (leaf 42820592185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5292669) (.fork (leaf 43491762747) (leaf 5309055))) (.fork (leaf 43625996859) (.fork (leaf 5374599) (leaf 5390985)))) (.fork (.fork (leaf 5407371) (.fork (leaf 5456529) (leaf 5472915))) (.fork (leaf 5489301) (.fork (leaf 45505274433) (leaf 45639508545))))) (.fork (.fork (.fork (leaf 45773742657) (.fork (leaf 46310679107) (leaf 5653161))) (.fork (leaf 46444913219) (.fork (leaf 5669547) (leaf 5735091)))) (.fork (.fork (leaf 5751477) (.fork (leaf 5817021) (leaf 5833407))) (.fork (.fork (leaf 5898951) (leaf 48458424905)) (.fork (leaf 5915337) (leaf 48592659017)))))) (.fork (.fork (.fork (.fork (leaf 5980881) (.fork (leaf 5997267) (leaf 49263829579))) (.fork (leaf 6013653) (.fork (leaf 49800766029) (leaf 6079197)))) (.fork (.fork (leaf 6095583) (.fork (leaf 50606170703) (leaf 6103631))) (.fork (leaf 6259443) (.fork (leaf 6341373) (leaf 6349397))))) (.fork (.fork (.fork (leaf 112) (.fork (leaf 97) (leaf 738254851))) (.fork (leaf 2348965891) (.fork (leaf 4496580611) (leaf 10939949187)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 81923079708803) (leaf 90719709601923))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 12644987756547)) (.fork (leaf 78624276406403) (leaf 109410601984131))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (.fork (leaf 40134926082057) (leaf 79791760605864921497911300))) (.fork (leaf 110512261177481) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 79724190736521) (leaf 114908697059469)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256599710839184916616))) (.fork (leaf 46732801122309) (.fork (leaf 117108525670533) (leaf 122109330011298504530632850)))))) (.fork (.fork (.fork (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 18143619768329))) (.fork (leaf 1946378259) (.fork (leaf 103914386186381) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 124806046703747))) (.fork (leaf 55528894275589) (.fork (leaf 88253503491431971867082756) (leaf 56628003266567))))) (.fork (.fork (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 127005338427527))) (.fork (leaf 128104447402149) (.fork (leaf 101716168335497) (leaf 128104447402121)))) (.fork (.fork (leaf 101716168319113) (.fork (leaf 103915460059277) (leaf 103915460010125))) (.fork (.fork (leaf 105015105904807) (leaf 131404458746027)) (.fork (leaf 105015105872015) (leaf 131404458746023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 30239992635415))) (.fork (leaf 135802505322663) (.fork (leaf 132386453901671256282251414) (leaf 106115288719529)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 4362592305) (leaf 17248559293))) (.fork (leaf 46734412128261) (.fork (leaf 125908377247941) (leaf 136616439954784637960077444))))) (.fork (.fork (.fork (leaf 47834058006599) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 44535120453701) (.fork (leaf 40136939708425) (leaf 44535120437257)))) (.fork (.fork (leaf 48933703852041) (.fork (leaf 57729796874249) (leaf 99135754527523827993837576))) (.fork (.fork (leaf 59928551710789) (leaf 59929625501773)) (.fork (leaf 121509793800333) (leaf 61028197556295)))))) (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (leaf 131406606491847) (.fork (leaf 114912858316945) (leaf 114912858284177)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 1744981))) (.fork (leaf 134705007239381) (.fork (leaf 134704738771141) (leaf 119311307415701))))) (.fork (.fork (.fork (leaf 134704738771093) (.fork (leaf 141453323896928613806145684) (leaf 135804653084887))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 135804250415255)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 142661511833270045606740120) (leaf 121510330736797))) (.fork (.fork (leaf 139103053652125) (leaf 69825364418639)) (.fork (leaf 69825364353055) (leaf 122609976598687)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (.fork (leaf 6644326435) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15235309731)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 138004616012003) (.fork (leaf 70926084202605) (leaf 62129856716849))) (.fork (leaf 62129722499121) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 69826975162455) (.fork (leaf 113039213253971786519461942) (leaf 136905641238745))) (.fork (.fork (leaf 16980599027) (leaf 17114816755)) (.fork (leaf 69827243728959) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4325659))) (.fork (leaf 4309291) (.fork (leaf 4292911) (leaf 4276531)))) (.fork (.fork (leaf 4325685) (.fork (leaf 4358453) (leaf 4243773))) (.fork (leaf 4243787) (.fork (leaf 4260175) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4342101) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4260199)))) (.fork (.fork (leaf 4309353) (.fork (leaf 4440453) (leaf 4424077))) (.fork (.fork (leaf 4424085) (leaf 4424093)) (.fork (leaf 4456863) (leaf 4522399))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (.fork (leaf 4456871) (leaf 4440491))) (.fork (leaf 4555183) (.fork (leaf 4424125) (leaf 4489661)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424153) (.fork (leaf 4440541) (leaf 4424173))) (.fork (leaf 4440565) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 117657408552976))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))) (.fork (.fork (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616))) (.fork (leaf 12215148598) (.fork (leaf 100067101294636) (leaf 117659287601196)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 117659824472116) (leaf 38924746820))) (.fork (.fork (leaf 5538369) (leaf 46176444995)) (.fork (leaf 46981849669) (leaf 6177513))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 4 (by decide)), ⟨(sz.holeEC 7 (by decide)), (sz.holeEC 8 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩, ⟨⟨(sz.scStep1C 2 (by decide)), (sz.scPropC 2 0 (by decide))⟩, ⟨(sz.scStep1C 3 (by decide)), (sz.scIncC 3 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scIncC 4 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩, ⟨(sz.scIncC 4 2 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 2 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩, ⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scIncC 7 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 7 3 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩, ⟨(sz.scIncC 8 3 (by decide)), ⟨(sz.scPropC 8 3 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩, ⟨⟨(sz.scPropC 11 2 (by decide)), (sz.scIncC 11 3 (by decide))⟩, ⟨(sz.scPropC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scPropC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scIncC 14 4 (by decide)), (sz.scCapC 14 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scCapC 17 (by decide))⟩⟩⟩⟩, ⟨⟨⟨extraU0, ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.holeEC 9 (by decide))⟩⟩, ⟨⟨(sz.scStep1C 7 (by decide)), (sz.scIncC 8 1 (by decide))⟩, ⟨(sz.scIncC 9 2 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x9ec01ed0f7683bb01bb435db05760176873b419d809db863b023b401da1f6c0f6d0bb6c0ed836da0b6d01b60eb6f06b602b6865b412d802da1e6d839b019b434da0a6c026dc38d818da046d0c360436801b61fac0fad0bd681eb06eb7c1758075a1dad06d602d6866b609ac01ad0f5683ab01ab70d56055680ab43958195a04ad862b022b4015a1f2c0f2de072c1b2d059680cb074b41a5b02960c96824b402583c5b838b018b4345a0a2c022d870b030b4085a182c082df800b07f341f9a17cc07cd0de6c1798079a1dcd06e602e6e19cc09cd00e687b303b340d9b0d66056680b343998199bc0998319a08cd00660fa683d36174c074d0da682d300d370ea606a6815343298129b00a60f26839340c98349be0a4c024d0e26831301134309b0426002687e341f182f1b81e306e34171a038c1d8d06c6c0b18331a098d00c60f46f0746034686a341518051a1c8d832301234311a088c008dc3e181e1a070d0d860586c06183a1a0d0d02860c86fe090c010d0f06838301834341b05060106870341818081b860302034001a1ff40ff50bfac0fe837ea0bf501fa0efaf06fa02fa867d413e803ea1ef583bd01bd435ea0af402f5c39e819ea04f50c7a047ac01e83eea0f750bba03baf86dd02dd406ea1d740d7502bac32e812ea01750f3a073ae06741a75053a809d071d418eb023a0c3a821d400e83f6bc1f682f6a07b50dda05da80ed61db40db502da866d026d700da0f5a83ad40d68356b055a015a872d41968096bf0c5a045a802d43e681e6a173581cd06cd4166a03341d35c1a680a6a1935049a009a878d60e3406350d1a828d008d7870d030d4086a18340835001ac3fa81faa17d503ea0deae0bd403d50eea83750175619d409d500ea87b503b57c0da835aa0ad5016a0e6a8335604d418d5046a803507d5707aa0baa81d5436a816aa03558755035540aaa19540955e01541e55072a81950695414ab012a0e2a8315408a830ab8215001543f2a0f94179581e506e54172a03941d95fe0d9405950cca8265006543d2b074a034a86a541528052b872503254092a18940895004ac3e281e2a07150d8a058af018a0e8a834540a28322a09158045078541c2a06141a15c1428042a1c15060a020ac3028102a00150ff207f2f85f901f9437ca0be403e50ef2c1bc80bca19e504f200f2e1ee40ee5037286b902b9405cb0e7206728139431c811cbc01c83eca0f650bb203b286d960b6403650eb28359015970cb204b2805943cc81ccb03320d328299404c838cbf063202328619410c800ca1fa583e905e940f4a1ba40ba5c07483b4a0da502d20cd28269601a41ea5075281a906a9782a900a94394a0ca404a50c52c1148014a1f2507920392e1b240b250192874903496052419250492804907897c1c480c4a1a2505120112870960c2404250c128209000970fe207e285f140f88378a0bc580f1077141b8a05c419c5e09c401c50f6283b101b14358b05620162873141988098b863102314018a1f440f4585d101d14368a0b440345fc3a881a8a05450ca204a2805161e440e45032286910291701220e22831140888308a0845801107e141f0a17840785e1b840b8501c28761036140b0b0cc204c2806143d081d0b81a106a14150a02841c85832101214310a08840085f0f82078281c143608160a03058741034140a0a19040905c02083c0a0e0503020d028281602041c0506028101060178201000143ff20ff817f903fcc37f017f203f90efc06fce05f819f904fc807e07be60ef806f90d7c82be00be7e1cf80cf9027c863e023e401f30fbc07bc85de40ef036f382de00de43af20d7805790cbcc12f002f21e79073c033cf0d3c053c809e438f018f20479861e021e400f21fb80fb9c2f700f721bb905dc01dcc3b701b7205b90cdc04dcf806e07ae41d7206b81ab9055cc057039720cb9025c0c5ce08b800b90f9c83ce05ce40e730d9c059c80ce43a701a73c0a7032720939009c0f1c838e606381a39051c808e070e7061c021c860e4107000730fec07ec85f640fb037b3fe0bd803d90eec83760176433b304ec00ec87b641db00db386b602b6405b21cd80cd9026cc31b011b200d90fac07acf0bac03ac86d6416b006b21d5983560156432b209580159c3cb01cb206590d2c052c809661c580c59022c861602167c00b03f320f990bcc03cc86e660b9803990ecc8366016670ccc04cc806643d301d32069986a602a6405321c980c99e04981899044c802607c641e33038c0d8c82c6406303a338346014643232091801198786038640c321a180a19f808607064183204181819040cc00303fd20fe90bf403f4e1be80be901f4877a037a40bd30cf404f4807a43dd01dd3c0dd035d20ae901740e74833a604e818e90474803a07da707b40bb481da436d016d301b40eb4835a40ad032d3e096801690f34839a019a434d305340134871a418d008d3861a021a400d21fa80fa90bd4c0f5037520ba901d40ed4f06d402d4866a4135003521ea983aa01aa435520aa802a9c3950195204a90c540454c01503e520f2903940d94fe0b2803290e94834a014a4325304940094878a41c500c53868a028a404521c280c290214c3050105200290fe407e4f0be403e486f24179007921dc9837201724339209c801c9c3d901d9206c90d640564c059039920cc902640c64f8232003243e920f48174903a4c3690169203490ea406a4e0548194904a48052079241c9303240d248292404903893c1890089218490424002487e260f88178903c486e202e2701c40ec4836240b10331304c400c487a241d100d13f0d44054480a2439101912048986220222401121f080f09c0e1036120b0901840e848342605081909048480420782783820182434120a0802090e04c18100812180904040004e1ff00ff10bf881fc06fc60bf003f10ef8837c017c7c33e013e201f10f78077881bc61af00af10178873c033c702780c78823c401e03ee20f7185dc01dc436e20b700371e1d700d7102b8865c025c402e30f380738819c434e014e3809c071c418e204701871821c001c43f620fb017b1fe07b01bb105d880ec076c41b6302d80cd8826c403603d6383ac01ac435620ab002b10e58c1960096218b104580058f0f98079885cc40e6036620b3180cc074c41a6205301931c126002621e3107180318c3460146202310e180618f810c060c4106200301fd107e8c2fa00fa21bd105e801e8e1dd00dd102e886740274403a30f68076881b4435a015a3c05a039a20cd102680c688234600d01f5107a885d401d470da805a880d443aa01aa302a80ca88254402a03ca3f072803288694414a004a21c5183140114430a208500051c3f201f22179103c80dc882e4603901d9106c88164066478264006443d220e9006910d48c152005221c9106480248e18900891004887c403c4607101b11058880c407447c1a200a22191104880088878460e1006110d088284008470e0806088104430201022001187f803f842fc207e01be1e0be003e10ef083780178433c304f000f087b841dc00dc386b802b8405c21ce00ce181380638411c200e01f61fc1ec02ec207610db005b080d861d600d6102b086580258700b00f30839840cc034c20a6180980718418c204601861e086000610fd083e805e840f430dd005d080e843b401b43816806684134201a01ea183a801a8435420aa002a1f0e500650812843140114200a187c803c840e421b200b21c06403a420d2102900c908248601201e21071081880688782880088438420c2004210c10c104000421fc107e00be0e07c01bc105e080f0077060dc005c10ce0827000707e1ec00ec1036086b002b0405830e6006608130431801183803007d041e82174007410da0c168006821d4106a002a0f0ca004a0805043c801c82064186900290404821c400c41c08803082084100200fc0c1f002f0207810dc005c0f80e0076041b020580198104c0c03003d020e8103400d40e0a8002810e4083200120431030440004087c041e000e03c3600160203010e8006808140619000901008087800380703000d008280404003803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16931b248dd225f930b0905d587eac11661eb30fb9855cc1a121f4906184d726161226c919c0856ac3f560d330f59833cc2ae632a09364c2c241a4a0ae31ba4834cc19e61e6b0ac48284c3b8a3ec104c9825cc10ca0ab30b254dd2615c617ff0539856ac7d820c3105e185a4c682135498400897842d0139498b75877ac3dd60beb06038551c6581364998f88284a4c930c310f6585ccc2ce532499c248a88465220beb067d87bec6f11384985cd87e6c3dd60beb057d833ec6f131f0d0f2649e262ffe0a430f2882fd410621d7512c0829ca6b1335310fd5496262c622d0905bd4a62652420a1c98c4c5ffc186a2e5105e14ba261116092b1e30832e275130d330ad54aa261a660cf3107848a2641e20d089e44c2004158208c1068489344186128898ea88550261130801048e8795416421f9d0484824ac56130d3305b94cc263c421f389184c34cc2e1616d89684c7bac3e3535098b7182e6c18b61eeb060d82d1c3a8e3c010649821b412a53a098b84878c43e36089b0f75857ac1736157b05a4831b43ce9300985c985632401337f10b844ffc61a660aab0f814dfc617361e5b05a485bb42ea20aa891f8c2be4196d3df18699824ca5be320f104844d7c63c52086492f8c76c473e3168104b88562263e30d330f35487c62c520cb89f78c5a043ae236f184d8856224de30a130f59875aa55e309090684876c451e215889678c7ec43c4d34f18bff8290c3bea1dc29478c25c461e317b10b40483c616120d250ad487aa42b1127718ed88342276e308010630875842d01237186218284a7ae3086516b8c7dcc11660a4a92b8c34745bc21e4313684c5c61a3a0c3d1ad84f9c610020ba10b3085a024ce30d250bff82ea4101a1f610484830d468e308f3055987d2a70e33ad105d54a1c61a3a16e310d8875942cf209d912d882d745e620c9304368220c3cea35b18b1e8254a4b630d1d04a187bd414fa17b890d8c34743dca2ab104a187bd414fa0bb89558c30041a3a16e305ae8bcc41926343104628765413b215410b5087ae25e630c010aa187bd43ba61ea10ae68335246630d25053c85ffa5a631fe905624d4c63d6615729298c347415b217bd05ac4c4c610021f3304858b8c646c216809b18c26b413912631951885ffa74631db10ac44a8c6101a1f6115688e34418692c3184068c0c2686316e304368594c3ce92831849587e72606322a119d08e1845fa30a730ab9834cc3d66092b0f3587eac71c13dd18699824aa5ba308010f9987dcc2d0217710f044c7461a4a0ba90fb08ab446da324d1068449b4610fa1dd29d68c22cc3ee52ad1869285ffc17521f610406820c269a308311268ca3443ee538d18ba58a34611661e729868c34cc3b1520d1868e821f43f7a08f49ba8c5b8c2ffe0b4311f04ad4612160a5899a8c787410da32509ea8c5b8c2dd61deb0f7582fac180e154713488ca427ca308351728c2eac1166174a9328c5bb415513a518fce82c0c1785325185768324a44a317090b7187e6c157616070aa38ca441692161d065487bb43dca1e5306494ee46106a0a5919c8c232c3d660b0a9ec8c5b6419712d918600834743fca0c150eb7831b43c3a2c11063a4ba46138215409b48c2fac2c0d26918b0e821b455231eed06494ca462c0e15471e008787259230d1d0b838291c16ba1f630ede8338a41231709064d87e6c6c020a309388c2fac19b53b11840082c241a4a16810ac482484135208309288c34943d8a0a8506024c44619c21ee10aa04f84610020b090bf087f842fa13a11869282b8c2ffe3381113082f0a58233d610abd4d04616120ae30509879ac3ad60d330f5982aac3de61f031df0c2c442b112be18f238cf863dd60c0691f0c7e4c13053de184f4833e25bc30aed0f2187bd24bc3091d057185ffc12662ae119d04fb86123a0ae30bff833cc45422ae1869985ff43ffa2b009e70c347417ba083d067149386178a1f389c70cce046ac128e1848e87e742aaa358106954bd8610022c01058449d8611661f329db0c20043f42218099b0c930411c52361850c829627ac315eb05034b5862dd615409ab0c247415c63e610ffe8f1846f020a129f30c3494123a0ae30bff8270c3b8617fd1130c7f4c14253c61848e82b8c2ffe1ffd16904e18610020b09069289a842d0208510fd0820c47d821da90ac44ce861a4a091d057185ffc12661f330b59834cc11661eb30ad5855ac3e563b209350c2c2412c226c11950cfb042b1122a186928247415c617ff067985bcc3de60d33045987acc2b560b2b0eb58ec8667020a130fe98de043b862d218fc187e726a430b090fff826bc2b1129218b7682d2262430a2d04eb48486498217589f10c7db42c392e218b0e878744c4316ed063682d22544317090fd4831a416913c2185cd87e6c3dd60beb042385c1c604324c10671480861612158906928247415c617ff0ed78778c3f3a1f8304e18770c3f4a0c31068887c0a63830b09172082b8a7d830d2504d482944106126c18692876a412220c309960cf0042c3922c18692820c43e4a2d009a60c5a8c16b924c1868e87bf419fa0b5c9860c200416120d25048e82b8c2ffe36410b40821443f42083104d4876a43f4a0bc30ee182ff43f061f9d1720c204c2b113641840082c241a4a091d0bff85f843fc209670bb387f443f3a1fa50fc18770a40830b09057187a2414253781869285ffc3fa60d0305e14ce061a4a17ff0be98310c3b8535818b998552a4b030d3304e54e606750217fe94c0c2eb4141a1e1c90c0c25842d013e818fce8ba062d0236818f9589a063d6616b29d40c2c0c13692a81857e8336265031e0d1a4048a0617d615471e008d20619361f9b0b03878c42c6217090b0e8787411520bc905a44ec063dd616ea9580c56ac13853301869287514110a08649680c34942ffe08790b9c4e4061a4a0bc50bff8310c15713e018fcd858c46c03175105a4498062db217389d00c34943d8a172505bc833e2780334010b714b006500216809a00c30cc2c660c929c00c2c2450031f33045985bcc2b11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9330b4082c6416e2352492cac55ac6bd13995843b857f47d293195860d87c1c49813e958600834742ed21f69043b823642e5a22958fad8336c15b634958f7582fac3fd61e470b038ca442c8e26a4978ac247415c617ff0fae833742b860c4305218284c116a0b931cc04e456123a08bd0f8c4c45614e60973069982acc3cd6164b1d0acd7a410c92a1585848ef941a49221585848349417660a73042582f4410ca0ac90b8848056100216810f8c8df961666173305054ef9615921f4904328b5c418113de58b218340c3d8535e58400824742ffe1681049982ccc3e660d330b99822cc2b560a0b0ab587c646bd216bd0ee14d396123a17ff049987ccc2d660d33045987acc2c1615ab0ab587cac2cb235e90fce82774178535658400824ac3e560d330f59829cc2d660c31068885a024ccb09330f9985acc1a6608b30f59856ac2ad61f2b1af48e94250cb091d0bff829cc43320d3305818a0c24f4b16810b2c87d04186133a5868e8206c754a0c1b0b7e823f43e0e0b5c94d2c29842d0131a58699833cc2b113ea58b718e5247bd232909352ca3a42c393aa58b75877ac72921eeb05f58211c2a8e28e919484e29610020d2505b8855c42d022f610499856a468493b25849987ccc1a6608b305b985bcc5be1352585458762c3af21ff89492c2d2411da26689092c582c14b13e258b5985a025c4b27c504004d896150a322515ec4e89616e63dd118e24c8964e8a22258ad48f096125627451a12c34cc785124258b9085a02704b0d1d0b96878742c3a28e917e2c23f42dfa0b5c93e2c24cc7f52168095e2c2c24638a20451ee2c33cc2de60d3304598582c3e663ac498e2c2dcc11e60d330559824cc1a163ac5916282962558b1f910b8882f42458b0801048e8586446c21f9d18d485a02518b09090684875c475d13f45848e85ffc2afa341893a2c2c2412560b2b0699822cc16e616f310224d5163e561f9c92a2cedc46d022bd894a2c7acc3e553145848e82b8c2ffe17fd0ffe8570a4c8b1715061a4e9162f6217151b744c916123a17ff15ec8d7a4186a083505e187b7477b1304584ee87e72408b15891078875c41211378584bc82cda4f0b0801058483494123a15e50ef285f94154e1f170f178775c3cde0b6f05d487d842faa1d4b0ba5834cc11660cf30fe5879cc2b1208310eb88a2161a5208cc9842c79e4131d208584bc8303a7e0b080105848ab4418623c05069982f2c18562bf9170285a045ec20b330b14834a42e66082b06664b8162ee216550fc882b346382082b0b9982bca780b0b09067987f2c2b121629069483332600b0b731002cf74457b13ff995fc85a042ee2165506288baa257f308010fff83444118217410ed6821324bf30d25048e85ffc3ffe17710b2a831441212176d0ed285b343b860cbd0bd14f3e64ef20aae967cc259c3f4e3e110539879cc1a6608b3049585d2c57b23fd893bcc2004186a08351fec85c542caa2e8096bcc200416120d25048e85ffc17523db90699829cc16e61d4b0ad58ab4418620c35041a824841182168117b085acc2c5216510f59824243e561da51fec82c543b860abd14704f6e61612091d0bff824cc19e6092b0f35856246bd230b90f39855cc433208b30f5985d2c3f560c35041a8770c71731edd055e87e726173080105848ab4418621f910b1485a0411821741061a8d1c414112d3986928e8e42ffd25398bff8fb844bc209c31ac48e1827c7309c705738d8e660622639944c8af6274730a730f39855cc1a6608b30f598b4a43ee61fab0484876942b85203985068207a7fb3091d061a820d4162a3bd9852a87e7257b3091d0bff875f412fa1f9c96ecc20041612091d1fac85a3c3b1e0a270ff387e7412560b2b0f958be641a6608b30f5985ec414e616f30b5985a04106220d98fc8856227eb3080105848247442b215e50ef282a9c3e2e17d50ea585d2c1a6608b30679879cc65412159840082c24123a1f9d049582cac3e560d33045987acc14e60b730b7985acc7c223861069882cc414112f998584824ac16561f2b0699822cc3d660b730b7985acc2b1220f11db8875c4141121998bff829cc2ae60d330f59879ac3f562fe8994cc30041a3a17690fb482d6269330d33067949266141a1d6e9c4cc594410612899849582cac3e560d33045987acc14e616f30b598e1826633160d04b748c664ec2156a9e8ccea2419e52d19868e85b8c18c61663064982d742a8e3e1985f585c1a5c33170d0ee64d8663eda0c1c930cc7db43b993a198506829da54331d9b069d824141a0a1e6305f84d06616fa1f9c920cc2fac47d13819932482ed250330d330b99879ac3b562fe99af482f0a6fd30beb0aa349fa62e5a17d69df4c2bb414392be98aa38324c47d3160711944f7a614da325096f4c34542d0135e9869282b8c2ffe17d311304c7a63dd61f5a90f4c7bac16f60cf49774c2a643d7136e9861a8d1c41a113ae98bb885ec45ec132e9862a85a0245d30b4905a8858c259d31691063a4d3a617d6087a9274c23b4192538e999a88587251d316e306718238c10a62f698b698324a6ed33c690aa049da6180217090b7582e6c2a821f1105a44b5a62e121f9b04ad89944169129698f7283094192521698b7187f24143a0cc51928499a614da0c929d34c2c241a4a1da904d48562278d317090b75877ac3dd60beb0f8d8f80260d3086d0649481a67b5208009fd4c2004123a0ae30445824ac3f3a3c6106018f6a666120cb896d4c247415c617ff0bfe87ff43d8531a98b74859624353165904598242a5d53176d0b664daa62c1a172e9354c5c243bd6394905f585bb43f3632911a54c7eb4169124a98b8382d72715317ff1f2882f0a61530d3305b9834227e530ad91298827f416b9272985d68b8a276530afd05ae4aca62c3a3329867682d2246530aed0b0e4f4a62c4216809694c2c241a4a0cf30445824ac2b123c610ee2887c25c53092d0b4a8c9224c5315890ee28219254530a1306218f6424453300905714f0a616e627709614c2b8c2ffe35c917e482f0c6702) (ReplayFast.packedGroup 6 0x87b05ae87a543c69297d848e82b8c2dc617ff0ad582eac1a6608b30ec587f2c12561e6b0fb987e7478c225dd05c182af42d7a1fe70f028284c159a16170b0682a4c3b2e1fc50fb685874180e1eeb0f238853412c60c929f5ec24746e7a1f9d0495834cc16e6353c995ecd57415c522bd869282a142c2e0d1d066d85c1c148e253d126082d745e7b166304714dcf62ffe3a3d05e182eac11661f731a9e4f4f63c0a172505024d4f6427a0ae6929ec347477da24c10f1e8338a427b0d250fb082ea41411363d869282a143ff13a3d848e82b8c2ffe2add10ee8fc743b8615ab05d5834cc1166162b0f3587dac3ee60a130573897747bba1ebd1aee4f77619a6395d1aeec7d84106925dd869285c943e4a2c6c98eec7ffc529921dd857185ffc17060a13162e87d8415cd2add869282b8c2b2616931c6e82b9c49bb1e85060b4e3762ffe3f5d0ee18c5743b553f5d8bff85e0c3f060ae705c682f2c1a6608730aa88c7425abb0a131aaec564c2d260b8c9caec7ffc14aa314c98aec5ccc2f960b8c9f2ec5c0c14252e5d8ab58284a6cbb08011d3489dd411820c30992ec2b8c2d26159304264b1762ffe1e6b0ab5834cc11661d4b0ad582cac5f3b351d0ee14de762ffe09330f99834cc116615ab12ca82f0a5b3b3a6906188a674733b2bf90b884a676161216c90fa4821327d3b17ff04998e2743e65269d840082c243ffe22d50b4087c243e9216210bb688732713b0d330459856ac2ad6231c9f8ec5ffc3a96174b0699822cc3cd60bab118ecd7a43b853d1d85a085a025a3b0cf117c64d476123a0c351c5c820d2523b1f9d05c18284a423b1e7313604f876543a1dc2970ec7c642c09361d866887ae24c3b1f9d05c18770a543b091d057185ffc1086178305098de043f39381d848c87e72503b21e906034c0761a3a2fed0b714ffb616220c3097f6c588c3c461f6293f6cebb414253bed926082b6257db0beb05234cfb62e1216e30f8d82a6c3dd61feb05cd8791c2d76378d05a44fbb618021631109a8a2224ddb3069050e4ebb62e060bc29576c30041a3a1f1b064d87bac17d616eb06838336c19b20ad905f4877a416ba1d990aa04edb63bd60cdb066c82b642d322d0c96b6c57943bca0bd492b6c2c2441e20d090484876c42b121d711ce685e7c3b3e35e89536c5b8c3f8a0c6318264f1b63ee216049636ceb3415cd346d8eb88be3248db1f710b044e1b63f6216089436c2bb42a8616f49036c33146c993fad864d8b0342d221e3093d6c5c2c2db2268c95d6c5ab42f2533ad869282b8c2ffe088b0f358284c18860bc5065c4c6b616120d251078821943d8a1dc505bc856242b6216f89156c2fa416b93cad8f038dcb43fd61d51054d858c2515b0cdb149682fac2ea20c9b0b184dcb6180e1e070f7587fac153616310f1885d444ed1352d8600832442d2237689496c5c243eb60cdb0f7582fac2dd60b9b064d8c8b2545b30450f614c8b64bea0b489116c5c243c8e15470ea387bac17d60c1b0f8d877ac18b6163112fa8d8024f9b0b0905718211416f133cd8584834943ffe176d051482ca410c939cd858483494185235f090e6c5b34161a0b8c9766c7ffc2e520acd0eb64eb3610020b09069882cc42c113ccd848585962599b161d0f0e833b4524938cd840082c241a621731067c4fd361002091d04de85fe43f3a092b0695834cc2e660b73050587c641442090894a6c76b41719314d842a82db2429b16e30f238231c7119364d85368254a4c9b0b0906798762c5caa15889126c22ec789b3b011626cc4441801344d85f588132489b16e3055d8551c609b2b0d0f724813614760d3b1dc64be362a8a15889bc6c324c3c4a1ee49dc6c5de41a092b8d85848349415c617ff05398212c2b5608310618821943b860bc3049487d4c6821268d85718222c3cd633f49946c79ac1425228d8699829cc10612c8d868e8336c2e0e3f289c46c774c1925288d85cd8316c3dd60c1b06038751c7619270d8b9985dca761b38e90b714ac36118a0c929986c56ac1785230d8aa3899a465212d0d8ef4855026a1b1f1b0518494362e1216eb0ef587bac17d608bb19488d8362f921ee49306c5c242dc617c90662893a418393c0d846885682581b1709064d87e6c45d1380d85768774a501b17330ac54c0361a66098a9006c2b8c15e61ef30b9987acc19161d6b19fac284c47eb0d250bff8310c49c135f58b4988fc24beb0c010f06858c43c621d510f88855025deb0d25057185ffc10ca25d50f9c4cbd6192617ad060e4f3d615c60c1304b38295c5b520bab13ba822cc12c217151bbac5d2c186927758400856ac17561fab0699822cc3d660933067985d2c2ae638b498bac79ac2ad60d3304598752c3e6634b49d3ac788410612a758ad582eac1a6608b3049985d2c6969247584f4827e270eb0af1183a4a1d674d20830983ac5ffc3ffe1fa10b2a89de43a96174b0699822cc19e61fcb0b1587aac3ce60bab1d34820c43b860c510b2185db43b4616cc9d5ac24ac3e560d330f598752c2d6634b59db089de2496b1e9905ae4e2d62d023b611d34882d6106a092104184bcd679c21ea3164849cd63a96174b0699822cc3cd60bab1d084b4d6672216589a9ac34743c6a0bbd0b9a4a4d62ce21fc8989ac28f43d0521358448878c27c6b2c310bff4b8d62ffe080d1f1c498d62e1216eb0ef587bac17d61f1b0fcd878c415220b489c1ac5c243bd20b590fad8236c3dd615eb05cd87b6c3bb60b490aec8264417b12dd5840082d84534925d5862182d14142529d58b84877ac17d61f9b0aa38fa94169126d5840085e843cc21680996aca5147e8922d5840082c2412660cf3126ac83642d0138d5848e85ffc7e8a165910cc8770c14b2275584ee8ed562d7a1f9c95aac21942b8a0a1291aac5eec10f60c7b0f7582fac3fd60d070f238581c2c8e3824972ac34942ae209c50ffc4e9562efa1fd4952ac20343cdd3255867985bcc1a6608b30b0582cac7e8a1658942ac2474402a08bd1af24fe5610020b09136087d242d020b7106044ce561002))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x282b9f2e8570a60570b090679877cc2b1215710b9449f2e3ce23f329de5caf843c392bcb9f898336267971f2b13a287acc5b9716b31db84d72e1a460cb70fd887be253970cd31f658ac243ed53ecb840082c2419a608eb067582bac2e6608b30f5982ccc15e6168b0bc585fcc2b1215710b94858141812380b0f10875e41762168091a5c7ec42f193d4b8b4c87a647625354b8fd8828b47297178d068489c342f95214b952a85ffa7c97230d0b714b92e3ef21d789b25c5c243f36083b05a48289416a21db89e25cefcc144a244c9a25c24744726384b852c8812c7039304b853182d7240970801052c8c6a444a5378b8bff833cc46160d3305818cc32471708010584823c42c52261292c5c2e6c3f361eeb05f587d6c108e328a9745c24cc19e63b611d348c84a55171e0d11164ca2e2e0e3fa29145c5ffc2ae628650f5982e0c3f561dc29445c2004698626d51d3a832625e17156d052885ca24e170801048e855a43ad2268c9185c24742ffe0cf30b79834cc116615ab05958987242170801061887f44184215509305c200416120d250f9285f142b1217e10ff087f4248170ba906044e02e1a4a15c506024c02e3f8a09049005c5b8c2c0e1547064985eb46c313bf38b8485b8c3f3616070aa382d244cd20c1c92f9c7bac108d39f3848e8adcc19f131f3869285ffc66e60c7905d282a94134a3cf29579c302c3b161f190ffc4f3ce58da17730b998202c2b16377304f4833e4182d3f7386028fd346c793773848e8305c719a2b738aee85be266e721730f198d5cc44e623429ab9ca4cc7ce624e305738c5ce3ec224b290b9c82cc1a493e739d598f1cc17d60cdb0b838291c7f46227384bc82f9a78e717ff0fcd8581c2a8e32910b0e82ab47ba609970581822543b1a0bcb140c85f2a67670c01068e877ac19b6087b0b8382d746a6a0afd059a87d5414fa15410fe08236275670c010ed0892cc2d2e15e10b708ce942a8124b3869282b9c7e6627331059c769445a53f338692828242b4a1e089399c5ffc16e61f730479834cc11660ab3049582eac3e9632a29499c5ffc2bea34331b19820342d2d3633860085ffc2bc216e10aa087fd453aa3d5104cb4d0ce406616971fe982fac6067087b1069480ce101a17fe9fe9c5ffc3f3616070aa38ca442c3a3dd30ffa8265a7ba717091ca985b8a6ba71f550aa04974e67260ce29ce9c5c242dc61f9b0b038551c6522161d0bd687eb462a52ad385ae856542a8122d3869287e946bd21e6b15848b1b271a7161d06368cca261a70beb1069c5c1c148e305297a9c5c242dc60d070b8387bac17d60c070fcd8551c6522161d1ca9c31b410da3153954882d2242a73393059a4f94e16ba159514414d94e123a09190fcc87e743e4609f89129c78642d013c538ed187e7258a70c0119d282b8413c215409429c9dc451893053868e8ce4c45860ce3059a85cd410fa163d05ae4ce4e5f8a0d1c91c9c200410c215610b404d64e10021f2b1e1287acc10c215611f124fa4e1a3a16e30b318318c75270b5d06518324a65270b090b9785a5c2b4e15889a49c753c179e1fb112364a24e1a4a0ba91f38824227e270c01068e8566413323b13951182d7256273b6305ae4cc4e100234c3136a878644f493513851285bb43dca0c1d1889cc70c2dc5211386008a68c2fb20bc105c84984e10623d1d0fe84a84e76c238989909c30c410620d11116a4b04e123a2ee31a6189b541a321659057487e727fc7163d0fee8338a6fc725390fc749f8e3d322a809df1c210c14252be38f60826cc2b660d330b99833cc2ce637629cf1c7f343f4d29e3848e899942ffd21e384e2830127dc7173306394bb8e100226d50b40833a42cb12ae3868e824942b720c7d19b04b38e2f7a0b049a71c58341a3d24e38b0685a5a71c716eb040d87bac18361f5b04238e98a6ec73a69061849d8e11aa3c0c9db1c30042fd60adb0aa08766419b12d63848e8767479ea1e1e9cb1c336c2e0e246298b1c7b9442c708bb055d87bac17d60d071a314e98e3e0e3fa29531c5b8c2ba609d30f7a4f18e15c638630bff4d18e19b6246385238fe8a70c71f331f4e822cc10862e5c9fd1c34744982253d04718336418fa0b5c99d1c328c2dfa0ce29ed1c347414c61fbd0ef6827d273470c8304a94a68e1a3a16e30bff82d0c10720bd905298c4d2754716b90aec4aa8e141a169e9951cbe74178522a38b84834742ffe0b43053682f244146313505ec4828e2e1216e3053682f24192608390b1285762664709950aa048c8e13fa3b289e91c5ffc3b863f1d1f4e89dd476c226449891c5c8c5759212384d685e4a7c470beb055d8551c52d1262385368583465212a238bf4855026447080106928d30c4daa16850618831643e8215e89811c930419b120238f8d8abb43dd60d07126049f0e10020b61061a85b042cb123c3868e85bac10361eeb060d8211c3e0e2d8298e1c794c2cd921c3868e85bac10361eeb060d8211c3e0e2fc5047148b0e148e3383047e8238a698726d5052c4930e16120d250ea28cc042e460bf904e285be410e215889da1c31442ae92b438628821442c852343840082c243ffe0d31059885cc43e62168904f385e5c10ae16570eab8340419123ebd0b4b85cb43b0a1e330bff8e60c3b860bab045987dcc6f052f839e9e834926f070d25057382ea449ba2c6c99c1c34742e0e0a4716c1c2d7411c617dd0fb14e60e123a0ae30bff8760c15ce3083065e8754c3f3a092b0595834cc11660bcb0ad5855ac5aba0bc29441c5d542a8130838bff8a5f4178621fd0b068247415c617ff1a0187e743a7a0b83055e8284c12d61733041582b343b2e1f6d0eaa8bdf42c3a0c070f75859ec16f60cb5047a4d00e1a4a0ae30495834ac16560d330b99822cc16e6082b0ab58284c2ea60ccd0ecb87db42c3a160705d482fac457a2c6c90fec24742ffe170304cb8243445fa1f9d187e824aa45fb091d0e9e82af45efa1d97056687f2c61fb0d3305e58caf27efb0ba90fe84bdf61a3a1f6d0eaa85874180e16070f7582fac1a0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170305098ce0474d20c310f5a8d35c1a4a1dd70f428ab9a69af2e170eeb4935e1a4a0c850b42832644fcd20d784008247465ce1ee70f5b82c04133a0d250bff829e444ae2e9712abc7d5c72af1e85065b4a55e15321fc50f72822ec15761eeb05f58341c19b62120992bc58a42aa122578584834942ffe17d30fd28d7a43cd6096b0eb5834cc2e661eb305398752c2b5609ab0f79830c410620c35058885ad42b1209c30b288fb042c852e978fab834942ffe0ba9178b87cdc692e170316d389c2a692f0b090bff82f0c433215ab17e48fb0463492f17851c878545c2d27178b5b87dc412122f83118bcc34416e53d1785cd87e6c18b61eeb05f58306c108e17070ea38941a5c2f0b09057185ffc186a263118c4899c43a963f1d0b81858a41a6608730f358ef8c2aa13fe79753834b47a4d37e79ef8856aa4fcf15e9062c4ef9e3a960b4b0ba5834cc2e6608b30499833cc125616ab0f3982eac404230c09773c808c7dda16310ba8898d255cf08a30ac64cb9e16120d25057185ffc7f4e17850fc28245c14f23f669073c25e417ed3f6786928275c3ec20ba919b38769454cd336784008f61c3a96174b0fa5834cc11660ab30499879cc11e62ad10618824241a223d289533c349478ce22678f428593a78cf0d2504328212c14960d330459824cc2e9624069fd3c2004161225c7069882cc415ce33a7869285ffc14f2317296d3c34cc3a963d8692d3c5b8c2f5a29a30649831943da61db89753c34b44a5536a792c4833d24d4f0cf91d53ce7cc13d12aa786008f52c1a3922a78bfb830043c1a1f510b1887c6c11361eeb0af585bac2fb61ddb0f5c8cc9c564f16990aa04cc9e3bd2089105ec4f49e4d522c4c9693c341c3c8e0a4712834e49e3eda0bcc9493c7854668e0c349093c5c242dc60c45052287b924c4f0909191383422544f0a9918054c89e10020b090ad882ec473e1342791e382422484f16e31e25830742c2616251c15859b25f8f08630476877324f8f0801058485dc47de133c79b7885a02478f08011f2382c225b8f08f519f082dea4b8f0801069285ffc14f230871db08f31c520e2647061a820d41a2a22c7849085a02798f0d250fd28d7a43cd61d6b069987acc14e61d4b0f79830c4106a0b1106888ec42668f080105848752c3e960d330559824cc19e608f304848f91e1a123a4512f84d91e141a15969323c5ffc5b0e3a69067985bcc1a6608b30ea5856ac165632a29423c28343fad3047869287e946bd21e6b0ab5834cc11660a730f998ed8410613d878f0a830d25b0f213b04184d61e15e6158892c3cc61c2ffd39878bff8fa1c630f3c6306818de727d0f3b7116434ba1e3a96174b1f8e834cc1166092b0f3582eac54392c878400830d4106a1f1519744a21e76362f069843c5ffc6f3a17031d834bc1e123a211b1ff587e72760f0ae30bff87ccc53c63e9d045982e0c5cb925078696893046ed52907848e82b8c2ffe1d4b0ba58fc741a6608b30495879ac17560bc3058185c0c5239240784008edc4186a0835048a83454611216809bfdc21547d0127fb842a87e7277f70d1d05cd87e6c3dd60beb0fad85c1c49823bed066c82fa4496921fb840082c241a4a17ff0fff8220419020be10bf087f84131216c705e387c9c2d4e0c670b338559c3ece0a791ebd49dee49822cea9dbdc7a447fb52b7b84768589410c61dd29ebdc349477b624bb173d87e946bd21e6b0699829cc3fa12e7b933d8e9ec4075267b9e3d8e9ee138e2ad10fb0828b442753c7b8ad3878cc3b0a39bb04e38a1ee7efa0d24983dc239415ca3c010f238551c3dd60beb0bdd8b2342c1a3dbb868e8cecc13fa093d0b9a4e6ee14e61573069987acc12561e6b0fd58e384144e1e791cb18583479770beb11288d0ac7c9524bb8600876846076343b1a9d8569c2dc215e10aa0877ac17d615471e00858343b0a33a49a9dcc4ec145a09c69c9dc5c0c45160a12989dcf844427717ff0539879cc2ae621990699822cc3d66092b0ba587eac5f39343b9af4879ac1a660a731f084c0ee2f9a2fda901dc5cb42b4d3fdb8fa8828c25fb7172d0b168b3e42b4d3bdb8bff85aa42dca1e650fb283394544209c705cd85e6c3f360c5b0fe887bac2bd60beb060d829cc3ce6157310cc87d6c108e0cc70b838751c1a6608b30f59824ac3cd61f730ba587eac6bd238e10ee18289c3b0624c11c2d876846cb617cd0b968d4742b4d365b86928f08411c63b6b1f4987e9c1a4e082d054287dc41211385b9cb1824741a3a17cd05f68f66c3f3a175d0f6e82d744c6227e30ad34f66e1a3a0ae30b7185ffc3a7a0b8305ae8284c15260c9304138774c17d20b63056c4ca6e1a661e6b1af44f26e58a6235518698d20249370a730f39855cc1a6608b30f59824ac12161fab1c6a4ec6e123a17ff128d82f0c63120bab0eee886a24a37091d0f6e827745a6a0c34908dc24744c360abd0b5e8ee424c37091d0bff8770c7e3a0bab041a822cc2b7a2b50920dc787470373dd30b0e4a06e17d60d3a980dc28345ea624ea9ff5c200412561f2b069987acc2c161d4b0b59829645bd7083513e1890924bd70a0d17a98bbaa53d7161d057685bb47dd73e4b05a44bbae3eda161d06038581c3dd60beb0f238291c59d708e31a75cedac19c524eb94c08e74c180e0beb0f758291c3c8e376b84718f5ac19c53b6b868e85b8c10c60a631d494f5ae1a3a16e30b5182a8c16ba1fa306494c5ae180217ff04108ad0c2a8215c30ef48240c1871326b868e85c1c148e08e306718298c6981386b8bb88c3c250d717090b718b13419c216eb04f5877ac754a1eeb0af582fac2c5a1f1b04bd8301c3b76177b0fcd8551c71560b49104885bb42ea20a1d1795821b42f6a0c93067a8790c19a938ab863685a44143a16750fba828c25e571709050e831b4169220910ba885ed42de93d2b8f0a826d25a573aa51626894ae450239629c95c84ac589a1e0d1d52484ae72c60beb19404b8ae16120d25049582cac1a6608b3042585bcc41e226289a15c8d54483220d29c15c7d143dc9) (ReplayFast.packedGroup 6 0xbeb0bdd877acd303170718ef5260617d6087b28c0c57f42c6961818400824742ffe63013a80830c410626f010b2883144c2023f45264085e0c543a1f9d1a7282eac2d0208b304858c6a2990308010bff8770c7d3a0bab0b40822cc3e823ccca440c5f6c3fb61eeb0af58301c2f360947120d5bc063cd6096b0ab5834cc2e6608b30ff98582c14161f3305958fd14496d630185398ca6c49357d0184bc85fdaba031fd717a98ce4c5dfd750184189540616123ec10428984047e8a3dc52480cd5244d821588a880cc9542b116101840082c2416561f2b045987acc2de616b33300c56248c0326c10b405e806123a17ff3400970043f3a0b3d0fd88570c70e20d08ae00c24ac16561f2b0699822cc3d660b730b7985acc4c4d6801869282b8c2ffe27e915ec824ac16560d33045982ecc14e6084b05e5830ac2b56156b06188570c14261f5304328551473393eff8fff828da5dff353f1ebf4dbfe11ca26ff85728f0043c8e1547117fc7bac17d617bb1c0f4d3fe13420d34927fc5c243f3616071c698787241ff170911aa8834c17d61f9b0b038587411da0ced1f754f5fe121a2f5310cf894fc17d6087b1b6f4c5fe2dc60ce3047182a8c5ed1367f8b75877ac103623c30f7582fac183608470aa387c1c69d5387f95ec8ffc41255307f8649896fc67460b5c97dfc2eb47796250693dfc28b4103d3bbf8ec28a07c2dd61eeb0ac38211c3d460ce292dfc5b8c1466083306494c6fe17d622c290dfc787458221e74975fc20041a120909191385884451a0cf2915fcafb411c53cbf8516820b4183d34bf8fd8834243df228bf940685dca617f0c2d0b3b482fe10023f45124d824ac3e560831069987acc16e616b3169fcf4a41811353f940f894fe3bd6394905f587e6c2a8e3dd319484b8fe4fbe0d1c9b1fc349415c61f0315c685aac1a6617330f358312c56a9243f8bff82f0c43321dab061885ccc2f6617109befc270414e127df8eaa87db42c6a1dcd0f4a8c12a7bbf0c010b4a858d43aaa1755174889ca263bf0d1d140f88c8c6dbd2edf8b918284a6dbf0c01068e85cd4166a1e9504ca8f37e6ba60b5c966fc5c243bd6394905f585bb43f363d8f131182d225ebf3c9f0ab74dd7e17d61deb140f4ed7e2aa21e39059c834e45de93d5f9dcf879ba5abf0b090b6487d243b19395f85848349415c634f10b288b27c2b120b450b4987d2449ae0a5904328596419321df90b7c857a250bf2a9f0ab78d67c3cde1dd71bcfc349417523b9f9437828b4673f17d50fa582acc11e63b1e9acfc3004121a219f05f5877ac6edd219f8fcd8581c2a8e381b194849a7e76d62db69d4fcaf847d252a9f86928ca7e793e0ba90eeb4f27e429e331e964fc2b8c2ffe177d1adb8752c7e3a0d3304218ca325e3f16e30b038551c65e93b1f868487ec4129d331f950f85f342e5a1e6f1bf789fba4a3f0b09067982bcc1a661733053982dcc18e60831192b82422543f301f190fc58344b6e281f12478d07e17d6241f843d8e07e7b762c8c940fcddbc1801301f8f3785e646fde35ee97f7c56b42f2537ef8fb08775a4fdf1e6f0bea85d2c1166162d0f398ffb44f0935ef84ba8cbbc6bd21e6b0eb5834cc3d661d4b0f798abbc629e1e6e9577c58345b1d32ef86008e6bc3cde15fd0b068ea943bae3b6f0aa9886dc17d639631bb7c5b842bc215409db7c2c2440de0831061882c4450de2a6f0699833cc3f9615891387834a42c520a93144782fac7b1d2a6f8bff8212c2d9608ab0ad589f3c3efa3aed13874a1be449e0d249837c34cc1155206f857185ffc14e61e730ab9834cc11661eb30f35832ac3f560a130fbe8ebb2735f0ad5152782c241a4a0ae30bff8973c6a5e0a730b39825cc2ae60d330b9982acc3d660cf30f55879ac3d96164b0fd58284c2e0615c30eda826d42c860b1105c9898a26a5f0b09069282b8c2ffe0831061882c44559e0d33067987aac3cd63cb70ac48590c142609290b818570c3b5617ab0b9982acc3d96164b1f5b49f3e15c60af30f7985ccc3d6609ab0eb58a1dc142525cf85718554c3dc6254f0418830c416221ff71967834cc559f1d4b18a74cb3e16120cf306058762c66ee260b0ac487c642c52354f05f585c1c148e24c104718e93c134627850b028798c2b9d354f9a27891324a9f1e73045985d2c629f3a4f0bea4853e12f21ff69f27c301c2c0e1eeb05f58b49a749f0a2d0eeb4a93e1a4a1dd71127c7a14129d3c4f841c8240c2b85344f8584833cc3f963cb70ac485a3c2c520d291e2587f143eda15cf05b78568c3d993d8f95f485b8a5b1f0b090f35825ac1a6617330539831cc105608311e5b855442c520d290ffb85a3c2cf2288f05f58923e2c0e232910db4a23e2e0e22c319c98bbac13461ecd05b749c3e16120d2505718cddc2d1e380f0509879ac12d60d330b99829cc16e61f8b0425831cc10620c310aa8824a42c520b110432830243f6217449c07c554c4fee33930b8387fdc17d6167910db49fde16121709117b85624105225f705f587e6c7dd525f78b8388b0c5dd609a305b7875c42ada1ecd0fe5834cc16e623b7048448bde16120b110618859cc3ce61733045987b2c3ee615b505568332465220d0905f588eda66ef0b09069282b8c796e0a730b39825cc1a661733055985c2c3cd61ecb0b258284c178a08650b6c8ceb414a21589058887b242b692877869282b8c2ffe1ee30b81826d42b860b930b2182ce410c923b78b838bbac5b6f082d05b74d6de74aa17fe92dbc77ac72920beb0576886de7c9622509f5bc26d4172608649b5bc200416120831061883444162224d49e5bc2c247d823be10618492de4e6e16589c5bc8e4c5e6e0a58985bc5614164e344b0ae34bcde4a6e16589b9bc3434793527378400824741862331316098a22c3e820b1d0af4494de10020909068483484198216809f1bc7adc3c5e32e69b1bc20041a4a091d0bff8835c2bca1de50bf287c5c3c5e1701044e830d43a960b4b0ba5834cc2e6608b30679879ac2f960c6b0f3982eac6bd20a79057185ffc7152)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb041d578c610960a4b0699822cc12660cf30fb98989af4631deb2d18c336c2e0e4030a518df184c4c17231868e821743c7a0b990bac5f0c6cec20d24ae18c34943ffe4c318f4287d3ae8631e590eec87ae2c8631709043485ea41691583185f58551c4b7d483185f5820ec489a154305dc500c619b22aa7056c57f463bd60cdb0b838c08c7e263becb3e8c7a14169d47d18fe28bba2f7a316c727288565ad7a31e85050b52f4610020c013ae885504104209990b4082c142f6227cabae8c20043a8277c10b4085dc47e6559d18f4285d3ad3a341d10f2352746180208a12d688a06c5ad141d18f758301c90c15ed1868e85b8c3ac60c630b318d4241926088305ae56b46180208a1065085c12e5a3157922308ff9c2c5a6a50be68c22842a815cd18613834742dc668d106499c34416ba0aed0f2185bd2d1a3086d0b41859d2e1a30a8305f487f62c1a31eb30bc18d512fea34c410b8457d462af21d850f7288934a4c15751841a8b21c4ff547518600834743b823fe305ca52d4679c23751164854d463e8a0bd8b1a8c2004123a17ff0efa8ba1cee2239871bfd820d2caa30c01068e82054142a2618b4a8c2f1cb0c20a76b8a8c200412561f2b069987acc2c1616b3171853946af2217febb28c7ac4109956518bff95e443fad4651868e8341c190e5de0b528c7614c0a26790b928cdf9c138552518af482c7419314251840090284f0a216810bb885954159a1fcb2d88820aaf0a317b10b8a85e3472962a8905e55414692c279e0b028c3384d2226310bfc8c349415c617ff043282d14545157918bfa8cb9acf230c0114568f2b4551657210f8d8226c19360a9b287087bac2bd60beb0ff585bac13360b9b061d878ec2e760b7b068387a1c170e08c7052d82cec148e16bb3888855043aa217092948914842d2217b514c452a463f8a0d04b948cb92c10c95291860083474b12224c11df687664133216a104d082d7487c22a632388562463b0a3022b448c7fc4155148918f6d85f6cf84150918692888946795409185768550c3de95f118f1e87a8ade2331710441879d2ee2317ff0efa8ba1ce14147118ab1878f42ec55b11869985ccc16e60af3341054c467c321f9ab188c3474589a1ee10b75877ac10361eeb05f58306c3e3609bb04bd9d382d2230c071e268dcb2e2230c01068e85b8c3d020c9137f0908443dca43e12af082fc42ea216ed050e821b41926257105ae8b4c477d94211860085c241a3a16e304128309416920bf10649831b442d217c10bbc8e8243f26088305ae8598c59c61762b7f0c5c243fe243e1063292f84169233ed0b76821b414394be18b848762418da3be9049250f863dca55e11004577862cfa0b5cb6f0cec94814238a50be7557862e120c6d0ee4885a2f3c30b090692824742ffe31311d12822cc2de60a4b05d5883c412120d090eb889f1c2b1209330b59823241a661eb304328582c3e560a590b2c8586412722a2cba70c7e6c3e0e24c114359c38441226aa1061e82e52e1c37aa10b84543863ea24f611fd68a2b417d61deb3c5053d86589a1ee13cd098182cec31fa51af4879ac2ad60d33045982dcc2c161f331c5b50d863aaa6560beb0c57f43b0a08e2b6b0c268416694d618fb69ec843aaa2dc6b2b0c7db4503a7b20bcb0c341c16b959618fb6875541799496186929f6842d4a15a917158af12fcc30cf30fb98242c41e238b6bb30c56ac17560d330459833cc3ee66820b530c755419e94a618b968854ae4c333931b6f549863b0a3162b130ce8947b8a2288be30c24ac16560d33045982dcc2de62288b230c291c5f7d446197a9893045a5558618bff85fd46c6d48618b8487874511a5840b030c5c242dc616eb0ef587bac17d61f1b0fcd8276c2a8e0a311dbd85a4413b20b491b2585bb42a8626ecbed0c200416123a250484834243ae20cc104d894402f3430c010603946843dd608a116b0546862e120c070f0387bac3fd60b9b054d828c42d220b49051288022f54316910fda8a622d543169106368b3a414621f75050e50a8610020b090690825c414b215891a4c8582ac9431deb066d9e2862e0e3bed12608aa9c19b170a18bff877d418aa0834a050c24cc3e660d33045982dcc2de66820ab90c78c42c621d511a965ec862c5a3e20ad90c200416120d250fd28d7a43cd6156b0eb5834cc11661eb305b987ccc3de62af0a290c30042ffe0b430ec28930477da0cd9155387664134236a7057a82bb43a8576218b8485b8c2c5a2ccca310c9f1c12117a218ab5875ac1a6608b30f5982dcc3e661ef313135f08613b21eb8ae10c5ffc101a1ff5040f5d08618b6288d060d8751c78017821860f85f5cd04320f114295208610ca1d9315fc540862e1216e30fcd8581c54421f2d045687fb2ef831fb10b6755f0618021735059a8265451055bc197e88fb8482825501143a54f0617d615fd0600877ac19b6087b066c82cd42e6a09a11991517061a6609331f38567062e1216e32b6087cb4115a6ec137208207411ca7d40b760c5b943eca7d410ff655b06f5821f6528a08a882f5830d1d36a09350417d60afd04fe892a2c5830b09048e856244216091114ce87b74152954c18495879ac543944c18fa0878842d0158c1867985bcc3de60d33045987acc2c1615ab0f9982cac3ad617ff1af48770cb6820bc2bda0c2facda815b41848e8c9544eaa34c2b9a0c2faca68316070aa38f00476197d419a0f8581aba83087b34c05b5062a8e7140a6a0cf5fc4a7e3c010f238551c3dd60beb0bdd85c1c6dbd71419e008867aa2830b9b117f87e6a828326d50b598cb544bc16e418b8485b8c3e5a08ad0abb8297c3cbe1f1f060e82434180e16070f7582fac2dd60d07043d8c77a988316eb0ef587bac17d60c070fcd8b882b08326210b0e5a10617ae4f80a420c2dec2ef61eeb0af58301c128e3b0cafc0cbf4497020830a7c0d6e042dce08d70feb8571ceb022a20adc0c5b9c11ae5d80a5c0c2c247d82085130808fd147dc24900aec0c571cba016d818b28831445ec1758185cd87e6c3dd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80d04e182eac4eea08b31e448ddd29e33281f120f5dc66c4e25b090afe88d54503e09790f3c9350441a655f10fc758c66f5e26370a18cc5ffc3b423e710fb0824cc3c3e0d333d60856ac193e1ff504e15a4661a4a17ff39b482f5c14f264190fd28d7a43cd6156b0699822cc14e61d4b0f999dda4c43217d7390ccce94503e5768b10cc20042ffe080d1823830c4186a08352a0cc2304458d64198bff9dda42f32576931388a07c2fae080d1f1a959444c8e213b056b8bd4c91026d410bc8879e449820beb114a82eec3f0e0a4706718238c13463d230ec1913a4e3d209330b598de741a661eb30ea587cac6a3971e98400830041a3a16810ea085c542a820c3506508752c5d0e7db105dc834cc3c7a16c50fe2821cc19e60c0b0ec582d743dae15511d34874f447162e1ca274c30041a3a08210aa08570490822eeb0bac831f415320cd520488558a9ed33a691b5b5dda63b425769b43482fac606639630beb879e47c6a0ad6b9b4d79a43b421f6136b4917c4fcd2087ab6b4da1a417d6303310428e58acad30c010ef58336c10f617071edd85504a5626d61046c505a660667e6985f59a1a2bcd3233120345b9a6161217ff0ac4824444d820bd105fa85542b4d30801049582cac3e567c610699822cc3d660a7305b985bcc2d6609090b4082c2412e257c90ac45a1a62e121f9b0b038a7aaa0d3170705238c08280d30d2505d490724df5355313e1890ea4b7824b092c608926cc3020d333780824ccae1263a9b5e490aa287530b090bff82fd43fea6bc921548e8949462090927548c4c4e2a208b31ee287ecc3ce61db10ac485c442c520bd0a754c200416120cc10ba0826c42cb232550ac48242c2c5208b30f3982f4285530801058483494123a0ae30bff918a416e617730fb9823cc1a661733045982acc126608730605824ac3d5617b3040585aac3ce60a4b06858d12c2cb20a592014964a414021f4118d48326417a216bd0aa887b0c12521f030ec982192b2530801048e82b8c2ffe16810af4834643c4209dd05e887b0c2e2216430fa98a8528c530801048e8342412127829049982ccc1a6617330ff98582c14161659052c833041a4238a529285e0a6100238b70485822cc3ce657c90bd896ec2805308010584834842d021f41192b82f42af930801058487d2413623d2905e85af2610020b092e00967241a1209090ad882ec48542168117b0824cc2c521e29069988852b3930b730479834cc1566093306858b04a83930c01068e85ffcafe278c90ff2820549592080d04b79460469d2248ea564d2c241a6609330679879ac6bd257090eb79b50417d6087b28c09dc2412dd78c98bff9b9247c6a50c90ffa965c2a1930d25057185ffcc4e25b093f248207cbc6248f117a99b50490c235e9126082fac180e2eeb052387bac183e08e306718791c3f6209a31f4983424179e0b730f62834cc66020cf305098310cd0117e49b13896c243a9d6e498bff989c4b6125c890406970845ea66d4124308930417d60c0717758291c3dd60c1f04718338c3c8e76612d908268c1a463e9305e787dc412120b730bb987dcc1a6617330459833cc18161d8b0fe5879ac1016158b0be585dac14961d4f31c4c7ec487134e8904008247415c617ff0f619c62466021605050985af43e32175327f85c62616120d25057182c94138a15c53bf8856229d13080106928247415c617ff0fa19a024164a15c504fc8284c13ba325d0b60827a2b9134b090699824cc19e6092b0f358d7a4ae127709040f8753c5ea66d412f188930417d60a4706718348ca211770993998d09aae130ae30bff8dadc72762198ad84ca07c7976241ea584c200416120a7305b9830c410620d09048487d242e8216210b148bd828a130b730fb9834cc11660cf30f398dadaa2130b09069282b8c2ffe1fb1068482dcc2ee61f73069985ccc11660873067985ecc3c9617cb0515879cc17560c31041882f0c3b862a1d316087c24125248210b885a02616120d25057182194660215450509856242ada29caa7f8c5c842d9977f190918284aafe351f130f88f8d4d7e2097904075afc6bbe2253f3ef85cfc62ffe0bf50f288bf4410617df1940f88212bbe3097931388a07cb8426670aaf8debc417d66370a2f8c30041a3a1fe5040a878d412dd71f18f3c87a3aa3e341f130f8c79e4a4e141f1851c8f8d4e1e242f104bc87564c4e27af126a088212f5e30c0133389708446aa1735059a87f04510542f18600834743fca081505c08297412de1e3504bc87eec103215eb0ead523c6f4421e6ab878c30041a3a52711f1a96dc43fca081504b7878d4aee315fd0bdd821ec692a0c7aadb8d8dc417d6087b106988212a6e33a9f243058dc62c0e154719489b5042c3a097924b8999c4b84215fd114a82362b2e33ee117e88f2da92e3097931388556451d208470b2387bac3fd60d07063d9a9c4cce325e11f708bf446d6e0a0eb538d708494e317353b5882cd2a4e309790afb589c6103631951d525f1c618020d25068e85ffc2ed21f6904f3856dc11ee1ef70ec08210411ae0a7935d893ec4732a1e791f1a822da9f6357b10fb08e652af6332991cca8336cf6826950add8d0a842d016bb18ed0976c410ee1de134a89ed0412357db1914a85d62bb6315fd114a85d64eb6309790b9b556c63cf247d0b2d8c34942ffe17030ea28c48ad363384b048e526c62e6a0b353f5887f04127a3cdebf58c3004cd621f5904d085502ed630c01315883472cd630d1d295885cd4166a1f590aca9cac614fa0b5ca958c8c8c1a3962b185aa8f94a85630c01068e9298467260b550baa8ab4c2e6964b185318d9fa89631deb05f5886dc44a2162512865c2c647263ac4a858c3494c1631e850567502c62dd61deb040d87bac17d60c1b04238551c3e0e24c12d98c338c7d2608e2a598c5ffc2fea3d86a998de1447149633193e38342286630909118b83012ba63162d049b934c684a2179eba98c7a14119d55318ad582eac1a6608b304999f982d2630d250b9282614150a1f39103482262fc63) (ReplayFast.packedGroup 6 0x1dc505e2856245fde0a12a452caf2c15b170a5866d85c1c591a52b115e55fc964daa4f68af92c902c1a496f259c70855429e4b34c32d8285962ae4b1e333d9259c963bd20be915895ec962da27304ad92c2474a4f217fea592d9f14a2f17325ae1297314d8f243258400824742ffe73f10418831442ca261012b12834cc2b561dc3150e85e0c12d61d6b0fce85ccc3d662587063987bccaf8956258400824cc10e60cf32be25689610020b09061889b043e82158904fc8c03419e55c258400834942ffe1fd30fd28d7a478c673f10f35825ac3ad60d330b9987acc14e60c730f79820c418a216512be2db9a42d0167c586928c21cbb8a1fa51af4879ac3ad60d330f59829cc3de636b6aee2c2b8c2ffe61791d34833cc3de6378b069987acc2b561d6b13f65c7162c1a2084a8e2c202c2b162474a0e2c5ffc148608b8af62c5694190a78c4a762c34943b4a1fa52e2296b128d8b0a0d04575eb1670ea1550ad62c34943f4a35e90f35855ac1a6608b30f9999312b98b0a730ab9834cc3d661fab35dc5931614e61d4b25225e3161002091d0bff97e044c8e213b25228752c1696174b04658fc741a661733045987acc1816092b040582eac16160bc326a282c7413ba0c590f10832629a8b091d1daa8c88aaa8b0801048e85ffc19e60af30b7987bcc1a661733045987acc3a9615ab0aa582cac3ad6083527fc8c9143b860abd049085552948b0c352042820d2a48b0ae3318096f04de020a12ae22c20041612088928dc85cbc156a77850699824ccde0a6b85048582c2c11661eb30f398232c186208c1061a5de1617660a730b058752c186227c30b885ae1610026f050b408242c161608b30f59879cc119620b4a6c2c25e4121d7585848e82b8c2ffe17fd0ffe8295c138615ab05d587eac4eea0d33045987acc12c20cf30ba5855cc6cba0c34a342cc0c411c258c11d348a21cc6026f011af458a163cf2158ea142d1d44437e4b510b418bcd2990b0d2505a28d8c2a90b0d250be2855b42e5178858ff282054d10b518104b7522163b220c6d0fa287f22c10b086d37885021610020c312a0c820c2de0b08010b2c82964b60a1e73045985d2c5bd55b058400830c489820830b982c7614f209530585718930cda09430585718cc04d0126d058ad18284a9a0b084b22e09b6e2aa0b16ab0f81594167ce223191af45e41610020b09235c857d4fff21da12d02834c4166217310f9887a2413ce0897052b8555c2c0231f2ad02df014a40a09d70fb08daa2a40b5805049b87d8469c57c0586928247415c617ff0bfe87ff42c6e0a7939288f9c2b00b0d250bff829e4e0f250059f3887d84610e5178bffcc34942ffe0a793bfc53fe6aea2091cbbfcc2004161253f9069882cc43d120a570aab892cc49c553f9869282b8cf9f25b790409824dc17520d252cfc824cc1a6660b12584567e669c60d25050685a7c8a1260b1040092c241a1209090699922e419e61e732b4c822cc2d02174b0590820d2e5f30d250f428bafc4a3e2626be7cc3494123a0ae30bff85ff43ffa0c130b1b8270c175215ab0fd5834cc3d6609330679855ccef7236b70ed287a1492f2365d18c451de66bd231f1258456de61a4a5c790ad287694e0f259790b0682834a3715d798bff824cc2d660d330f598752c2b561f2b1951565e6e1b2617928bc525e63a9e090d05a7545e62c1a2038b0bcc2b8c2ffe3087353c834cc14e615ab1b5b82f0c3de6378b0b8189bc2d4f30cf30f3595c22e4f3160d043b549e62d663e9d12c398342f8f364b110e1571e680f27078b63cce9a419e616f30f79834cc11661eb30ad582cac3ad63e1cb83cca11c2c1a4e510beb501e61a4a0ba9050685834a37241b8bbdcc2eac3f5608b30f5987dcc2ae649b8b5dcc5ffca9821dc2b9dcc211c2c8e1eeb0ff58341c15b64030b6dcc212c1496164b0699822cc156609330fb9825cc93730909245c83422a373172f1f1b822ba83734b090699824cc19e61e6b1af495c24ee12081ea35cdf1c4e5726638ad5cc2facd573170705238974ae5730b09069282b8c2ffe1f8504228245c125e1daf043782224151209d7053c82ea4817148b98400830c4106217411e94502e62ffe5c390b97820343ec2586104578bd4cda820beb05238349449820ce304718268c44ce0d1d349c8323c3cf271390f678598c15320b5d0f1e9f6c2d27341390f679c4e686621f71177582aba82730d1d0f318598c79f20b5d0bae8ef9aac7308531ec7598e610020b093a1c834c416620897052b8555c15ce6c390b4b970e6674a4358b61cc5ffc101a33a6ba1cc3494ecb209a50ad287694c3b209370b1b82f5cb7b15039bfec980e617d61deb278c5ff66157616071948858742e1216e310db889442ba6360cadecdc8642ffe17d70406959445c6a4881056b83494aed21e790ed08b61c7a4617910ec185b5c110a1ed70fe282a64177161d9869287a14fab20acf276c5bb6612f20b0ea76cc30041a3a72d90ff28205413de70d904b795dc4a30172d98bff97364ee321e1f04068b58ab9b370d931388753c503e5b0918199eb042bfa097905f598c64c3e170d9840082c242ffe080d13238f8d44276273316bc830c43e1226c10fa498d44427a16210b40855447dc60b32a1acca07cbab17d598ed090562bab3303311aa857f42e6a0b3505f58581c2a8e32910b0e8a3a4108e1eeb06839dac282b31f61272c825bcaee245f0a72cd05a43a9d765986928247415c617ff314c87f0c10460c230bf7824dc14f20ba927cc876847ce21f6105998347c2e66082b1819857f446aa20ff05f582cd42f3e16070fca87d343cda161ca7ccc5ffce73268690ffa8203417d6169f068f877acba817399a584834cc12660cf30fe5989c483320d1f140f857f446aa7ac1059a883fc2d3e1f950bcf91424c6620acca0ccd7a64524e169eaf4ccbd4c49824251177585e7aad330b091e44898c44ce20c350b1485d2c2b1208b3108e58a661a4a091d057185ffcd23217fd0ffe827bc2c6e0a7905d490c64e13277190f0f5c2662ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x728d8b84834942dc6630d0f96822b4195a1d85244685f342c5a70d904cf8af64b3a25090a446c34743fda0c0705038581c3dd615eb05f582dec1a0e157b05238930419c608e3106882d7479c2163d043a58c361a4a17ff31fa85f34e1b21e7d15ec875f412561f2b069987acc14e60b730ad592c242d660831397c87c14150a17912ffa877dc149e16e30bff87f141532540d0f7585f6c3c8e0bb90ec18550c2b860c9305498e1faa81b0c010b0d87d6c117617590f728570417d21f450462877845a3249d0affac799416ca2a210fcd8316c17d60c1b0b838751c149e0a992f6888132a7eb37df060058fd61a4a565505f585c1c148e24c10ec28338c11c60a2d386c8af6412561f2b069987acc14e60b73258485acc186272f9054287844b9ea0b65151082e6c18b61eeb060d825ec168e1d472a1a8293ab9eb4861060387bac3c8e3e930527593d6145a70d915ec824ac3e560d330f5982dcc2d6627bf397c82d3abeeb17591388940829eeb6575053b875bc153e158f0f3c834943c666d750be6858b4e1b2171f15ec99f44a1216d758ec28e58c4b160beb3dca595d618020d1d29da964d42ed21f690edb855dc19ee08b70f19879e4f4ea5f5505f58336cdaaa1e7d0fac5e9d61a4a17cd0b169c3643cee1e7d15ec9424412560b2b0f8282a143d0a0d33045982b6414e60b730ea585bcc3eb608db066d820c418621eeb0af582fac2f221e1105cd82dec3c8e0a5b0abd82aec2c0e67d4a9dac30041a3a0815060a82854165e08ef0af7831043d1e71f10f1983494916a17cd0b169c364f66a176f15ec87d6c11b60cdb2848824ac16561eeb0af582fac3e0a0a850f42834cc11660b9b0f238296c157616073a5ac29cc16e616f30418830c42f221e112eea522d6beaa0beb0ecd8336c3bf67b35061685dbccaa23927269a8798c19a21df0bd9ac3494e1b21e7d15ec824ac1a661d85258483364150a0a990ee7534d62e1265511c93995843cc61f290ef8564d61a4a66d50be69c3643cfa2bd9049582cac3e560d33045987acc14e60b730ea592c242de616b30418830c4e5f21f05054285e443c220ccf30ea920d2e86b15430ee9550d61a3a16e30b318318c16ba60850649520d63e1e1e793d1882fac3f36165b055d875ec3ef616070aa399f563c6617090b71977543e5a08ad0656833d418ea1f950b0a85f52bbab2a213aea87f14149d75d5858485c243dca55e105a48b5a410521e710ac487d24427961d58b8485b8c3c8a0a8f04e7879e4c5ca7e3123e859b563b0a72d4a36ac56242e2216290ba097c9295ab0beb2faa5cb563c660d250b7193d543e2608930427879e4beaa0beb066d828b4e1b21e7d15ec8336412560a990699830bc150a4b08afaac5c243f367914a7aac5c242dc666551cb182fac17b6083b0b039395482aa0c450522879149aaa2bd936aac28b4e1b14d558bff824ac1a660a730ad5820c4186217910f08876e42fee1d831e27505562e1216e3281091e54ffb14e55854782e3cacab502136a0599561a4a0ce50f3c82a3c171e6d4124308bd4c17d60c0712608291c3dd625eb06718238c3c8e1d8f05168fa4cf64a362504475c156d2ca61150f3e8238c108e16470f7587fac1a0e0adb26ca59e56fb2a158ea3cac7cb43c397b95865787c7c5442248ea5cad3f941a497395850682a7aa72b24c139dc58e56141a158ea1cad5f94f9497d959b1c945e2bb2b091f048682a7a9b2b71c5056c94654f32a160d06075e656ce4a0d1caccac30c410620b1106889b602a32b160d048f586561a3a16e30b118788c12460b130b8997f94f52a170ea34adf4543d3d7a9586929a4543d3e64950ed28d7a43cd6156b0699822cc3e663e71258485f34fa296495be8a85f343c66172d0b1682c7c3f3e1f61386c902561a4a1e7d15ec85d8c12561f2b1e128211c1a661eb3054287bac16e616b30b1785bac3c764bd0be8ac5c243c661f6304238291c3dd60beb05cd9e4562c0e502117105a456d2ca0b1f0b96825e4b429611598438f9c4c2f17e15849582cac3e560d33045987acc14e616f30b599ff92b42b0c010f1987d8c2bfa08470b2387bac3fd616eb056d831eca8c974158692822943d4a1da51af49c7942ad61d6b045987acc3e661ef33ff2cf9c46d6d5fe585069ef943d3d4fe58bb082614c30157e595ec87cac4d026b64bdf2da594c7c95be58584947942b114be59db683002e7cb1e9505ae54f964dfe5038b1f2c5834163d43e5868e89f8c455a0ad8b6f2c247415ba08dd04fc557962c0a1d8b05c5834cc2e66084b04b58e852e3cb31150692547961622210ab0f2c25e43c1d41e584008fb0410623521042891802edcb15eb058355b9694ca5b25136a51b96181a57c0bd72c34948d0a5d792f6252b961a4a15451360891d2c5cb1e79325050b961a4a17ff0be987f4c3b4a1fa5292255396141a2f5eb272c7ffc12be1d5f042b8d8e42f1d48e58fff8257c3abe6964b072c7ffc3abe25e10bc757d962b1e169f15ec824ac16560d330459829cc2de63860b5b2c24ac16560d330459829cc2de63a69333257596123a0ae3040187cd2eacb0d33045982eacd77145658b8487e6c2c0e4264b4b2d6e9457b2092b059587cac1a6608b30f59829cc2de616b32b32ced849ed1666584188a84c18a26100ad32d6c9476c24a65b99285ffae4cb09670bb3887eac4cb172f25925099669520c1cbe32c7e6c2c0e15473b10531963dd616eb1441551962e6a0b35066c82b6413421fc10aa0521961a3a16eb040d8870c3dd60c1b0bdd87c1c67261735059a87a5410fa0b5cbdd2ca11cb74b67c518438ed82974b1fcd041b5ce96c34a091ca9d2c5c243f360abb0bfd8581c6a260b48a6d2c550c56f575a585b895892ab4b0801048e85af42b7a0d191f4e8fc743faa16c10b405869612663e9d1a72834cc2d7a2124a752c78cced4b160d235255a96610e26d533e251a96d0d22cdf05f5821ec2e0e42b0b952cc1ec2c1a62a58ec2970e2854b500533e25f296b98a5b251f3890c92994b0b09069282b8c164a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23313a3e85ff43ffa37e2ba3ec28b460620ad6b23ec3494123a0ae30bff8238c19c6086306919bef418460a23053c9dcf2df7b77bd25de53ef6d2ca2846bbdec34942ffe17af1093829e43cf23639054752ef6cb7a16e2b9dec5b1ca77b0b17064b8795c16ae1e97069285ffc14f269651b23596f6192645bd84298d862f37b443d0f95566f61a4a17ff0ef58336c2e0e0a47053c820041a4a091d068e92d743cfa326b04718338c14c61e63069182d7479c20ca30f1e922f42bca17e50f378573c129e08850eeb87d841752354ab45ec7ec4729548bd86928247415c65b3d06118288c10261767068f9dcf6159e09370fb082ea4145a6d2cad9ec2c241a4a0ae3351e8304c12ce15e30f0f820bc119e08850b1b87d8417520a2d0fd883424961217730fb9834cc2e6608b304998572c2f960a2b0f3991424161a0b8d061885b2463b96a3d8692960f42d8e0b170f4b8785c142e2bd9044285b9c3e560a2d0fd8910f63d662dcb3e30560f616120d2505719637457b2092b059585cac3e560d33045982acc3d660bb3053982dcc13160bcb0b798772c2d660b0d22ee85e14108a1ecf0b278221413ae1fb10b7c5177683ba1da10eea82754a3ba3b7120ae547763c4e234b20ae507767c226edd2b328a11addbb20f11b1c959948dba62e531ca51b7610020c0105848d8e455a25665061898e543cf217590650855043a8216810b88858843e920a2d109e563762e121f2f16758791c3dd615db05fd8301ca2f20ab538e28303c3eda0c1d0b3682f243e8a0c38b5aec32842a814b5db932979743b42755d0f378347c3c3e172f280285f5aeabb37ef2cae9a57416ae795d853798972b2bb1e573e2e5a576a2ba0b17280285b9aa2bb1f6104eb90576c5ca3e39056b57976b4ba0c970f2b82d5c3d2e16e7051682834f7a15a5dac2e9f174e8ba0a6f292ec347cc4bb5725212ec28b4126d7c5d8bd78787cae4a4c5d8516858dae8bb62653ece95c9462420a2d3dd2561761002091d0af28779417ca17e50f17834bc2dde1def0b80822743d3a1e6f25ce87f52f73b1dd72dcec2ea4a9c96b9d855a91b12973b1d4b0699833cc141a3a6917af5f676170a0a6f33e293676141a0caebacec5a5cc4c9559d8b848791c3a8e1eeb060d8301c18b62b28b8cec31b4a33b170924309d08490820c0705038241c16921eeb0af58306c2dda0a250f2d87b6c3c8e08c70abd85d1c3d76287105545b276a6821596a64ec2faca0426868aa4ec20042d0217110f1082f42b13b34e92b2a5a2766a7e16e5384ecdd7ca041509d849587cac1a661eb305b985acc9e3b0801069282ea45126386b06845ec761a4a17ff053c82ea49371731d940f9da92a63b7d1d151058c762bfa7c79140f5f47617361f9b062d87bac17d60c1b042385c1c3a8e2ceaac8ec77ace149691d8ec29cb42923b0801048e85c841a321fd50eee87e72bc3b0ac726d28bc7a9c3b091d05719dcb42b3a1dfd0ffe8200c11ee17af04f78317c2e3a0a9d0af182f8c193e17990692878cc3b0a0a2d3ac2879f4c7da1f8f23f68c514114a1da52584834cc12660cf317128e1842f6236d0a3f6c56ac3f560d330f59824cc19e615731c3058fb61a4a0a390f3c98db42bf21fc5054c92db43b3e75313cf6c20041a4a4b0926829d98481420d3318a2833cc151609cb0ae587f2c2c560a6b0f3587a944ada27cd0bd185dcc3ee61733045985ecc1016158b0be5828ac18d61e730418830c4ceda776d37b68b674111a3c890b6a85a047686269cb7b6c228c131a0cf8bbb6c20043e8209e8b3b6d0944780a08a30ed889b047bc14b6d8b168798c689a5654b1b6c3494105e0a852584834cc12660cf3060582a2c3b160a6b3bdc8c514114a1ea52f56875e43f62262718e885dcc3ee608f30bc885ccc11660ab30f3987d2c121e6c6d3e36858142ae275a4be36c20043c423914b636c2e8c2a9a586d05a685f542d1a3c8928e2561b62e1216e3215693cb4108e0c4705238591c1a461eeb0af582fac3fd616eb04cd82e6c3cb617db06838791c2e8e0abb056d94e54544279ad05128589416920c930b41881b2f35b0c010b8487b943e8a743105a485d642dda0ca1344857ab6100272ad05d19a0843ee21f731b1e8abcc11661e210f398ab42e55b4331040282dc4722942ad840087ec44c4e31d10bb987dcc2e6608b30f3993cb41a460ce30bb1858b413461d9f1e028f1b44d821e21100a53cb6f0a251c4bb96c247415c667cd0fe18208c18461ef7053785fbc2cbe1f5f0b4f878cc3b0a562cb696c34943d0a1fb125849e1441a1231d1069985dcc45aa17330aa28562c2df1412d86968f45cacaa2a2105f58bd4cc8c1562d8692968b42f9a60b12e98568b61a4a565505f585c1c148e24c105168338c11c6502d1510921844bd60c070bcf87bac84a21e4705428fa4c145d502d86928316c18361d471db58fa4c2f3e0a2f054290942cf9b08010584834946c727acd045287a943b4a35e918239c7943cd6096b0ab5875ac18620d330b99822cc3d660bb305b9831cc16561ef315ec92994cd9a1f090fa485544ad9b16212f9259b36100246d505845eb36872a4f753a6682b942eca42cd0f3c8213a859b1e790f47822dc2b1e404d332a5d336c9ea0c010692878ccd29a0b2f0477857bc17020c410f47877842c361e1b048d87bac2bd60beb05cd8791c14b60abb0b0397d5454427b210be685dbce1b22bd92848824ac16561f05054287a141a6608b33a5a5a536ac9a0a2d386c8af6412561f2b069987acc16e616b3397c8333aac9b5a4d2626599363d0a1e4ea326c7bac3eb61758ad26c28b4e1b22bd9049587cac1a661eb305b985acce5f21e4ea626d7634e51a0a2d386c8af6412561f2b069987acc16e616b3397c87c3a809b0b090bff85f342c5a70d90ec78af643afa097d04958b7641a661f090ed8829cc16e661010bb882822bb1b0c01068e85da43ed215770ec0821043bc2161b048d8346c3dd60beb060d82e6c2c0e5f550b6d8a884f64217cd0f3b9c3643cfa2bd9284887c142eb1) (ReplayFast.packedGroup 6 0x15ed0554879c4181215b105d88bd82f8a71fff27c95714e1a4a1fff26098587c2bfa7d130afa82ea42ffe1fff0ffa8227cd6c617cd0f1682cb42b3e6b9327c9c5e3cc5ca0beb0fcd8256c10760ac720895ae4e1a4a1fff384982fac3f364c313ec9c7ffc3c1e6d938b8482b8c3ffe1f45122682d243e9e1553041487ec4c9265a931f3883424b64248f105b985dcc14260d330b9985c8c19e64762ad49c2b8c12661f332050834cc1166166105d08774413e6156b17b09321414256493842591704bc617893869287dc43d8a3d710b045c24e1a4a0d1d0b7187ffc19b61d87052397f44591a0cd90fe783064150a1f710f6290c4c13461763062997c42862755e506925f44e3ffe79130bc7983947dc22fd110789144e7ce241e4bc89d8b9417d61f9b04ad820ec158e61138fff9044e3c1e7e138b8487d14489a5ce305a48550c2bda0cd10ee98318c3b720bb90554877642d320ad90ff887d6c3dd6099aa609c34942ffe1fff397187e946bd21e6b0ab5834cc11661f331db882034c98a64e5061698b943c1e159f05f582b1cb9c57be38f6e9d942b7c70b09048e82b8c15921d930b8890f8e3e0616dd15fc5778eaa8a2646b6f1d9b343e121f492b6695892cbc717ff0ee18760c18025ee305dc85644564d51e38418830c42f221e112f71c30042ffe0bc30ee18240c3b060c3905dc85704d6b96ae3a1718349295c71f61386c5cb8e1a4a1fff051b90b8e17524ce2be71c7ffcd9c55ce3ba7189132d9c70a2d051b5338e3ec26d54ba71c218cb6c554e38fff9ad8c113d44e3b87185ffaf1c70d250bff87fd417526114b871c7fd4ad4950e38f3c900c2c1c70d1d295885cd4166a0cd90f4a9cac2eec715450ed655d8e3ffe1f4eb3b1c7ffcc3c9476385458562c63595b6384f69d0d2d6c75d6312df8761490ca1fff0afe98794c4c55d638f238551c3dd60beb0bdd877ac2e0e7260bcb1c5c243e520bf0b4b1c5c242dc648630622829143c6615fd0ec292194c4c60ce53c315598e1a4a09cf0ab187b143ee216050e9e85b3416320954b131dfe8c2f760c7b053d87bac3fd60c1b06838591c2db63fa2bc31df404a4c158638f1e85f642fed4863a83183394b3815063a0319b904f5814063857296702ff470c01235185cd4166a1eeb04ca87d6c2a8209a1066c56e8e2dc61fff0f898224c2abe4da30b7287d9419ca53c128105368e3c6659a2bad1c20b4a0a2766131d45168e2ffe0bf52b725668e2bfa49a2b4d1c20b46b2549a3bfa89868ae34717ff05fa92e52c34746e5256a821eafd47081d0b7287fb2dd4756a3060353a8ed13a52a33d6055a8e3dd616eb140f51a8e2dd60d0718ef56a8e2ffe0bf53e5252a8e16e675650fb954a8e19ca56c0b151c7bac12f542a385d685a5418e95ca38fb69a982d94717ff0afa87fd4d93954a384bc85f9ac947154705f59028af14716e31f119028ad147091d0bff82c747bc950a3858487c24558940a38ef58a07ce1495f2384008b5b412394f23851082262ee47080105849248c15020931069882cc42d120d17052b8555c2d2e7d238573828b4ae4a3005109e5d48e180e16070f7582fac1a0e1e473491c291c4ef54923869285ffcb37a0beb058d8276c17b60abb0bfd8581c2d0e15470563937f4108e0c470b2387bac2bd61feb0b7582d6c13f60d07044382b6cae061e7d25e185b1c162e0c970f2b82d5c3d2e2bd9049582cac3e560d33045987acc14e616f30b59828342b2e0a792b3252f0ec7860b850f939ec0ac7876ac30b93878bc3b5e086f0b978275c57b2092b0f95834cc3d660a730ea585acc76e20d250bff829e41752083135ce82004115e3565051687854124217d4b561dba0ceb0677430b7185b44818646030fb683074e18615d906079a30c2cda311305298844ad187260d115187b92e18716e329d2936944cd140c3855a945e2fe87091d0fce87df460de092abba1c3494123a0ae30bff875f4dc860b9d0fe18308c126e0a7905069180c2d3e1f6d0f0a828b4183a0aad0ac682f2c2f960b0f069985ccc484e09330679859cc70c20c4eb721c3494123a0ae30bff829e4df061d9d0bfe87ff410060c030b1b87d8417520a0d23018327cac061f6d0f0a83074155a090f1e958e064484e16cb058887e3c1a662d39174557e0eac06636cb7c1dde0c3bae4fbcbbc1c20041a4a091d0fb082ea4e70615e50ef28de7ae7072bd91b1c9f854c72a0a0d05079180c3eda2426bac1c200416120c810ff08259c2ece15a724c1c271c57b2092b0699829ccfd070d2529be85ffadd070801058485ffc3f721e7904bc882143afa097d3a41832043fc209670bb38271c55a26c8395ec8f74414e574838587820041a4a091d2041857943bca0be50bf285bbc2e027b9ca041c243cd2ca263931ca5bc0e3d6616b31db09ad92ae077265258182e14f6070d2f05379def43e5d4b03869285ffca77a0a79048e9b40c173a525cb681c2004123a69030af2877943cde1dd70fb08de7ad207572537019f014fc065a7d337e85f5afc07172f0fb08275adc07560333018c4842e5d5603a62e8787acc075a7d31325180e18020d1d0b7185ffc1686200b0fb6978742c260863060e915943f5a1e250ee985dd416ea1e4316b48773416ba15f104f882934189a154105cc85fa42eb2153d04bc8560acffb1e6b04b5855ac1a66173304598582c14160b2b0b2c82964458a491d064c537f62dc673bd397e87cbc2b4e1e6f068f8787c2e5e17d7237e8324c1a4a16e30bff829e4cdfa1e7d22de8338acdfb50053ace51bf610c608e30f3e945e4466242a4b97ec2004123a40fd0af28779417ca17e50553878bc1a5e16ef0ef785c04113a1e9d0eeb834942ffe0a792dce503f610020b09069285ffcc6fa1fe104b385d9ce4ca2bd904e3824ac1a660a7329bec29e455a1637d86929d9f4170a1daf04378275c145a57250f3e8af6411c6092b0f958798c1a661eb30f67829cc16e616b305428edc4f639767db23e879f4f2ba77bd2b92969f61a4a17ff262e829e4145a4fbcb13ec247415c6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e11066b973ac2d8a1fc50f6b9ebae2dae0d2504428cc0410ca53050f819e80411f20804ae75de3ac3dae0a9936a58231490620cdb35d55e3ae1a4a436b0f72822ec19761eeb0af585bac3bb616d7044294c14d6d60865198082014b7c608f93d005adae16120d2504948571462d61550a1b5c2c241a4a0ae304a285b5c110a08650494857142b120a130fa4925ae2e464ae4b8b5c5ffcb4ca5ac52ebc8991c42762779153a82f0c3b8664c50bc8830c41696174b066b8760c1a6617330459821cc2f6617cb051585aac14965be334d59c1ac17d61707126097eaae0d7083b05dc82a643dae53ab0b6b57eae3bd60cdb3172936ac118a16d729d587b5c15326bab902685d6417d22d18a9d5c2c241a4a08850432824a42b8a7ac4a6d5c7b9411760cbb0f75857ac2fb61ddb32f15a6ae1a4a16c50fe2821943dae08850b6b5faae1a4a1f6105d4828b4cd565ac5386c59aae1a4a2bd9049582cac3e560d33045987acc16e64b090b7985acce3961da535b282d3c141a74cd32ba5e2ae12560b2b0f95834cc11661eb305d9829cc16e616f30b599fa0cc4560c30ab95c34942ffe1fff04af8757c2cce0857053c8203491ca5c2b05e9825944b7e72e30aa38af6417d6092b059587cacc5ca0d33045987acc3b420bb3053982dcc2de616b3051b9fa0c74d2682b0618830b42b3e422b0fe782a14c4573f953366508ae15321e631026570ae1a4a1fff381582facc5ca1da1051b82ea4b0570a2d3415c34943ffe67cab815c34943ffe0abb056394f2c18ca47cb1f7f87d84175267cba6189e72a8f971fff051b87ffc185a159f2e718783aa7971fff0f7287f143f9e7ce30fff828dc1a4a1f6105d482a14f3974779258488014e5c549cb8fa79c72e1a4a1e8513135872e2a9a7722a0e5c2474121e0b0f0fce5bb2e10020d25048e85ffc3ffe1e6904b4855a43ad20b690ee385f1c3dce15e704db82edc12ee1d770bbb87ddc15ee16f70f0082c04193a1e333779879f43b0a0a791bc2834942ffe080d33a582ea43ead674bb48587cdcd5165ef326799712c3f8a1f573f2585f34da96094528055b52e18021ee514ab822ec15761eeb05f585bac18761e3b317285de42b827cd115135f92e180240b1322587b94a4c22957045d82aec2b821eeb05f58550418761e3b2a8587bc4f897177915135712e2d6e1f57059b96a2c8896644b84a29c02a889717090b719762c17d61f9b0b2d82aec2a8e1ee50b128289419263c4b05a4829b42e92264d0699829cc16e60c310f0887f243d621f6d185f83422bb170b090b8485c1c148e08e304d1828b4cf661e470ea387bac183608bb062d87b942d8a0a252198820141692157105c585d242e663586ad45c5f349e156a8b86928799454421fa9267987d5c1736179b0fcd8316c3dd615eb05f58306c108e093b051d85c1cc5ca1d4705169542c2d6e0a8533d993c2e2c5a16770fb88242416e617730fb9834cc2e6608b306798762c3cd6158b05258be0c6bd25305065b5542e18020a990bbc8241411422a18b485c3494cc160ca526799f82c3ead410ba70583492fc170d25065b828b49c171d450fd88c2a44d19660ba67997bcc16120d2536f987d5cc0161ec50ee285624196e15b1067c8262c2b160d330b99875cc2ee65f250684830b42de1700b85169402e82e60cb6b005c2c24e3ca083106188fb043ca215890fa4828b41a120b730fb9834cc116608730445879ac14961f391af48ed7adbe70d25057185ffc19e6200d069987f4c14e6098b0425856ac10ca0831059c8d7d42b855ef392ab83492dde70d2511989c3cc114a1ea50ed287e946bd271e50f35875ac1a661eb305b987bcc406674f32679c7d843ead74f3841887d5c16120a2d0484834242c523a30a479c28b4b0c170f3b33987614406655730be687d5c1a4a6d73055a87d8417523957065b834943f6241730684875142a8a1773121f85cccaa096d73863b87d84b0c17573854285adaaae71f57069282ea43ec20a2d1cab9618418ee0a0d3f39585ce2e0e6922a0b9c7ec4bb657e73ab2a8bd4c17d624c105239a744cf6566738bff85aa43cca0b650fb28339454421f5705cd85e6c3f36085b040687d843dd615eb05f587fac3eb615db0fed877ac2e0e0a2d2c30831dc1a4a24c11cab9cecc166e79951df659ece11c60ce313bd8268c7d2627170b3b5cecefb661f3716148d2fc196d7db3a6d982cdabb670d09145f833e29b670cb70fd88342463a21f730bc8822cc175665e2a4d9c3424e36709090bd88e292c367084d3bb1827e2fd670ae30f719a28add676965050687a7aed67696539ca55aced2ca2498b359c5884181146b3840082c241a620b31361c52ace11760abb0f7582fac2dd60d07066d8b13491494cb39f38859841742093317b0834cc14a20bb3053985c4450f550b38b7187ffcd6661e330519820cc18ae0b770ad78217c3f9e161f32518324ad6671fff0fa78285c156e174f0f278293c3a9e172d2699d02c4503d75338fff9e4cc3e9d6533866c8c7a48ca17933ab198753ab2675ba3054f5a4ce16121709057187b94f1460825054982d24142617493b19cbc2c2b115633850b8333c2a9e0ab73619878cc2e5a396310b182fac424e16070b0690552d86716e50b968e58c17d61e4f0b0694082f06717170edb82cbc195e090d0b969a58ac06717ff0fff9a74c2bea1ff52a7185f343c5a0b2d0acf93e4c3ffe709305f58783c3f366d92b1e9c212c14960d330459824cc3ee659d2bae9d0284b526166105d0876c45ec159d39f3893c72d3a77c530584834943ffe54d3069987fcc1316084b22a98f9c42cc21f330659822cc156616f30ab587a2c6bd208650ee287b142b1227cd0fa7856c44d4d54d385848349415c617ff0fff824cc19e60a8b0495879ac8a2635e90b39825cc2ae671e50b9982acc3d661dc50f6282f142b16164b0fd5856244f9a0a130fa78c6b42b6239f30b498f1842b8545538b8487ffc14e60b732584820c47d8217cd0f0785e4410a2258b1cb187d1417d60b490fa78256c489a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c612413c22f4d60d70278692824743eba08dd178a9329410c96fc78539879cc1a6608b3049987dcc797e59d2ade3c7684d98e098f24e39571c14e61e730699822cc19e61f732d239291aab8f0c3104188fb041a220b1104288bd82938f5a4728bc8f2fca19161c7848e85ffce7e20a430f28820c414e61573069987acc2e16088b0f3587eac2db241c51af4822f42b861f5d3fa15b31e2e124e47055a9031cc396752317a9878742c3a24c10636833b4fa3a0b48a063d7d1c797e5724afa3c79f4f68d6f478fb9822cc3ce608310b2883144ac497b47a8bc8c06cffb2253f2430922045ea67e4905f58281c3f623cbf0add82eec3b0e0a470af583424150e1f730459879cc186208310f0885e44e33a4284a723c207cb48e0c1f1e5f9191e814245092ce95691ec39675233d905291e797e7820b923d872cec4152478b838291c59d63cbebe23c34943b4a5b20b623c2004161217ff056a880cca90e4f870ff09c9942efa2bd93a43824ac144e0d3305399fa0c5c694f87840082c2484b64786b3c3c28b4cc0d4787bcc387684a70e5725313e828e4e7f553878bff85df457b21f2b0f5985acc76e2212b31835561ec3961e63115f9ff62f30f17993a439c61ce8fa5724b8c3c79f457b20b2b0f95822cc3d6616f30ab585acc6bd2392b3183883c4850e5cfb1b1c9ad94beca6395262650a1e72c60beb3fec973ec6c726394ba43c28e4c9f5548784b38295cb60e16372b019cc1c1a4a47ed3ced8c514e9b61da5205093c7496121f730699822cc19e61e731c3056c1e3ec21636b583c8fd450554b07b48385962e60f73fb0fc754c1e8c427c60b183c58dc15ce26393ecd82b5ada0f0d2506168767c3b2e0ba92e7d85c7c141a4e1cb483d5694cff94907858482b8c3f0a08450b938245c2b6e092f0ed79a01cf40e172eb303d5c943cfa392abd03c5ffc101a7e0339035281eee460aaeb903c349413ae0ba9051695c9457b2092b0f95834cc3d660a7305b985acc44ce49b8b403dda94900f1da12ffd98c74155d6007869282614105a509caffdc3494503e40b110e18275c3d9e09a305d487dc4150a082d21985cfee2f3274faa9fdcc87c1a3d63fb8486940e287f71f613b965f7ee156a6962aefdc77a413225350a6fdd138c7e8a092b059587cac1a6608b30f59829cc2de616b33f92587eedd961fb6a0fdc2dcc65364aa2af7dc218c5f8e08e312f9827eaadf7080105849e6f41212157105b88cf1a95f70d250bff829e4b4ca2bd9378187caab9f70d250bff829e4d2c974fb8ec2993eaa9f766b30aa8593ee1a4a17ff0fff960ec2d5216e50f3282d948ef6095f0eaf8599c10ae0a790406828dc3ec2582aa3bdc29a454421fa905cd85e6c3f361eeb0af582fac2bb608470fed824ec3bd60a3b0b8398b9449821da12a85979eca2f5717b8b169f472a2f70d250bff829e4101a467aaf3dc200416120d3105988295c2aae5c5aa33dd9aec2f9a162d0bf6936ec138e1637049b820dc3dae6965239d85ffc3afa097d15ec824ac1a560b2b0f95834cc2e6608b30f59829cc1316084b0555856ac18e60a0b05c5826ac2de6156b0b59820c4186235e935b29f1b43c220cd735b59ebaa9b770d25221d93874c376696504178767c3ee20a8504848ec948a1161bb86928247415c61fc304118308c145e0a852e9859aee78427d1d04718348c134660bb385d970ec123a0ae3221d902ec2b3a171d054e82f8c3b3e75852fc1902849e3a4509064f5c2ee138e1637205d582ee145a4ba4a05dc3494e4760937041b87b5c2dae0885259d91ceeb58a213b153a9478c19ad4b3b8584834942ffe097d15ec824ac1a560b2b0f95834cc2e6608b30f59829cc109615ab06398282c171609ab0b79855ac2d66083106188d7a4d6ca7c6d0f088335cd6d60865168e85812e477091d0571970ece8760c232816570ee1a4a0a850f428293ae8774779258488014e1b1443b8bb38e78c59f1583b840082c242ffe16d12b95878ccafb61fe104b385d9c101a4983393255f6e1a4a091d057185ffc89b6159d0ffe8200c14ae171d054e8578c17c60a7904069580ceb0a1e7d38ed858daf3b70d250fd28e9a47a323144b8edc34943ec20ba93d6d92c241a660933336d858b4e5b61d9eb36ddd36c2a9a5adabd6ddd4c41a495adba584834cc126672dba16d93c748a1279eca16dc57e43ee22893228497e0c193d74db8ecf9d48c92467b20a26dc3494123a0ae30bff9c96c3f86082306118288c2aae169d053c8203484ba0d25049b87d84175250b12e9892c24ae4a0d330f3e833cc18161d8b0fe59396c145e72ad04e28c7042e92415b0bcf9d48cfa3a49232ace9d88282b71f7105668be0c2caa1f18a72dc2a64ccb61e6326985996e11c608470f75830ec3c76177925485c96e10020b09322d9096e1a620b312e2dd516cd8b70ae7262dc84f4600a46b2aa2dc28b415cd645b869285ffc14f27d9aac2dde6f43b6233caa42dd8b9477f60beb04ad820ec15760ac712268550ca635779b8b04821945c96479b8571830147ee615a334518284ae7370d2505429c6ccf8c1439b85f59f192fb3717ff04069a594fd56699b0be687f5c9f7a48613a9192e92d3371709048e85b8c2ffe1fff2e8d8768476c262e5049987ccc2d660beb0699822cc3d661f9b0b2d8256c10760abb0aa387d1c158e0bcb061582aac2b56156b0f958d7a457b2572505e18770c12061d830feb8335ca636162505128324c16920a93103685d24910a1f030ed68348cf7c5531b8f729f84c489a0b631c065746e1a4a691b0fd28e9a42de608b30f9982cac57b25de2b48dc30043fae701b2b92879f457b2092b0699829cc10620c310bc887844508e0cd72096912c4ffb2229517a99218491020beb28718281c3d360bbb0af59467414b61f452442831b413822934b80dc5ffc2c5a083738b5879f43afa097d15ec824ac1a560b2b0f95834cc2e6608b30f5982ecc14e61ff304c58212c17960c2b0555856ac18e60a0b05c5826ac2de6156b0b59820c4186235e935b285e44f8da) (ReplayFast.packedGroup 6 0x81b10e182ea43dd615eb060d8268c2bb617bb06038211c2b361fdb049d85e1c3e0e0ce339079743c14c60b5d0b1e87554a3015d0f8b5782fc4105a40a12ce982dcc1a661d8b04a58332c3f966a0f2eb29183c19ca1e7904ac85874151e09050f3689e24acc5460f868e8eefc79c25862b507c5ffc3fea57a6b907c34742ffe16a305ae87ef418fa087d28c085a542c9a0caf0f0e87fd419ca776704dc82a3ae01f08e3042387bac11f609fb170c57fde45863d6b355c53fde54425021062d82fac1836170711619aae43a8e0d23134f9a2f4129d43f7b84e9eddafbef08010692824742ad20b6904db82ea42bfa281f318e85bac3bd6081b0b3b87bac17d60c1b04168211c2a8e1f0733d955bde10b2160b0f05834cc2e661d8b0ac585834feee75573a7b831dcf2ae0b370b3c87cdae9ef565517a982fac672622c3355c8bbac134653710b3b85adc3ee22f82bfbbd408417d635cb355c53dde2bae7777a3bb95dde5442375f0fcd51dde2c1a7b7799d28a07ab6ef1fff0ebb856bc19de49771af4879ac2ad60d33045982dcc3e667977051b595dec26e45a329f35e5de3ffe631d33d38567a92ef0d250bff87ffc2f3215fd140f98c74146e16eb04f5877ac816221c30acf82ea43dd615eb05f587f3c134608470bbd87fec2f0e1f9b0fb8820b419c6090920509d984c7a60d2305b985dcc3ee61f4f069985ccc116648f10fd8821cc19e61df3060582a2c3b161fcb04058562c3c9617cb0bb5879ccab6e089f0ffa8dadaab6f1709069285ffc156a56b70606942dc169208291a908551410ca31ad38c498b0419866388ab5bc5ffc17ea61c7349b5eade2f760c7b0f7587fac1a0e164719c98bcf4fa6d7cb7869282ea4e3456cb78ef58dfa4b86d74b78ab88878aa96f76e5049d592de2e0e4236a25bc316c4b160c1b0ea3896fa916f1fff39718587aa16f0b090b84834941a3a0ae30ec485d242b1209c506788cc04142615532a42877b42ac6179105aa87ef43de97d37868e85b8c1a0e1e47183f5d4de1a664536aa9bd8c04ea0247a6a29bc22cc3ce65624ac9bdc4dc16e56937a58483424e26f0d3337a3544de3eca531cb09bd745c2ffd4137869982a2afc6f091d05719d35c173a179d0fe18208c18460a230ff185d9c2aae1f1d316b980dca7f54237b55c8fa4c45855c37868e85b8c2dd6081b10e187bac1836166306318211c3e0e0b5d19d18324ac06f17ff056a82034126e0d2505d487d84e5ae0d250bcc9d21c145a0c4f2b929571c3cfa0a730b39879cc1a6617330459824cc19e61d8b0fe58202c3ee6174b38e59bb5c2f3e5587051782a14a6622510b76bc2004d5ae16d50b2a85a043dd20d110bd88af8ad5af08012e6b82b32e5af169f05069dcb2c5af3737068f99e1c126d5cd78bb88b7a42fa94cd78fb890cc2e9af08010692824742ffe7557232b827942bca1de505f285f94154e1f170bdb878bc2dde1701044e87a7414f27d5731fd834943cde214b0eeb82ea43ec23d5ebeabc34942ffe156f0ffa8ca7aeaaf1e690f5b82edc643e61fabcabc34942ffe1ff53b52876843eae0ba904c2821642c16090b0699822cc19e61e731e5b5195e1a4a17ff053c9295ad4af08f739835295e18020d1d0bff9241cc12e1fe5040a830542d4e089704f79c15c2bea7fd905f5821ec101a6884b82bd3e5cae4a0bd70516825bc2c1a49813fec53e5e3cfa48973fec82fac10f60a470b1a8238c19c6096f06918af6412560b2b0f95834cc11661eb3053982dcc3a960bcb0b7985accf52e1d6f0b848ed8474d20831061885e44e84248410f08833d45b222920bd4bc7854b92e176f0f318773c17ae0a2d1db8883c4e7355c97840087f3417ae3b710bea859542d0217b117cc87ab4109948978506875bcb9f63318b04bc30041a3a59170bb487da4178e09e7047b9ac5c8e2f15f5393c973ec74316b17846b9f45c10ee7db10f3e828b4ae497d178afe9f6c2ba2f1ff526fd5b45e18c60c2506825d45e139a17950b1a5945e144a361ca28bc23142d0617d8ac8bdb11cb9ce15f53fec82fac2e0e0a47069285ffc3fea50390ad385a5c3c3e081f24308301c3dd61e470beb82ea4d7ce5c170f429f922b82f17ff30b989304fc920c1f04718338ca48e649324788348c7d2657253e238d24c179e08c3066182dcc2ee60d330b99833cc2ed6718921825af9e3b423962a5f3dd68cc00e3f44a9f3c200416120d250bff822943d4a16c31af49c7943cd6096b0ab5834cc2e6608b305d982dcc2c160c730f99829642cb24ae7201497c94198216810f1082f443e92549ca573c200416120d31059897c9285cf69a31fa25f39e75a20908ae73cc87cf54d6ce79a6897c9299cf0d2504c285d84c6025f25041882dcc3ee60d330459821cc12561e6b05d58fd1483f66f24a7b3d729c1a49776786928247415c617ff05d49d054fc2a78e337339571c7ce20933059987ccc1a66173304598212c2d9615ab05b58322c2de61f0b0565855ace04e16d91e309209cfe856e67848e85ffc14e6167304b9855cc1a661733055987acc19e6170b0665879ac3d96176b0b2587eac2db270271e309fd0c2b8608bd0b8189a3290cf0c010fad826ec2f760ad9066c877a417d215410bca8d3faaf4f082d232359e9e105a4f1ca3d3c2c249bf617613180830c410626f011af49269c7e8a092b0595834cc11660bb305b985bcccd9a26c10fa4882fa934f0801058496304e74a4f250b058782c1a160d330b9982acc2f6608f336f15ea9e1a4a15a70b4b8787c2fae0ba90bcc83494e94e5ca785429b29e3d0a4ca7a8599d4cae94f5bc71cb18962c42c60beb0b038551cffb27247337e8307ca2f27e153a0a9c1541346097537138263cc64e53270699824cc19e64509252354c9e797e4b08b193c34947ce2166105d0824cc16661f33142a834cc2e6608b30539831cc171616f32df28303c54da0bcf04e28f1b2dc4f091d057185ffcdf8e55c71f38824cc16661f33069985ccc1166084b0b65856ac16d60c8b0b7987c2c1596156b0b6c9c09c3f3a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdb0f9d8238c5dd655b10ab195d3c3f7a2ae2a23fd6afce9ae487f107396efa90ff080105848220419021fe104b3989c4138e57bf398e8569aaf7f17ff04069fa0cd9067264addfd1afcab7e0ae721df970e42fad63bf93528ca42877f17ff0406858dc3bae36390f3c82b5aab7f08010584834942ffe0ba93d5f820343ec25ebf0540834c4166269eeaf5fd36141002091d265f857943bca3b9ea35fd70e4c3f57abfae1c88212b57f16a906728a884a0420c5b05f58306c2e0e0a470ea3912fa997f17ff056a82034b9f643faa25fc20042ffe3c21225b89304c2e60d230ed090fdc11c609a31f4996cfcc3f64d3f06408569c101a443aad9fc2c2415c61f85042285cbc13ae0aaf0f67982ecb8764cd6a69fd87ecd27e16370eeb85f5c5c6a593fba4382b5ad27f0d25057185ffcb8765ddf0f379491c179e1d4f060f85a5c3c3e63d30fb89700491e21fb13e239a83c814276611a4982dcc2ee61f73069985ccc11660cf306058762c3f96080b0ac585f2c2ed61e7333ef9bf7cde9e6388b7efc5ffc11860cc338c49a022cfbf0b0906929b39cc93e51093e368f1b4164a092936f296894a3895ddf8400824742ffe60bb04069677c2bca1de519cf5677ebcf64e1d2df7973eae3bf16d12d6f876142c6e0ae72e7d8d8e47842506905f58571cacaa6285217756b7e1a4a1f6105d487614eebe0ce537af9b37c3ace4f5eb66fc30042e1216e32e7d8d8e4ee5a16110bd38589ca0d20beb0ebd87dec2a8e286d33578324adebf1ec727afcf08485dd775f840082c24c6be0d31059887b1c14ae4c5b283490e6cda0d635faeaf8759c9b0a6c46aeafd73ecee5a17a739a0941a2aabf0c010b849647c12620cb1055885ac414921e570ac087a5cecbe5e5f86929387c130a4beebb2fc76142bfa6ab9067182fac108e0c470b23879ec3ef61eeb0af587fac3c7609fb06838756c15b60c7b0b73834941a3a0ba9358f83394142e1e8525cf82ad4eece0cb5040b9ae7c3b421735056c90f94127a0818b5cfd728c9a3d4b9f8bff8565cc1c61da10fd88b8fc172e082d1e12923c4bc624b092d909d98481420d09069985dcc3ee60cf306058762c2e6608b30bd98202c2b1617cb051585aac3ce60c3104189927c102e689f15139442417861e170f9185c8cb7c6363eb24fc200416123ec1042899802d13f0b09069282b8c102e7c6d15138785c3ee253050b0282c942b8a092936f28284c92d61588b58fdb2741a4a0ab5065a9d47c3b420a170f4290d849a3f6a0f05cb5d47e1a3a1735059a9528cd03e5890ac8fdc47c3d8e43ef0b4b5c47e1802170935f7828443ace761f0ed35b87e10720c26a70fd84dcd081761f8ec2857f4d5720ce305f58211c2c8e0bdb0b4387bac3fd60d07056d831ec2b8e0d1d3ff783394a03e1735059a83364d03f0ad9053e824f416b9501f86929807ef9de1e8504935ffbe65224fef37f7d4d042f4d4fef8b7182ad47b1e1e530613825e453455befb5078767ad7df43ef39f752fbe9dde0d24b9f7c761478422085217750fbec54a1f652d5c94082dbdf1e7904bc9020aebdf08010584824c41a620b310f639a7be14ae7d22a4f7c2b9c2c6e4fbca8f7c759cb9f60a0d0bd35fbbeddb27e36af77c55e4e9ad6eefac2d8af629ddf0ba90bb0954daaddf0801058483494c26e0d3105988340419120ae705d49339a85df2a213a6b5f3be3b425cef860085c243ffe698f0408830441422161104a485f1c3d4e1e6704c085e04171208490f19858342b8e15fd0b7196d3cf99e6e6f24b78341c2e0e1eeb05f5826ec2f76097b06038211c2a8e08e304318324c10a60ca32ad79d45cfd45496fae51875543eda177b3807857ac128e3b6ab737c349410ce082d0bef9028413fe16ff047f82ea4d41e67a70bd382dcc1a66170b0665975942bbe1d7f0b3f831fc3f7e406f0672879e490825341365791abc637d406f868e85b8ca65e0a3936579e6bc8d5e22c305f5875ec2a8e0ac729a087994ab5e0c930576895c419ea0b5d051a820f414e955af8b718214c3f261674bcd7c2dec2ef61f7b0f75857ac17d61f5b04bd8561c128e175b325b9c8c43d4666afb4688309a8d5f0d1d0b719acbcf65e0b5d065187a54107a0c93053a98a8c3c8d6caf8b7185ffc16860d07058385c1c3dd615eb05f5825ec108e177b04c38551c11c66b2f3d978750c19260af50429828d418e97b2f8b7185b4ca29d6b2f868e82d543f7a0af4a997c589c3db21edf0adf85afc117e6e2f068382c1c2e0e1eeb0af582fac108e1fdb0bbd85e1ca68208e323e887994ae9d6e2fba178791c128e15470f75857ac17d608470fed87cec2ef61787116191f4450da574f0ab18250c55c5742f868e85b8ccd9e1e653fe788b0c17d6083b0fbd87ae450da1e991d495ff3e1a3a16e31f498249c164e1fb10fb898f3c17d6083b0fbd87ae450da0c7d1d4958f3e3d361d9b29fa82fc415be16df0b1f82cfc2a7e1e3f0f9f830fc147e0abf066f820fc137e08df05df8274410fe1ddf053f87dfc12fd66cf8b7192104761a286d05038324c2bd608530fc9855ec2ce97ccfb55c8338c17d6084705ed875ec3ef615470f758341cb9460867069282ea4d41e17a729a083394b9a16f4f8f6290c1466022370aba7c347450da1eb9063e8558ab69f534f193582fac3ef65ca2a9a7c5b8cc29e0d07058385c1c3dd615eb05f58211c2ef6154704718338c62fe0aa306499453e15a616f4b0a7d563c854617a7068e85b8c2ffe61370ffa9dd9c7c9e16270f3c8309cf09e0aa30b519ce3c16ba22c30f4c82fac107615470adc87ae413a60c92bc27daae419c60beb04238311c17b6083b0b438551c3dd615eb047d85a6c2df61f0d063882534534625a705b285872e71f0d1d1eb585a8c128e0b5d0af587a643f7a1fdb0adc5563e12f61d7b0f7582fac3c8e5ff6b4c7c5b8c3ffe4e8f0f19828cc106615af06498dd7c2a8d4e8f8b8485b8cb6ee4f773efb9dddc188a0a450b22879141a5e0c490f098244c2c1a0d25068e85e642bfa281f0b7085bac13d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf21050fb82842c1ad0c106038581c3dd60beb0b758341c10f6c8a1a958a1e042e6a176532b4856546765e0a1ee10824343e3e61376890830db7e4317090b71a6c84188a0a450f97a3c862f320d250f19b6c842b4afb214390828e576418721dde08575bf6430a692fa86ec87384215d6ed90f2c842bad9b21c490857d42c1a8b20e590e44855b818b21e490a1485fa421e330ec29195c610a17d77d10945e3fa4316a90b7287d9419ca2a210beb87e6ccdfa0beb0f3e944dc72c60c1f0ed09a83ca2f18521869287c15d2420ce52e5385f5bd2431e3338e29f8db9243613728bc624862f32f1218ec2b6883624317996890eef0522430a394d107848618020d1d0fff87f94102a0b2f047782bbc12de0bd70bccaef054c421d6f0486878ccb13a5180d310c3495f4421e850aa77e8862ffe1ff53bb3768863c668c00cd10e9f041a4a17ff0b6882ea538420c5f411087fd4eece1f0560108583b04431f1f04869a58db8436ea3686067087bf8288214210b5084193ef421848693a8b68431f655210750862ffe1ff56b608c51348430ce5301cb030308431e330ec2911fc2bea090d33ca9dd9ce38a4f66c410c5ebc3b0a17ff401087fd4eece17f76010c25e49ecd802186929e0cccc9a7ceeefe0c34942ffe0bd30ed2b9f042f5e1d853e779e0cc3fea7414f3e0c76154e01a7c185378597c3b0a6ed971e06ef061a4aadc10f82826943d0a154f61e0829bc2cbe0c4f0f3cb8f063c66bdc13f1b70f062e9e1e4f0f19a9c037b830ce5151087e6c6ebe258ad6e0c30041a4a0d1d0bffac7043fca08150597823bc2fde71f1053cba7043b0a1e33252b7a70654420b9b0f7585eec2c1a5180d8e0fdb0414de165f0627879e51d82281f0ef582fac3f36154715108f0059d83160d166f63b07758272a4fb60e03050982f2c0eb60c56ac3f560d330f59824cc19e615733ff26eb063eca2a210fcd82fac3bd617072958968c3e58317090b71b33043e5a08ad05c7b130559821e330afe87614183a36913d186b3062c1a6ec0e660d3a942dca1f6506728962c544194c1be30876c44e89a4c18f3c87e3b89831e7905c761306503e16eb0ef587bac17d60c070aa3858358182d0c11e009a1a3a18317090b7187cb4115a7ea2e060c5b94a04180c18b84834942dc617ff0ea483114148a1e450bd785e24151e1e7943a08768414f21d8534c761d07da829b410657824359a819b41855a857f43c661d851c718e58ce7720beb067182c6c17b616872f7f85fdc107217d90ef482e43da830a6911536b5063c665f50e6a0da58c195d8d41840082dc42ae257c4eaa0c24ac1a560b2b0f95834cc2e6608b30f59829cc16e60c730b7985acc51263e7105b8855c4dcd25a68f0a0c20049fe22f82e0a0c200416120d25057187ec42c120b730bb987dcc1a6617330459833cc3be60c0b0ec5824ac3cd615f30ac58792c2f96176b05258fd14a60aac41059285714138ab041050985624cb6209ad0b9193214109a08c1054a6b10616120d25502082b8be8830cdd046e9674c17420b3306598bd842e660ab30ba28294417e61e8b111485ca43af21d4d12886c1063f626de4e820c2474117a1da30b026810610ca33011e368551414267c6d2a4285623df0320f11db8b3e061a4a0a852b7d7de062cf273fadbc0cb37cd0d20beb043d85c1ca5624a70c3c0c30059b020d1cddc0c349417a608a50f52876943f4a35e938f2879ac2ad61d6b0699822cc3d660bb305b98582c3a961f33059587bcd6b01cd81866d821ec2e0e49b0dac0c347513021e5d52c0796064daa4f24d2c0e1605d6021e36c2c0c5ffc2bea080d0ffa8247dd3030a9f54c0d7d546ebe5ba2c4c0c3475cd02155d069b87614603a08470b2387bac3fd616eb063dbac05dd0317ff040687fd4163e1e9f0afe8a07c8dc996819fa2aea03cd03b7016440ba205d50223935d40dc2c4caee42e4cd40c76154201ea81ee40bf204d0d20beb043d830041a3a1d853a6b9e214f57dc2818f8487d24a9f5fc818afa85834cdf9dc818600834743eca0ce5151082e6c3dd617bb5c4087f94102a096f28c08f9c42bea4b24dc40e30042bea9b01337e7a20676e20a2d2d90722073e020ad5704087614e9ae90819f1a987c3c10317ff0fb28339417ae080d1f1ab6804b27d9f018bcc87615ee020ce551808a883ee03fd013a6b6dc062ffe16c31fa28af658e01a7018b06a30038e031d857e809d35c85deeb01518066c06f9de258af580c2004161274151f38830c4106266cd0fa489b045a7da3018beb82f5caeee258afe80c25e4e38a080f46006740618020d1d0fff85da43ed21fc70ef3876dc2aee0b77067b827dd8202b1010ec2b8405320317cd0b96858b410ee08d73777879db62030d25046b87a14156de101a38baa80342030a692f7770407bc021e330ec291c5d9401de01869285ffc2f9ae6010b96821dc11ae0ba90fb082034e875e6018692856943b4a172d043b92b8c11adda0196ea82964d3624b06d500c78cd94030d250bff829e5840208770afe9d6c4beea4a56e100c5ffc2da2080d1b1c822dc3cf24a570b54932fc11ad8c01860085c242dc616d1223f82f8410220c110508858443d8e17c7045387a9c3ace09810bc082124aefe0b6506728571ce5fe55ff0ed396b7c6c725cfb0b1385e9ce7fe1de11cb182fac3af61f7b0aa39d7fae7ff16e30b0d8786c3dd615eb05bd8791c2af675ff9436943faabff0ad53b0f9407c60660beb05ed875ec3ef616870aa391bfcdc3e5eff868e85b8c2ffe0b430fc9820f43d0546ff8b71983fcab5e7d613d978324ae5ff16e30bff820343fea1da70bd3857f4a03e303305f5875ec3ef61547307f9f58419c67b2f287fd56bc192560ff84238591c3dd61feb068382b6c18f660e2abbfc5ffcd2fe1da711aa9b5fc3fea17a7242094d0417d61707283491abc45856d7f86929557c2b8e601f0b718834c17d6563919485a5fe1a3a17ff056a820346c725cfb0b1385e9ce3be1e79242094d04cd9e286d05f58251c2e0e1f870523857ac4982) (ReplayFast.packedGroup 6 0xe120e2e8d5bbd0ba3160d78907e7479da299d13c7185b9b33a316e368e887c4c16ce091f0b969e38d3da1d1d1f0e89e38c2b8de1d1ff688797c143e81d18b96b5283fda3ded17d68af343bda378e313f467b47a9a21e37069ba6c839da30d250ed287e942e12bad10f248255c3d2e172d57a8beb463b4267c4dd68eab443b4ea2d13a0a89fa355a317090b96a8b442a920b670673a4b475ea21d853e7768b47a9a2f4d15dc060b46f9deaf50fe68dd2dc1a49bcd1ea50abd44163d9cd18fff8557c16be085f5ea88587be9a30a5f0f2fb5283a9a31fff0ad787ebc2cdeb0e0e268c34943c6e0ba93c71879f43c660d0f04bc834941a1e0ccf0f429dd9c109eff51061793585bf420b9effa8d2f943f8a0a9905f5820ec1371af51869285ffc3ffebd510be187d9c19ce1d570bab85bdc18de0bef0baf82d7c14f20d250f1987614603a08470b23834dc3dd61feb05d485bac18f6ee8130ca6f5463ffeed617aa882e14114e0b1774a8826bbeaa31fff62a88239c16ae0a6f74a88757b8aa31fff64a88759c3cae17af04afba5466dfe4c9d7870725461a4a1fff68c882f4c114a1ea50ed285e943f4a35e938f2879ac12d6156b0eb5834cc2e6608b30f5982ecc16e6160b04c58752c17161f33059587bcd14a21f27065385c5d61c215aec528c2004123ac59141c8b1e45b8a209690ab487d5dd8a21761042c7714740a2ac517628c76151801ac51f0288fd1590a208010584ac1441a620b310b9887b1cfc6e158505738585c182e0c091b2987fe390a30be139329f7ed3ec1b051c4c08c2dd7b223032f028c7a9ced49a0518400824743ecada2147c8857942fca1ea70eeb85d849fed8f91981982fad81820be10f638571c47269680e3c8c30042e120931065885ac42d8e15e7064bbf3843eca30330b7382fac7ce215475788b0e46cf4e0b96c1c8c33942eca9d90dec8c2facc26e6feecec8c5e654b228d910af3a30031b238c01049885b1c2dceeb0161b08c0cb4b230c974600716463ffe16670f338215c18ae1d7706779538c2ffe1fff051b87fd5d601d191d7b088cc4180217090fffbba441482094944908799b3d2317996d107ba463ffee0e151488215c18ae1d770ad7833bc2f32f0e105f58551c3b0a25bf2a71857f471c60a372e18834942ffe1ff53bb382ea5c4c278e2d148c30042e12e8e10498832c4156216b10b248579c192ee1e10acbb12443eca08e5053285594a4c1c491fc48a62442dcdf8919e008551c17d6a890cc48c3494d7a2f090d448c336c10f6170730717c2461a4a303305f58276c17b616070aa3a5c44175217613e5babc4497ce0b96d788f72843aaa33931c9382c1c2bd615facb88c57f4c1fe7d6106718268c1a4663bf0b5482c241a4a0ae36508b7284172e082d31e98285c3f62a51172088785c3ee278930f62858242a8a1d4505b9834cc19e61df30f35856245e160a12d288c205dcfc21e170fb8ab8442c120b730bb987dcc1a6617330459824cc19e60c0b0ec587f2c3cd6080b0ac585f2c2ed60bab1f3898e235c231f716aa08582416e617730fb9834cc2e6608b30499833cc18161d8b0f358562c3ce63e7133ef728462ffe9fe10461b7284172e082d31e98285c1a4a1fb16ff0b90443c2e1f710f628582416e60d330499833cc3cd63e713404790461a4a16e30fff8318c2cc67ab706499f4dc2e6a0a930f75858543eb60cd9056c8306411d227ad06998262c17960c2b30d977f87afc20816cff0f7284172e082d2682b1f8414720a176bf0f7e843c2ee7e19f49952dc544dc7e1840b85764142e1fb10bf3834942dc6f5e10f0b8318c2cc60c933e9b82a4c8a2e1eeb047487d6c19b20c1913d6834cc13164b0904fc855149965f5e186929e24c3ee215450b04932cc16e617730fb994274764a48f1069985ccc11660cf306058762c2b161e7333ef787862ffe82e10b5485b943eca16e73c7187fd4c26e1e7d1cb182fac2a8ec2e17d10825d5b9420b97041695e9c7ce20933059987ccc1a6617330459829cc16e60c730b7996f943ae2386d050b70b86d7a20d24c170c78cdf9c31d85068e8c0cc46aa0beb0b038551c6522161d0afe8a3a4166a1735114a8211c19b20ad90f75829f4127a7960f470ec385684253e50472ade03e1c31deb69b06c3861a2e09b70697b5283c1c31fff0b6387c9c2cceb4211b7f87614fc6d9f618bff87fd4174daf618fdc8339415ca16650eb285d943ffe179904bc8209dd6c209310f638345d6f020856f5b0c7ffdc6c217c70af3826dd6f021d76e9b0c21ec2e0ec8a0f1b0c7fdc2fce8360e1b0c2facd9458361deb0a3004cec5bd618fff8329d1e4215aef6b0c7ffc2beaf5610b068315beac31fff4ab0858343ccd95618b84834942dc617ff0fffa4584170a0c45052287c9c1a2e09b70697856bc14de0a794790645862c1a0d250bff87ffc12be1d5f0b338215c3aee09af06778761414f2a7a10b5485b943cca0ce54330a1a84146d86618fffb6984c26e82a0ed30c7ffc2bfa38e31cb182fac146e083b0aa3970c528c282a0f130c30043ffe178f39dc8338c11c61f4f50308341c3dd61f5b056c833642d32e0610aa065186f1c60c010fff9dd9c2f1e73b906718238ddf4215410fa787ffd40c20d070f7587d6c15b2e0618ef48783b40c31fff1f498b3ac3f9e159f6fd0c7dc4105ac140f7d0c347411a21699066c82ee43eb615430fde87bacfa6da7a1869287ffc7dfe0ba933b1a1a858d420ab5309b9e38c3cfa44b75ed0896fc2a8e0beb2fe899284b87677670bc76f68618021709068e85b8c3ffe21631c718e58c17d609db05ed879ec3ef608070aa3832d4b86277677e5085e3c3dca73b90b12828943f8a0ce304718324c16920aa30f079219c3dd60a1b04cd8341cfa6e3b6b063e821f47b4617f113b18ea8cbbf61540e350c7ffd054186a18692822943d4a1da51af49c7943cd6156b0eb5834cc11661eb305d982dcc3e661ef3758060a86181a089efe50c251418ca6032ee50c7554166a17bb063d87bac3fd60d070b238b3aba943)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb0fcd8256c10760abb0aa382b1c4b7ee4490f32a51242f1e1f4f069287ec511120b251d538e80328930a995d447912708921fc5308987b9308930b09069287ffc2f1e60e568448574410ca7f9104a2856243ae26932c824c300416120d25048e87ffc3ee216090fd8876c43af21589041482715f9a22e55043291e6c13461da3060c8251414720a510fce85b643c1e175d065c825e4706a1d83066c994cc98ca1f5ad1c4c7ffc814267a74a609d98416e617730fb9834cc2e6608b30439833cc18160a8b0ec587f2c2c561eab0f358202c2b1617cb0bb5879cd7112178f0f3c95d8dfd121fcf0fb8a8024a60ab80976047fa262bf21fc5205182a644f9a0beb055d8551c4b7eba890f7282514b8a64173140f823a48c9a16eadd44c30041a3aac89066c87d6c2db61eeb060d8266c18761e3b0683829ec2ef2090506829e58c3d42166339f2824d35913281f6a4485fac2ef21feb0b1d752262dc2281f04f5857ac2b36093b3cb18241371131fff6c44c7d3d31130d25444482c94178aea70c444c2c241a4aa2090432742261a4a16c505929f64c3dc9c089869287dc43d8aefb0df84c5cb59641df09860085c241a4a16e30fff8250411620cb1055885ac42c921e49062b87e043f121e330b96857f43b0a17df57a887f7c3b420bff0b73877fcf1c60ba92d51857fc2b2e51790f7f82bfc2efe157f0b3f831fdd2120b976a84dd48c3aaa1f6d2f7d8e49cfd4615fb0436857ac128e0c92f484c2c241a4a40a133d3a5304c7a6766105b985dcc3ee60d330b99822cc10e60cf3060585c2c15161d8b0fe5858ac3d561e6b0af98202c2b1617cb0bb5879cd5812534105f5941a445860d2304d1b0825efe20a170b628c6b54413346d77d870826102ea8090f0ba350540121d797604d8e24a211ac098f32bdfc4102e0a170fd8aa0243c2e8d41500494c157012638933ef6e0261a4a0ae30b91823e456a9a8099513878ec12761eeb0af58211c160e09472d98680261a4a091d0571a35048f360b250ae282714679a0a13525895893efe30d25051c8e3842db2abf10f0b87dc43d8a086577d8a61c5f8e2ebf18528a01c357e315f913e68277c2f7e0a170fd882b7c2c7e093f0b9f832fdebe20beb069d941a4120a0d23060c9042c6359f5f18584834942e3609db0568857643dbe1ebf04df876fc157e087f0f9f829fc3a7e153f0f3f878fc2dbe0b7f061f875c419fe0cdf0ac482f7c13a2154504e4832346359cef1f090b52831de31fff0b0f825bc123e0a1f0f4b82c7dc5e1c6f1860085c24148215496d78c2d9dffa19af1869285ffdf9e2096f048f8287c10ee15a7053cb8bc77e42ff7113f4857d4cdf9fcf18b68834942ffe0a7904069c994b9f63e354e80b83c5c9e294f1ab59a40c3c9e384f15278ddacd80621e36c278ec3c5d1e2b8f18f8f8283580620c36f478fc3c551e363950ec2879e4e90df0f1ffb8b03c361e30caf0506b00c42bade0f1847093b14f5c9c0f1ab9287d95b441ff71840082c241a4a0ae30bff85f35b2e21727048b876bc11120a890bf185cbc14f2080d0b16946e4155e09d7055a8ead454ea0ba90fb08ff643a960b4b0ba587d2c1a661733045982acc12661fcb0b15829ac2f960a2b0b55879cc11e67e8333d387694150a25f90b4085ec53461d971869285ffc14f2c2310b4b825bc3e5e08770f0f8569c4fd20d2505d4b48c5bce2be71b2829f11bbce30d253c7196a8c3c66162d0ec28307ddb62c271059285c943b8a0bc531e98753dd4e259d33ae989783d4e30ae305b985dcc1a661733067982a2c3cd6158b176f8c6b384e3bbb177d88753bf8e30ae3049985c2c15161d8b0f358ce557b62302b1f3885b643af225110bd88284c5d121d4d04c98325472959871869282b8c3b620b450b0482dcc1a660a8b0ec5879ac3af26d051288601c6161215891c00833cc561259d2f7d8c349415c61e850fd89924c10ca16090ea28551416e60d330f35af6c41425bbb18584834942ee21d710ea787a14c92608650aa2856245ec20cf30b30834cc81420b7333d36f6c616120cf30ef99d8cbdb63098f1842bbac43b423e713172824cc16661f33065982fac1a661733045982acc3f360b730425856ac171609ab0ab587a2c5442c1b1242d8303b83630d250b6287f14179e0a850fb89de6bdd63080106928247415c61fff5d98828042ee20c0f4458857e4150ad54136f09d984cf4e63d305b985dcc3ee60d330b99822cc19e60a8b0ec587f2c2c561eab0f3585ecc3ce650a31949876c509621d7923cd857141426176d5258dfacc78a6e140c258c349415c6154504328571414267eb30b919471311630d2505e787f151c621d4f041487a143f6240a133d38b74416e617730459834cc2e6616f305458202c2b16329313e685514754e4172c398c9304a6222a20dd98c200416120d250607b84c4150a1f713b3090284cf4e63d30b4082dcc2ee61f730bd8834cc2e6608b30439833cc18160a8b0ec587f2c3d561e6b04058562c2f960a2b0b5585dac3ce66e690f84827153462086523cd875e4a60a08f921c4784c61a4a0bcf0fe2a38c410521d4f0f4290284cf4e0b733a9b87dcb1c63170973188a88416921f4536a5798c62f361f9b1dfd857ac17d6093b051d9542b34630801048e85ffc17860c3104608c97487c5d231869282ea42ec2098537d4708c62ffedc3104b382034eb09dc31840082c242da2b431521887f85e86357bf04e36d0c610020b094a18c34c416626c5ad218e74052062c03144187e0c6123a0ae3044c87e747202c830d418c22644c01c83185918284b10633e350aeb82b5def020cd6c818f00c417ade031856b879e4c9f5c031869282ea4997dffd1860085c241a4a17ff0fff859043c820be104a487b1c114e1e670eb38239c19cee3d10be6a4f442c5a0a7904068219c2b8e31750fb082ea46bd270d8c9e8c5cb43b4de3d1869285ffc14f2bdd10afaa24837ba3b5d10bd3bd7443b4e090d7890878ccbcbdf5d1a8f7a24836ba3f9d11973828b42b8de5d184b7a97462e5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcef042fbd8643b0a82d10be6878b42b3e42e731e9b35259c3216611f38824cc166616b3069985ccc3d660b730fc582f2c17161f2b6f0c87b143ee2c0890432b410530e2f4410fce77867dc32cbe96c0c7b866123a08bd420c738663ffed88934107d867e43217fedb0cc30042e1217ff560c832c42d6216490f248325c2eaeca690f1985cb43b42b219790cc5b0d0d41b2198bccbe8843b0a15970486bcf24172e082d66a498f4c50a69889050b6b0661a3a16e3720c8588c3c460b130673b4323c833c3e9053387dbd9691841985d08f9c46fca0898ec0cc2c241a4a0ae30bff82e847ce20933059987ccc2d660d330b99822cc3d6609f305b58282c1916156b0f9588fd41426ebe90592877142b121db104d6932143da208b90fc185d0df0621792f5f4cb4045deaebf0e5f4e4fa47ce21f33045987c2c2db193e9942988c2416e5a3e98697a074387d31d85437460fa61a4a1fff7bb485c94114a1ec55cf4879a42bce0bb704bb875dc3eee16f7376587edc2d6e158543746e7a61002091d0fffaeba413ca15e50ef28325c2f6e1f6f067787bbc17de15cf0ac2a1ba43cde214b1bf787f543a96174b1f8e834cc116609390b1c82ce411161e73116061ba615aa172d41686eba61a3a16e30fffb1bc53a023e357e74879743e26089304ab8557dae92091ee174c5ffc3feaf9d0fe74c7ffd21d295a9567482a5db691ace9860085c243ffed8e9065885ac42c921e49062b858343c66172d5e5485b9bb1d3cb496f6485f35a942d4d14474e32a47dfdf0e9e5a4b7b242f9abd50c874c34742dc61fff0b118788c162617130bab82d7d4b52160d069b9e38d8351f769f9b4834dc3c6eab69056a87d5d1a52bb690bdba740376d31dd705eb8fbfdd6d316e740e86ada6c3f68d290eeba56a3e6d30d2505d4bb1a43b4217610fb0859841742ed690fdb8769c3cde95a8f6b4c7ffd2ad21e6905db825dc3aee1f7774b4655a61a3a16e30fffaa5a42aba1d5d068982c4c16bee9698b96abd4352d31fff6134a34a542d209e50bdb87dbdc4d20ceed0b4c20041a4a1fff4e808d5242d0215d1059987ccc2e6608b305058322c3e16156b1af4b29a5ab920aef4e6885f35bd920a851ec8a89a42ffdca69860085c243ffe09410f248315dc4d3172d5ea8689a63f06a830e134c347412ba0b6704ab87bbda7923548f634c34742dc61fff7c54b41a43cba095d0f898224c16ce09570fbb87bbc2abe82a93c718f8d4a2f20a9f048fbc1a63c66172d54c0741a61002091d0fffbdea43cd209690ab482da42f8e15e704db82edc12eecfc90ebb7dea610020b09048e82b8c2ffe8d2942d4a56a42bca1de50bf2824043cde214b0fea8752c1696174b1f8e834cc2e6608b30621833cc3cd617b30be5879cc796e0a13061885c442d2615930fa487e332b539d011f1aa3bc34b530bef1f1a82c7b0b530d1d0b7187ffc15aafea90b118788c162617130bab82fbc16be82a93c71945e583531e9f40d4c5cb55a51fea9869287ffdf55209e5064b85edc1a5e1f6f067785cb42c1aaf514354a9aa63e0a09856d1061aa63b0a5ceefd54c30042e121fff4e80b72a412820cb10b58859243c920c570b06878cc2e5abca94154c5ffc158686a0de54de38d7051dca9eae4834943ffea128d654c2b94c94625bec654c34943ffe9cd1496887c14150a1fcf140fa18a43bd5f8a9f814834742dc61fff77948797412ba1f13044982d9c12ae1eef0aaf8f8d43c66091f0b0685cb545a2d7c974c07bca61002091d4694beca42bca1de505f7a1ca43cde214b139a87f530e530ad572947eca73a023e35559485d5de2521e96d594c34742dc61fff6694855742c461e23058985c4c16be0b1f0b0685cb545a2d7c97694c7a7d5a531d853e8a734a7e2528ef0c694c30042e120a410aa487a9dffa1e5298fffbc4a413ca0c970bdb834bc3ede0cef0b96aaf25af928929fa10855bbe2530d250fffa740554520c575094c56bc15de085f0f07be8a55c5217cd2618b7b235c530d250fffabd4525a21f05054287f3c12f2281f2051a18a6b06240b0fd14c34943b4a7c470ec285f3505a1aa29860085c241a4a17ff6ae482504196216b10b24879242c1a1e330b96be0a43b4a35e94350879ac2ad61ff50699822cc2b2ee4298ec2857f416e61f3345e47e0a7af92b8298acbb60a785c295c90ec2857f59053082d79e482e5be0530801048e87ffc3cd209690ab482da42f8e15e704db82edc12ee1d770fbbb3f262dee6ecb0fdb858350f91d7c98bff87fd443320bc31e8c8f2db0f931e330b96bb1441a4a09850ec295bdb57930d250ed2a4b431793c39179e4f54242dc5b3c984abb4f261a3a16e30fff879743e2608930aaf8247c2e5a1e3342c07b7261a3a1e330b96b57242abac0c9180e757274ba281d0cae4c34942ffedec9056ab872593920931040685b9c17521f613a1d7272610020b094a18ac726916e9af13571834dbc39308010fff87c042d8e16670fb3bf3c3bd930801058487ffd659217e10ff082f1c2d4e0c670b338559c2b4e172d57a887684138e0d2505d482f443ce608b30fb98b3c41a11b2c98bcca4b23a5931fef52e864b263ffee4c904988279c1a2e08970bcb8215c2cae1d570b4b876142e5af4216d108265c2beac5d0f264c34742dc61fff4e80a3bc5fe92155d0b118788c1a260b130bab82d7c2bfad0c98ec2878cc2e5a17636064ebd44ad460846ffa4c34742dc61fff0b68a1d243cba1f1304498255c2abed7498f1985cb53da278e328bcba6030e931fff6f84a6d25b693a5d1057766d2726921d8579a4b2d263ffe81d1042f7cd263ffe82d10b96828db26930d253c7182ea4b546e548c1a4c5c242dc6244d064982764198a651705a47352619e616f30699822cc16e61f332ce9795263ffe15fd0ec2afc242b5e085f044f8303505a21e2d0acf98f4d47121da11f388598412660b330f99832cc2d660d330b99822cc15661eb305b987fcc131615ab05f98322c171609ab0b7987c2c2ad61e8b0f95a41243f9e27cd30f287ffcb23a) (ReplayFast.packedGroup 6 0x4a572584858b41a661d9f0499a6be3b5f3a4c1352b66be61a4a47ed18a287694b3a6cd490fb98a34470c192f98b8485b8c2ffe9f790622829141a2e0d2f0597ac7643cfa15d76fbc8af6412560b2b0f95876143c660d33045987acc14e60b730b7985acc41e23b71587c82035fef1b0f98534ab5042af217cd0f72b3e04956609ceffbcd59949b3ac030efbce8fa43e5d9f798bffa96e415aa807943bc8775d63b2177d0ec282f5c40663639701861de61002091d0bffac5e413ca15e50ef285f9412021701044e87a7520721e7d0bbe878cc3b0add790fb0bd5e3baf317cd0aea830b54b220b6f289b9872beaf30d2510a582ea42faa0b4b0ba585ccc116617cb0f39830c45abe27850aa6858b4a26e492352c86c5e763b22bd9049582cac3e560d33045987acc14e616f30b59bc1e42ffe16d1601882034acca2498eb3cc20041612f2791f99b71e42f621db10b8c85a042b1216550bea87c843d1a2884f93cc20041012177117cc85a043dd217150f6085f542e9a2d5eee3cc200416123f330bd8876c42d02158904a88595415c617ff2a4285ca4142617a304b68bb343d1a0a8d04c685f5419861792f83cc5ffc2da2c0310406959946c726def45cc601e610020b090bff82a041a620b310f988225d63b21e7d15ec85df43c66092b069582cac1a66173304598761416e60bcb0415855ac15cefdb96d10a6a042bea1f61109e9b41ca26e75eefedcc2b8c2f9a162d1f998765c3daa09d50ec682b34119a178d05a987a4c4081a5b9ecdc8225c2d2e17990b96a1743b373e9b904f2b9743d3738c390f3ea08e43cdebf210be689fa43b0a0d250bccbd2e42d521e6506728a8843f52179b0fcdbd8642bd60beb049d828ec2c5a0c1f495c85c959a9263d3655c87b15bc3228534c448753b9573098f3d189542c179e1f715e5c64ae61a4adcb905e782a143ee2c2715e5cf05043a9ddcb9869297f44aa161d4f04c787a151471f4b98692a52e43f4af618ca5cc78cc2c5a0c1f491cabce4179e1f71645c762e650a6433105b9904dc3af1c8b98692bbce43e4a16a51078833cc15e60d330b998262c1716d0413fa1ac1043a9def39f64c8753b5e7315f94d1caf4e5b4721d4f0fd8bf4e5f672308566a498f4dbc31fb39e6a498f4dbc323e7104c7824cc15320d33066c82dcc3eb616090f75879c418761e3b3e257f4e68142ed38de9cc768481421d4f769cc200416120d25048e82b8c3f62d639059287c9450a648f105b985dcc1a661733067982a2c3f9615f30ac589f34dbca41730b7c9fd0c2e46173d0f9e8284c2f8a08d30ac485b343e9a1771064685a043e8209c8eb1cc3495b4725e31104282194128a6d4b451c8263bb4730ba90692668e62d8a1fc504c78753d14730d2505d4b3524c7a68888c91cc34943d0a0a8510429329b04731e330b96abd44503e1deb05f587e6c5442cec0c61cc2004123ab1d90af28779417ca17e50b80822743d3a1e6f0f1985cb55ea21da1581c85ffc3fea8928d81cc76157b82285ec81cc79bc1a4a17ff63ec85f342c5a1dd7040682ea43ec25f2313c282d2c2e961733045985f2c3ce62d5f061871f662ffe080d0eeb834942ffe0ba90fb087f543a960b4b0ba58232c7e3a0d330b99822cc3d66087306798302c11161e6b0bd98202c2b161e73052582eac161635e90418830c41786b9d92479855bb73b30ab5050682c255f3217110f848ed7c72bef120d8ecc30042e120d250bff87ffda33216d14e6c8250412620cb10b58859243c9216c70af38315c12ae17576d6c87a5c101a16e705d4a1a84d5c5dad9856ab0ba42b2e090d0b96abd443b421e335d8c83495b0521da51af4879ac2ad60d330459b90a339b31fff786c8771c3dce09b705db825dc3aee1f770b7b9bb2c3f6e172d57a8834943c661f570ec28a07d0dd26cb73ab97c3661a3a16e30bff87ffd2eb2165d0f2e87c4c112615670b2b8557d1eb2091f0406a93c31eb30ad5617497655e0d20a9ecbacc7ffd72b20b5f0b338215c2b5e0aef042fa1c641472e55979ac82b5511d1f359869285ffc3ffe161f245b82034114a1ea50ed287e946bd271e50f35855ac1a6608b30b0587ccdcb0290813a7d795662f9a1fff051b970c57ce295c8dcacf056418ce179704778797da2b217cd4d7882b555d31d1598bffb5284101a5ba55c787056610020b094c2c834c416621689068b8225c3aae0d010644878cd8cb217cd0b96ad0c42d2dc659869285ffd70b2169757a88768588b20ae705d4abe6495ce0b730699879ac6bd2b2c9522c87fd4132e5f5505f5877ac10f60cfb0efd85c1c67263ddf0b86820b45c7e1d96d22cd339de241c4598afa824358ba20996dc2cc2b9c145a6c38cc2cc34742dc617ff52ccbb66567320ad55fcc8588c3c461713040696e94dd66ed28dfccc5ffd9f32080d2dd2ac3c35f33a6a9069273e661a4a17ff04068d8e4b74adb994a78aee64175247a75478b00c377331d8579cc76e663e0a94f179ccb00c4c3e28b99b9fd98e53e73349ef4f486ce661a3a16e36778a3bc42aba16230f1185c4d85d21e9f0486a06a3db3317ff0f9385a9c3ece72650ffa82034174ef4210ad3696662f9ab9990fb385cb535e1b999869285ffddd320ad558e4a6bc43f4a080d4350834dba3330c010b84829042a9217c76d78606662dc61f1304498559c2caebb80f74cc5cb51de1ae99e5a48287b9d334f23040063a663ffeaf510be6a1a64170a1f27068ba8fa42b5d86998fffb6a642e5a0856ed4cc7ffd5532172d04d76aa661a4a1fff0b968599c19de0a375f38ab2643f9e0a850fa787ffc3c5af0e90acfbb2678112dfa0d64cc34942bf240a305f587e6c2ab615470fa3990c4d94e0c010b84834742dc693490f16857f54e320a99066c87d6c3dd6099b061d878ec1a0e177906829b45c120a16631f498324cf2c61f2905ae82a842cd248910ae48e68b4e331fff558c85e3b0e331fff41f485e3b76330d3705eb8775c2b8eeb68d58cc7ffd263209e504d382a5da5920aeec98cc3494123a1fff5b0c82d7c18ae))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f5f0aaf834942ffe0a7958ec878dc1752dfa50b968247bbf4b17ff15ec82035e84a7e1539ca63e974b4ae7a50f7787d7d3d4a1e36f3d2fee942f6e1ef74f528235bf74beba5064b82d5d3d4a16e6f5d2c7ffd7b4a1d5f0677b4e93e74b0d25775285ffba74b9ea51f7f64e962ffe0ad50406898e4c9ca1e793a7d6f6961a4a17ff4ad2b36955b4b0bef64d2736976b4a17c34f52834db6b4b0d2564d285ffb2b4b08e744d28571b4b4b0d250bff87ffc17c216c705e38599c2ace1f6764d2c29e55b0989a5869285ffc3ffe9ea50f538325c2f6e1f6f067787bbc17de0a79490267a963b0acea4f752c31e42efab1d8e752c8cc4123a0ae30fffa4295554aeaa50efe85ff43ffa080306018759c3cae9524f552f2a9563b1aaa5852fa4f13954b1fff5952b8a9418adb2a58fffa8a942abee2a58f19b8293454b16e30bff87ffdc14a1e330519820cc16be1e670ad782bbc1926154705f5877ade14a2bd9059587cac11661eb30b7985acc41e23b712e18820354589f0a58fffa7344503e161ec852c23dd3a01e0a5860085c241a4a17ff0fffbe8942beafd2504a0832c4156216b10b248792418ae1e5704ab85d5d63b21e7d0b61a11143d2eaf510ed082ea43fea159779e482e5cd7a2b219040baa0243c2edfa1050b7f496123a0ae30fffa9895278ab9250bfe87ff410060c030eb3a54962f5e09ef0baf85c74153ab40504af6e496180217090bff87ffd63b2c1250f20825243cce0ce77890abe642efab0c4e092c5ffc3ffeee2505af82bbc101acbc4f712c34742dc6ad850b118788c2e26d9c50bff85fd48d29a6258bff82d9c101ab3c8fd12c34941a3a16e30fffa6f142cba1e5d0efe8280c2c061e030f898224c16ce0957062e8557d0332b1d90f3e82ea5684a091f3b59bd0962da2c030da12c349415aaa4250f428333b484b4bef0b06b3f150f8a1da1140f857842dd61deb0f7582fac137617bb06038211c3c3a161d06718238d5f8a09cd127f858d42c9a1794d7e2f1f14173dcfc586008339581820beb0ef58336c10f6281f2a3271f17f78a87c5e268964cbf78b281f2bd39fd44153d9bc5c9e2834941752fdc4e5e2c34943ffe161f416882a15018993c58fff8299c3f2e085f0f2fab613fb8b1fff66e28269c152e0aef0ff7b24139b8b16e30fffb27142e260ce70bab85d7c16be301d052382fad338ad9c5f6e482c7b338b69650f4f82834bea9c9c5860085c242ffe1fff6c6282b55f58ab1d91b1c879f42efa61f14762832c41562164942228315b1d8b1fff73628799c2b5e64fb327279b162e12c90504a4947bde241fac5848e82b8c3ffe17fd0ffe8200c18061d670f2b85ebc2e3a0a9d72028257b458b08010584ac76457b26965257d8d8e412560d2b0595834cc2e6608b305d9829cc16e60c730b79820c41862c2813366763163ffeb7454862ac315240a095f41688587b618b1d6741688769b218b0d2504c282a155e8a80c58fff8799c2b5e9cd10fe7934cc2c3daf458b84b2414129285d10ed36dd16180217090fff832c4156216b105248592418ae1e570ac087a5d63b286a157a8879f43b42c2e10692ac864aa6e08175404858343c2eae450acbb791590524b090699824cc10e60c0b0f35926cc2ee61f732c9b85ccc11661e4b0be585dac3ce6f3c90418a3504172e17913e36b0504ecbe3525069182714c5827188ef22c33cc1a66c82925846b9176c8a9c4525848d2654889b64585848349412660b330f99832cc1a661733045982acc14e60b730425831cc14160b8b0b7987a2c106259952df29f1b42c5209c5172a9ca44be499c45841682e5cb2c209fb0afd87bac2bd6084705838251c4ef5a445a2849c72c142d8445869285ffc3afa097d0bbe8af6412560d2b059587cac3c661d85069985ccc11661eb304d982dcc3fe61d4b05e582dac3b660bf30505820ac3c56166b0b79855ac2d6635e90b738edc441e2e3850be6858b5df0271cb05cb94c1c2e4a0ca549c2c2035acf1e3858bff820341a4a6965144c8205d50121e1705429e2ab5b0bc185063385e5c12ee1f6f04778317c2cbeb1d9574c8af6412560b2b0f95834cc11661eb305b985bcc2d660c371db8883c4145a71cb0ba7706161a4aba850ee387b9c136e0bb70bbb82bdcdd961fb70fab876143c66172d4374abd44150a281f205885adb750b091d0571b2414173a1fc304118308c14461fe30bb38555c14de17ef0f8e8278db20a0d1f0f19824dc2f321d857782857d5fe0a0c2d6c4287d841a4a0ba93f77974c43d0abd0515517621619ca2a210bf6912dc17361f9b1e10876843dd60beb042385c1c4982502d04717fc162f3e162d3b91a1cc4a26def05869285ffc2da2080d0fb082ea4ee5aab05151087e6c17d6170705169b4b44982bd0538bd85e7b560bf3050bcf858b4fdddf3058692830b57a0a1e852584834cc12660cf322848989b7a0bcd050f39bd4141166174b25987341618620b111f827d41614e616730f39834cc2e6608b3049987f2c1016174b376b7641615aa172d0bccb4484126dc905840082c25240a0c810ff087c9c2d4e096758ecbd0c42b4eea050f1985cb55ea21da1069287614503e631d04e3902c43f4e3e1105d48349c105a1e73054287dc4f9cdea058bff857d42d861e330b96b46443b0a43f6c902c247415c692f90ece85ff43ffa080306018295c2f5e09ef0b8e82a742c6eb405f2028787c2e5ab120f202c5ffc15aa1e3364fc829a5500a15f50bfa9a474193da8058bff85e643b0a9a816d7c855e42f9a162d0ecfbf7e476e28ff90ae1856acecc20d3306058222cd2618ff98692822943b4a1fa52c2d8a14c16e61773069985ccc5c4a2e890f6585c542f2241cb0f068bb9cd23a2c4d064f85bac3b6a1eeb0f088d433fbf30d25049982ccc3e660d330b99822cc16e615ab05058322c2de631453498883c4114a68210f9cb3a643ee216090fd88233b93f30d250bff8203417521f610ec2b6be45132253923f6879f4628a1da520e5825e52df22a2138bd9b41c3b3e40a14d7c65be6ac06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xe4950f3e875f412fa177d15ec8761412560d2b0f95834cc2e661eb3053982dcc17960c2b0435820ac3c56166b0b59aca54544209d738bd8edc4155e226733d36ca5610020d250bff87ffc101a3b617b8a8275c17527e833d8e830c4150a1e850bd18228c920e162d1ffc82abbc92b17ff0bcc87614101a7e030692bbc54544209d70fcd82fac2e0e0a2d12609c5ec155e3cf90ea587d2c1a660ab30499823cc44ce59d2f78afdc54ae4a58612362bfdc3ee2b17cd46009281c185a09d6f38ac2b542e5a1e330ec29201d5ea1bb15869287ffd1f4a17cd6e8a82f1c3f8e1de70bdb82ddc11ee1ef704fba4294134a172d4c80a6bc3ba2b0c010b84834942ffe1fff590a8290417c215490f538799c3ace0b670473bff442e5a1da779d2875f412fa2bd90495834ac16561f2b0b16834cc2e6608b30f598571c10ce09b305b987fcc3a960bcb05b5876cc17e60a0b0415878ac2cd616f30ab585accb0b620f177c08d7a476e21725065287a152709b215860085c243ffec81504a0832c4156216490f2485b1c192e0c570f2b8255c16ae17570b96834942ffe1e970b1685b9c172edc650692879f5088a2bd904d29616b902b0d250bffa405414be0a7949e2640561a4a17ff0fffb7f9415de15ef0ff7b2693bfcb0d25048e85ffc3ffed8654df282e742f860a6f0eafab6143f720879063c8313d0aca172d068f66f963ffebd6504af82d7c2cce15af067787ffc2f328f650b0f87614c3ca0d250bff87ffc3c5a15fd0acf828dc14f20ba958ecbd86563ca16e50f3282d951d32e4e5069287ffc147289e50fe782a15e3c989e5854cab223e3cb1fff40726c79615c616e30fffa93943b42281f0b75827ac3bd617eb0f75857ac17d61feb045d87f6c12761f9b04ed8551c2c7625bf6a7285e3cb862cd49341082dcc1a661e6b6e7287b942d8a1fc50b1287f3c19261f716fd0b62e415266d04ee72c7ffc18ca1f4f0bbcb7e843f9e0a99368ba0d23a9cb0d25051cb9396b94ea718d272c34957eca98e5051ca9c643d0a7532cc72c34943ffe178f325082fac15764c31507287b94128a6032d072c7ffc3f8a80e58fe7b7e843e9dbf6592dfab2a42a8e0beb2e1d98b954e318f65869285ffc3ffe0ad50ec2a0d94e90e178f043cac76457b2092b059587cac1a6608b30f5982dcc2de616b30fff828dc41e23b7124e560d963f7293a558ec6f5961a4a17ff56d2834942ffef9650f9387d9d5b0a1fb9043c831e4144e203b42b2c2b54e9f5f965869285ffdd2ca166f64d27a5961a4a17ff423282b543c66162d6f32834dc2c6ead8579d287ee410f21d852c9f779961a4a091d057185ffc2f321d856d3285ff43ffa0803060185d7c2e3a0a9d6d7c821e56809da65869285ffd38caa26558bca6bc43f72087915ec9d21cb0b61d8ed132c34942ffe1f9f2c2d8af65b8cb0a7958ec671961a4a0d1d0b71826942b4aad8558ec8588c3c4609230fcf89514812984659198ab6142e5a0b1eec32c34743ffe165d0efe8559c3dde) (ReplayFast.packedGroup 2 0x34942ffe1fff5dca879a42f8e15e70f5b875dc3eee16f764d26ee5616120d250bff87ffd472a09310f4487b1c13ce08570b2b8755d9349a39585848349415c617ff0fffaec54170a1f85042285c9c114e0b170adb878bc125e1eaf04d7876bc175e086f06378222415121de30bf1b9c542e5e1e33053c834942ffe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124)) (b8 : f 8 = true) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 85, 90, 120, 152, 169, 180, 193, 207, 249] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 120 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h85, h90, h120, h152, h169, h180, h193, h207, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b42 b45 b60 b76 b84 b90 b96 b103 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4f600f687bb41dd80dda1ffd80bb063b42eda0b6c0ffdc2ff80ffa0bad06d602d686ff619ac09ad0d5682ab00ab7872b032b4095a18ac08ad0056c3e581e5a072d0d960596e032c1d2d0696814b064b6092c012d0f16838b068b7c1458045a1c2d06160216860b6082c002d0fe683f305f3703e60de682f343b981b9b02e60ce68273403983d9bc1d980d9a1acd05660166873360ccc04cd0c668233003370fa607a685d340e98369b05a601a6875341a980a9bf0ca604a6805343c981c9a064d869302934049a1c4c0c4dc3098109a004d0fc607c685e36078c1b8d05fe82e300e37876301634331a098c03fd00c6c3d181d1a068d0d460546e028c1c8d0646812306236088c008d0f8683c301c37c3618161a030d0e860efe83436050c190d048680430783706fe0706818343418141b01060e06830340818301bc1018001a1ff507fa0bfa81fd61bf40bf501fa877d037d702fa0cfa827d403e83deb077a02fe81bd435e815ebf80bd073d419ea04f418f5047ac01e83eea0f750bba03bae1b740b7501ba875d035d40aeb0cba00ba879d41ce80cebc34e814ea02750e3a063a811d618740875003a87ed03ed70bda03da86ed41768076b0eda06da816d43368136be01b41eb5075a81ad06ad4156b015a0e5a832d40968316b822d002d43e6a0f34173581cd06cd4166a19fc09fde01fc1efd077e81bf06bf415fb017e0e7e833f409f831fb823f003f43efa0f7c177d81df06df416fa037c0335f874d034d40a6a19340935009ac3c681c6a06350d1a051ae02341c35061a810d060d6083400350fea83f505f5781f506f5417aa03d40dd50ceac13a803aa1ed5076a036ae1ad40ad5016a87350335604d418d50ebe835f02357c01a83eaa175503aa0daa82d5603541d5506aa81550655704aa0f2a839540ca80afb0d2a052a8095438a818abc32f808aa0855002a0fca83e56179407950dca82e500e5702ca04be8665402f8132b0d4a0f3e839f40cf8392bfc1928092a0895004a0f8a83c5607141b15058a8745014570d3e0c8a829f41228022a1e15838501854342a027c0a15e02141c7d0e0a831f03054082b0c0a040a800543fc808fb83f905f940fca1be40be580f90779430fa0de405e5f0cf204f2807943dc810fa06e586b9001f43f7a02e40fbdc39c819ca04e50bde0c72c01c83eca0f650bb203b2f0db201b281ef43ac81aca0565865900594377a0a640bbdc04c838ca0c6502320c32c10c800ca1fa507d20bd2fc0f48374a0ba501d20ed28369605a419a504d2806907a970752035286a943948194b02520c528229401483e4bc07780e4a1dbd06de02de866f609bc1b25059280c90749706920292864941248024b0f120712806f40c48344be0a241ebd011283af07094184b02120c1281af41048004b87f103f142f8a07c40bc580f1037140b8a19c41abde09c401c50f6283b102af4057b03620d6282b143978058b8731032f4198a04c404bd863102314018a1f440f45fc0e88368a0b4501a20ea2835160544194504a28051079170c5e0722819143488148a02458711031142f0a07840b85e038408bd0ec2802f036140b0b0cc204c2806143d081d0b81a106a14150a02841c85832101214310a08840085f0f82078281c143608160a0305874107cf41a0a05041905c1208020a1e05079e0702c0c08340a0a0501020e02f06020202860141008000a1ff983fe05fe40ff21bf80bf9c07f03bf20df902fc0cfcc13f003f2173d039e037cfc35f015f202f9067c0fbc83de6177807790dbc82de00de70d9e0ebc835e40af032f304bc00bc879e41cf00cf3c34f0167a0a79013c0e3c831e6033c04790c3c821e001e70fdc07dc85ee40f70377305dc01dc876e41b703373e09b801b90f5c83ae01ae43573055c015c874f41a783973814f012e4327a18b808b9824f002e43e720f381739e07381b39059c80ce074e41a73029c0c9c824e402701c73818e068e414721c380c39810e060e4107200381fd9ff07ec0bec804f40fb037b20bd980f6037640bb219d809d9c03b03db20ed9036c0d6c82b6602d81cd9066c8136063678236003643eb20f581e3d071ec0eb036b20b59031e0d1ee03581d5906ac815606566095801590f2c839606967c04b038b20c59022c0c2c821660a3c00590fcc83e6008f70bcc03cc86e6417303b3302cc04cc8066438783d33c1d300d321a99061e021e80a66183c1c99064c8126020f70c4c044c802643e301e33058c028c8646412300233f0f0c070c81864343014320219800f060643fba08180019c3fd01fd217e903f40df4c17d007d21de907ee06f4f02f40bee867a413d00fba1bdd807a07ba41dd206e81ae9c15d005d20ce902740c74c11d001d21f6907b405eef85da06da406d21d6803dd06b4c0ad032d2096900b40f34e06681ddd06ee81770677602681c690634811a061a7821a03ea413ba01dc1edd076ec0db83b5205a90cd404d4e01a81ea9075481aa06aa60aa81add0e54812a062a7f056e016e822a4015039ba1f29833703ca406520d280529c125002521e2907140314813761a2818dd046e830a0037787d7010a43052082800290fe4c1f902f920f5d03e405e4e03c81dc902e485d701d7619c809c900e487b203b27c0d9005921cc902640c6486d7600c81f4907a482d700d7703a40eae86d241ab8169302ae01a4875241a900a93c32b812ba194904a400a48792606481a49052480920712700ae06248112430903cbb0424072e801243f101f13f03c4032e82e243b101b12058986620262403120e880689c3510151202890e440644c09103112088900440f84f0784038486c2434b81a12050986420242402121e080e09c0c1034120a0901040e04c08103012080900040ff8f829703fc42fe207f01bf105f8c07e03be20df102f80cf8e09f001f10f7883bc01bc61af00af10178873c033c7813c063c411e200f01f7107b8c2ee036e20b71012e01b8e1d700d7102b8865c0717601701e710338829c009c7f831c0317408e21870045d0438c00e03f620fb10bd803d8e1bb0185d05d8876c036c40b630cd800d887ac41d600d63c3560156202b1042e0e58801760cb004b10458802c07cc707980b9881cc43660166301980fce83e742f383a63e079c0d310298864c024c4026301180e18830c408603063820c06e74173a00301fd183f401f4437a20bd003d1e1dd00dd102e880e7076741b3b02ce0f6883b440da039a383340667409a218d008d1803407d441ea217500751f86d402d44133a019c1e9d01a8c3aa01aa205510ca804a8e01501e5107288194069460a5002510e28831403a7781a70114430a2085000510d4ec3f201f22179103c80dc8e0b90039106c881640664609900191034882a400a47c392019220491054e014e8727608901f11078881c406c4701880e88834440a203223064e0488878440c203823c1820082218110408000887f860fe017e105f080f80378702f00cf08278403c03dc30770024e86b8415c005c3f87380338409c218e008e10070c31383ec2089d004e07b0e1760076101b08658005843cc3073003308698414c004c3c38c03e3a0461078e038e86186086000610fd083e805e8703d00dd082e8407403b4302d00cd08268403403d43e0ea006a10d5086c702c74063b0e8e068e86c84164006438748034840a42051c191d8247004743c3a0e1c0921e0220061d0e10830806084104300100fe083f042f800f83868702874043a0dc005c186700270403821c1c0c1df87b003b040d82041c0ac10160c3980198204c10c600c0ee081c0f410ba081d0075060d4005410f20839001907869002904003a02401fed0e20c18801fda04410c200420e00401f8107c085e001e0617ec0b8103f680e007607c37d81b020bed02c00cc0806061e800e81034086a002a07014001f683204090031030ef60440802043e001e03c0e0036020b010e800680814061900090106f68040017b70f00070082804040033db060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd89d64c20743dc617ff0f7e827f42d852cc98bd482a6269930a9904598202a71930c090f0d8e62412361f6d0f2d8ea84195a17889da4c761c14b92b498bff89f843b852349852c8864419fa0a5c9aa4c22844da125498f9e8c2c2729317b505284a52615220d4098a4c20043e420d2114804b9262efa0a5c9b24c2db42f1126498bb685fb2749317890b898256c3e3615c69e24c306c2d8d2c498400820742ffe08a9065482c9c16023ab11d688760c66420b729dc4c294c2e252b898ff18560c58c12389933887b8a7b1316731e684b62610023e210b40496263bea0c269cc4c206c3c360c1b048d8221c138e30409b44c7ffc3bea15f50eef4aa262fa22af10bfd48a2618121e5b040385e243ea20b749c44ce50417d928898bff82bd42c063f098bff8775477c21dc29384c5ffc19ea21d11df087752461317ff04ec857643b060a509284c7b8c2ffe15831b608f4843fc53e09868587cac6d820bd89304c34cc3cd53a098699875cc75a132099d6887fc2441308010ee287fc417e20825069085f62501317d10fe887d4453a13ff18600830243d220a911038833142f120a5b0f2d8306c12361e9b0f0d85f4463e30b5106a0487c61a6616729f78c2c842bb12ef1840e832746d821f3d0aec4abc618361e9a9978c7ffc18560d2b0b968223269e309e3052d8256c18361f1b0ee38571c5802171305568294a76e30c090fe887a6c13360c1b0b0d8296c17f617890b5682ed262e33ba104cd485c63dc616930b88829226ce31e45040c499c613261f0c9d38c30243b7209910fe887a6c13360c1b0b0d8296c16b626b10bc4481c618020c0914d88306c3d361fd10be882a443ea20b510bc4835043cb6091b0f0d4a6c618120a5b0fad85e243eda1f510fe449ac62d5a0b489d58c7714104a0c291d6882dcc2e660a73058582944520128b1847682fb2616308090eec8576415920a509b98c34cc126527319d6885fc276630cc906524acc6196233318b40831c43e113d318699833aa5a630809040e87b8c2ffe1efd04fe877f43dce16b70b5785b0c3cd60d6b0699822cc12661d730685825cc59a23ad10bf887fc419621f0906648232417b13bd18b40859c467a31f310f8448f462fe21ff106588db443e1125d18ee28761410d129d18f4885e2263a317330f15487462ffe1d83067a8570a6da30c711368c5ac42d013ad184048771414520c290f844f34619621ff09668c20043cc20b610b404e3462d8615830ff14c346194a097304598592a5ea30c1d149085e0c61213b51860e8315418c223518ade87dd27aa30c1d0aee8e5426aa31573055987d2a72a30bdd05294a546183a1665132887e0c3eea17bd0b9c4994618020c1d04f18297440a217131d48821143c2a1e591428c35042f421e389028c300410861f750ee987e843e9a0a5495c8c2e643c720d590f2c4f6463b8a26910bff4d6461a6609330b404e64616d20a4494c8c2c0c16d20cd890c8c307414b21ebd05cc4da46165a0a489348c32e4162d3a9184f182ab410a60bb49148c327479230d330f954b24610021f3304b985a0412e20bf09848c76f43ba5209186998762a7e2309e30bff8290c724127118b818294a7623080b064c4ac463fda0aad1af048c4613c6081b0f0d8306c1236088704e3886847541211184f18296c12b60c1b0f8d829ec110e15c70b3287fb42fda0aad15d049046181217c919d085994155a157b0ff687c6c3d0d27e18aea8ef861ad608b30ba54cf863eda1fc891f0c32742c061dc296f0c9a042f1135e18bb685c4a4bc3085f04c885b3a53c30c0904f18796c3cf60a8704e38ea842f1217ed0be4823b42cca0c530b894d3863f9e09910f1f4e3862d221e9104e74c386181223610fe887a6c3b360c1b058d8296c2d0e36a091b0c30042d42272096b0c302413c61e9b0ecd8306c16360a5b0b6385a1c2f121713047685fb254c315d5064c8898611961eb305054b1862cb20bd89a30c246c2b3524618f6285c4a70c30c01060e87d9419ca085f0b5687fb4564209b49dd0c586c17f52ba18ae985c4a67430c0904f1823b42f9217130b3285b1c18360a7a98d0c246c150d21a18bf682ab45d4308ed0b894da862f120bc90bf64ea86150e09c7160087fb245430c1d0ec38331c14ba0ce3055e85b8a51430c1b059d4c2861812159b0f2d8c80417a13721867089c863dc20d409d90c7b9411692b219be082fea664317330585857627a430cab045985baa6a4316c7060d8221a72431d9304414a4862eda17830fba484863e2617129f10c20743dc617ff04998cb041a661efd04fe8b40278431f6d0fba4b086183a0cdd04ee85b8a704317450aec4a0866b023bc09810c2004680208089fe0c586c12752fc18474832626f83161b064349f0610360d409de0c20743dc635c104fe8db0467021fe29ae0c7714103a1ee30bff87b0c2b861efd1760c7f4c3fc536c1840e87b8c2ffe09fd1ea04cb063b8a081d0f7185ffc12661f330b59834cc11661eb30f3585bac2d5635810ff187f4c670215c31ea0c7a0c19392d41840487ffc2e3e1f089ca0c7db42f11294184e6825da62833f810bcc4850612da17ec9f20c5fb43fda36418fb685ab42f113a418604878a41a5217889120c296c3cb60c1b048d87d1c3b0e3f810b714c106580217ec9020c328c14b93f81860e823f416fa0a5c93c0c20243dc60b090ff14ce063b8a17ff0fe98280c3b8535818ee285ffc2fa615830ae14c606450217fe90c0c34cc2c553e81844687d04162136818b2c857624d030c1b052d4ea062d022a818b5587acc2d6522818b0185cd27903177d062c4b2063bea30809a40c580c19392481848d8e206138e2c011840c566c3cb60a871780c7f442fa22701860485fb43fda0bc904a485e227a030c1b040d4b4063cd61ec29a80c77143b0a0c0506524a4063b8a17ff065c827627c031dc50ba285ffc2b0617d89d00c796c540317d11900c7d442f1122018bc48f00612a20d409600c900413c53401940085a0248030c330b1985c4a50031f33045985dcc3e11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28e586048776c2fb60c1b048d8206c14b6159b1fc285e2266cb0c090b638271c2b8e0c1b048d87c6c3d361e1b04ad8f9962fa23f8519004d99610121ee3044287ee254cb08c50468828642e720b3b0b9d8306c2c361e9b050d88196724a17d09fd2c20243b8a1f491d9849e963ffe1ec90b26829b2674b22d9054c48e96100208090618828c43be125a58bf687fb416da25d898d2c200410120c310b18859e26d4b0801040e85cf43ef20c9d0f95822ac1a6617330b3985fcc3fd209210bf848296112a166c9f92c278c2d8e17c71ce249c96500a0b6d1cc44ac9610121d730ec58dde43e112d258fec82e626a4b0a7b1292cf404724b372106004a49613c61e7b04e38f896558a16649712c2aec2b762a249312c5c4c138a16649512c21e417f132258604884442f1216c512088ca12484b3c850bf64e09614320bf89412c7b8c1a160ceb1a224ff16183a17db0ec388d224f8b0b5114a44ef16180217d11f0288f161aa20d409ee2c5b142ea216651a4285f42738b1dd30b894a71614b6095b060d87c6c110e15c71d6249b162e661e729d62cd2a413c52ac5842285c4a658b0bb90f0b48b16138e3c291d504b3163cd20d409a62c7a6c17a124c586048206c3c360c1b048d829ec7542374586a4859924e8b1f850efb4ed1612361e5a95a2c79a417313345866883182468b0c090acd8796c6d5135458ba885e224a8b176d0ee94e5162e661e8a94a2c3004181217d10fe8835442ea23d289322c7b8c16e608f30b9987acc16161eeb1a22c7f8c488b1dc50bff8560c704130458ac2859e2408b09910fe84fe1618021df50be887f4416a2089106a04ce1614d2157891c2c568c3c993d858b0c831625b0b1e19052e4d6162fa20b39145087a6a530b0a910eda8c5c43fa13e859f028324413363fc1056c4ea1658420aa311504ca162fda16651e42c7a1c3e36157a9a42c25ec16361d9a9c42c25645e092885913082a62610b0c1d0bea85af410692f059702830026e0b1fb105a449c1618120c1d04f185ffc148608130ae982fb4129216ad0fac82b64420b1ddd0f814f81619221fd09702c2f043f821f589302c586c17b53a0586048206c3c360c1b048d87a6c3cb61fd11c02c5a442f11280586048278c3c363989048d835b43cb609c71d508f0a42f1123f9840085d8476712df986048786c12361e5b04e3894e42f1121f9867d82bec2df60c1b048d82c6c130e16c7054382b1c59b12cf98bff8342c3b161f6b0aec833e411f215830ab88768a6ef31dc505388251411f12b798eb985dcc1a6608b30ff9832ac67320a989cbcc30041812081b052d835042f120b41159c499e62dd634689d3cc323c15fa3c78993cc7c6c170e3f809e3cc3004183a16a90f548323c10b21fcd103cc776c2fb61fdb060d8246c163616c705438ea84158e213896dcc20742c7a1fe892dcc20042d021fe9059985ccc2fe53eb985c18280c2d8536b98fc485e224d7309330f9985acc1a6608b30f59879ac2dd616ab1a3488f8251730c1d0b8d8f8e43e361f7d0ebe82e1c14b93b3984b085a0256731f8918104cce6100216810470824cc1a6617b2929cc278c73122c691d504c4e63fda2139925485fb27c73081b0f0d8e6241836091b0fa38271c49523aa09e1cc26e43b720b4e9a1cc20043b8a1e71053885a046042093305148ab626fb309330f99834cc116616730bb989cc27bb31f0b0ec585ee411f125d98bc4835b4785129d98bcb826e42d5d21d997ac820027db316731e488b5626db30a29136cc7cac5b322ad986998f62265b30ca10b4048b663fe23ba906054b366183a1fcd0ff685fb4495230d98ebe87df414b93f598bc1829725eb3093312e485a024eb31d730bb9834cc11661ff30f99885625ab316730ab9834cc1566093306058856619320801040e833a45f820c9d166485a0264b315b9068b4896610021ee30fff825c419e216810ef2827543f1a3f99844682a341926172c93ccc5fc43fe2167115d44ce66103a17ff053e8ada25b3308090f95832ac1a6608b30b3985dcc7e313e9996688aa0454313699840e87b8c2ffe1efd04fe8270a453316b10ef28dea259331665053d825ec18360b1b1d948766c3fa13f198f848eb442ce217f0938cc56e43bed3b198b6483132563315b90f674cc662d2a1680918cc20043baa15d51f0c877942d2a3a80948cc3574127a0c9c908cc5bd43dbd3e19840e877542baa15e5054a832725433081d0bff859f418fa0c9c960cc2d843cc21e17054b8305c184e2d89058b4ffa610121f2b065585aac1a6608b30f59859cc2ee616b30f848eb4459a216710af84c7a618020c1d0b5487aa4173136e99e988352a4dd30d330eb94eba64c121d729574c278c10361e1b060d8246c3b8e09c71dc44e3a63d7632690f3182fe241d3096d0ef64fda618b615bb0efc82fe43cc6177095b4c79f419393369848d8b9a246d30d330b99833ac12d634690ee14e5a6123609c694b4c7f342eed31698bb682fb242d309c70b898b9a6150e26489b34c318c2e2526698685833ac7c021fe29934c7e6c3d7617710efc4b1a63d5a35e09a34c77143dc617ff0be98bb0260d316e51f84481a614321e389fd4c32c42ce21f089bd4c77546aa21ff09dd4c2acc2ae52ba984b885ac4604123a98ee2830a42ce21ec90b7987bcc1a6617330b3982ccc59a217f09b54c5e242ea217d09d54c32c414912aa98f48826d2655338810bea8246c15f52ca9846885f4269532b110bf6492a613c616e3057182e4c15a617129f94c76b417d92f298b4885b3a6e530cbd05ba49ca64f920d409d94c30041812081b052d8f4a61a8208910bc44d4a616a217d09294c30243cb60cdb19f085e2242530d490f5685994158a17129314c278c16920bed06228d78244531e1505104f0a63d5a17129614c23441a5d3429846e87aac13560d330b99833ac12d638d097e4c5ab4754137c98b4a827524f930c09040d8786c1836091b0f4d8e8025b930aad0b894d7264d92080092e4c2004103a1ee3068587cac193a36c10efe89b267de2) (ReplayFast.packedGroup 6 0x8150bea4f7f6103a1ee304f185ffc3cd60d6b0699822cc3b16162b0f95833ac12e60c9d1b60896741506093d069e8235c13f21fe30b2687b5c13ea1f13059b8231412da17ed04438306c2d8e3f2504b185c4a4afb081d0bff878cc617a0c9d0f95822ac19560d330b99822cc2ce6082b0f3582e2c3c5616eb0ee18570c1a0a3bbd052b89674182e1df51cde4eef63dc61dcd059b896f43fc61e5305a9829324b7b27ed0f714e6f66102091b1f5e8e2f46d793ebd8ee2828144d7936bd857c89af63dae0c1d0bed8761c198e35dd1fc0829742cc60ae29c5ec7b8c3ca637ec985ec20f41a0a081d0bff8ad743b861e6b06b5834cc11660c730b058342c199615cb0b1582cac12e6174b1c1e824f43c7a164d059b87734447b096d1e1ecddb4182d2c3d84fc85f142df1243d8ad185932707b0c1d12ce8305c69ba0937061a87fd463ba3081048d85f6c3b0e0cc7052e8d776183a352d1fc085f742dc531dd840e87ffc3b9a0b37054a83134633a164d0f3685cf418ea368106284d37661ba1dcd059b82a546eb930dd9bae82a54166e2f5d84b68ddb26ebb16e50b6a49d763b8a0a05047c4ad76103a1ee30bff8ac747d3a15c30f35835ac1a6608b306398332c2b96162b0595833ac3bd609730ff18c674166e1dcd12ce8ee74167a0c1711b6824dc3fea379d9fca8df9475893b9d8fff8234c57da166d11b6830d472920c7492cec77142f8a082512ca4c676152a1ea30b264fa76103a1ee30bff8320c3d060a83069e878f411ae1fe3057585ccc1716209d0b7c8dc72413b1dc50be2827e46e3b1ed7060b877d454c92b1d8ee287b8c2ffe1e030b498224c126e211d052b8c4762c0a0ad6908ec5ffc4c3a15c311f6825aa4c3b081d0bff8320c3d060d3d0f1e8235c2dea0c8d0415834cc3b1616f90f6b8a994182d37ed8ff189fb62d26089306464afb63ffe0a95105248fb62e660c2b06464b7b62dd61fe29af6cdf943fd925ed8f718224c2d26168c98f6c5ffc19d616eb0699822cc1a961e6b06558cbb64d5a15c29176c2cb43e113ced8bff824cc3e660d330459879ac4cf21dc29076c2024189208490b464ddb63bea37e50bf64edb62ffe09331cb687cca46db17ff0f0185b942daa39ad1f364e5b61a6608b30f3585bac44d93e6d8bff8352c2e960d330459833ac1ad6226d9a348570a78db0c090fe887a6c13361d9b060d8586c16360a5b0b6382d6c17f6168705da82fb43fda1f6d0ac6898a42f1125ad8efa894b2735b081d0f7185ffc127a0a830b6a8dba43fc526ad840e87754523215d49956c327415061fe29e56c307413c617fd0401834e2715b1f6d0ef64a2b6103a1ee30bff8260c2d061fe319c083272765b16e9064e4acb63f420b749996c307413c60c2305118338a6a5b3f81052c494b61a0a392d8f7b857dc4259312d848d8331a425b160d113a831dc18020c0904f185ffc14ee09770b7b8295c124e09f705bb878cc6b1a08890fc485a44740a1fd10f4d8266c2b361d9b1ffa8306c2c36091b058d830ec3f7609fb0bfd8261c2d8e179b05ad824ec108e0cc704bd85a1c2cca26f5040987c4c3d5a0b490ff682fb43b9a0bad047b8ce34549a08c50f3b87ec45e0a1fc1061c85b642e061f770b1a82bd42dca0b750b8a88fd2549b0c01060e8278c12b215c50fac82b645e0a17030eee8764c1a821635052e8598c18aa372904714ce3618020b5104688e2141a81358d860083024791a1665053d825ec18360b1b040d8296c3b3617890be88f81478013c8d84f18fc345aea17d10fe88a3d4132222f50b894fc3618020c0904f185ffc1486081317fa8f7142b921dc90be485f443d361d9b060d82c6c10360c9b061d827ec2ff60a470b438256417da0aad0fc9858d47d0a0d410bba8ed4418853ff5843e8a0d25feb0c091d0285e2414b60c1b0f4d899d247eb08090f7185b541a960d330eb9858ac19d61f090ff1875c413461e4c937ac278c66ea171304ac89c1245eb0c0904f1877242ba6178919728296a51eb0c090b638571c18361f1b053d8256c2cca1dc90bc44cdd613c6399512308f9525aeb0c0904f187a6c3b360c1b058d8296c2d8e097b131285e224ceb0c010be88f81463e1327596e482fb244eb1da50552829dc16ee0c77042287e1413c63bb51cca8c1546eaa171293dac2c0c14b93bb5860083024183a09e31c9a87ddc13221fd10f4d8266c2b360c1b0b0d8246c10360a5b061d85fec130e16c70be3824ec198e178904ac85c4c11da20710fa88bd4414ba299105818350419b21fa10f6e85f743eea0cd304714e4d63c6a0c0904f18cd946fca17130bb682fb43b5a0b070b838306c2c360a5b04cd8a802486b081b052d88802506b0c01060e87a6c2b360c1b048d8206c130e17db062c8296412d21e69052e82c641a8139d58f0d85f6c18b20a590b0c8b3125dab0c09192a87e14468a091b0f0d8ef143d36099b16b08306c2c3617cd052d85c1c2f121dad14584dd5611a2176d0be88c9542fda1e9b0fc287f34183629b10fbd85fec2f8e2f5110284f9567b8a1665164c825ec1aa20b1b19f24c95659521e9b060d830ec16761e5904688210c1671305584438f40451293f958b638571c18361f1b0f4d8221c12b62f0091cac278c118a0c631f124d6562ae21ef892cac8e9414ad39958b638271c2b8e0c1b048d87c6c3d361e1b04ad8a512552b16c904694ca56100208090ff08204417b134958ab8877c2492b09910f4882912512b08870b438306c16360a5b0ecd8a5124e2b176d042185dd2562b159b11a287a443fa13d158fb8831825a2b23f905d482a624a2b1da90b404e456125a1592948ac77143dc617ff0685833ac3fc615830ba282f62542b08090ee28eb44194a1e4505a287ee43e1208b10f3c4c05612d20a5c900ac7fb42fda08ad1af04df962d0e39e5058d82d4467cb1d9b0be848f962fb628e5048d87d442b3617d09cf2c221c2d0e0c1b058d8766c2fa21fd10fa88eca275cb1ee31a1485ffa65cb0c1b05838221c7e512ce5860082a443d2227289c72c99a43dc5))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1733045987acc16660b73044585e2c13e61f09053887b243df209f1172582c842f720ab10b404ecae61c615d10f3488f1246571ee30bff8260c16a616510f644e4ae3d620a8c9495c58643c3235529095c2a347c571ff11362830aa6c571eb10ff8498ae14e217f09d15c8b1413c52a2b863c85ee264571d730bb9834cc11661ff30f99832ac7595282b8ee285ffc19721ff705fb8c7a4122e1f850b488a38c2fb523cb86048796c3e7617890b6285d44167129cb9231832442ba121cb9d2585b1452492ecb9231857426d9729251365c5b142f113acb840e8e34c19323b2d04008326459922ab29265c89042f1138cb9ac089824729530cb8ed08acb2419716f504cb4fd2e14b61e5b060d8246c3bb61f4711a54cd2e3bea336491a5c761c42253d4b9ac0898245229354b8f5c82ee4162d394b84008207411520ca914124f92e3cc639429725c77141a8a0af89325c23143bf13a4b86048278c3cb60a8704e385e2478521dec9225c306c3e8d384b840e8862c2cf1304b8b9285894124a378a97c5c77d44259378b92ca879cc2e661df30f458e62c14d21679056b4d62e15f236a513ae4e62e103a0ad718d28862e2eba1e789f45cda2c71162f229b45cdbcc73262a8a9d45cefcc3b892a8b96058a22c123617db0ec38331c4226388b8adc85d5a511717ff0f2d82a1c138e3aa10bf6878b46ae609370b0182f94111a082b11b4830aa4a170c01060e8786c2fb60afb0ec382974610a177d0fea821542f7a0d4106108216258170c0105308ffcc2c6e15e10b708a2e41a813ff38ee28295c57e63df31df9c2c9468e52bf38ee2857c41a4a0bf09ef9c5ffc2ce609730ab9834cc11660ab30f95835ac3e963be29b79c30242ffe08f518798a3cc2c6e0af5049b8305c538a29731c924a3ce3bc20c169879c9dcc2c6e3d73048d8ddce15f637b293b9c5ffc15ea0937060b82ee46f393d73860b82ee46d4535738604886cc13c53973842a8350252e71e1b11888246c5f9217889739c7b8c3ffe164d06268254c3cd932738bca87e5478e70a5d050a8350268e71dc504528d1a419d621f112ca481ce2fda16ad1b244bece123637b38ec38331c7da53bb386048278c130e1d87060d8246c110e1e5b04e38ea842fda21b38b5682ab45d4217889b59c934c3fa926b3852e828544f052ab3857485a0265671ee30bf187b9c2d6e3ac91d748eb4271670c01145c8c2ce15c232329059c200412660bf3067585a0468d216b10ff88ce943ce609730ab98fb642e6608b30559830ac18d6176b06b58302c74670c990b58888ca646709e106a0488ce1002081d0bff828043b522cc90f60830641a7a16c30ae1897b42e460903069a85a3267a70d330b398f74e79a2279896e9c20043d621ff119d2859cc3b52359090e9c7ba419393ed3860e8934c754616e30fea820d43b7a0bdd052e4f34e3d620d330b39877c249a730d9060e4e34e1002166106b085a0241a70c1d04f18598c18c62753852e87c8c2e252b538f588d25266a70c01060e83464123235539631829724aa73893052e4e54e3d2e0af504cb4c54e183a17db0ec38ff147b2630149329c5b143eda16650ef68894e5b4609e29e29c2004103a2d1511fc8327419320a990f74894527f2717f50fe84be4e17ba16dd0b7149e4e41221ef89dc9c23442ba12b93865c82aba67271e59069c48e4e107a34809ec9c786479012d9384fa87a5a6b27081d135c85ffa73271df5060b4a64e159a159698c9c58dc159a0b369f49c30742cc60ae31349c7af43ff13a93840d85c6c18361f1b0eed87d1c5a2534938efa87a5a49270c5519a24e24e18020d1b0fed8350416320c589789c5f6c3b0e31129389c599476270a7b0f3d8306c1236098714894b44e170e21129a89c278c2ba609d30fba4a44e2fb6311386638844e183a3f811aee82b8c18b20bbd052e4a84e183a09e30bff8290c15b21f590fc98841270270ca70b488309a602709e30f5685c4c3d8a095915f182d3a77c732ed0ee14af8e18120c1d0bff8290c3d5a094914f1884143eb129e386048278c3d5a09490b8982b643d8a09589d71c30541a812ae38ee285ffc3ffe0cb905578a514172d24e38ec8826b4169128e3848d8c38e2b360d3b0f3d857443eb208390b324ed8e11ba15790ad582acc13153d63867e8b9225ac70c090f3d82a1c2cca17c90ef64c58e13c61e7b04e3898925cc70d231c8a4d98e165a15929331c2f3c132224630f7a87f4244c71ead04fa8ea8258c70d6906a04d18e7f020c589231c7a6c506a0c1b04c38fe0240c708010bb0877543d820a9893d1c7b8c13c60c830f298774c42421fe296d1c314c3b5935a3860e8206c2e360c1b0f8d87d1c170e30d905714da8e101a38809351c5fd440893aa386638e50c3afa0ae29151c5f7414b93ca38404877143b0a3501069182de4128a1e7904d887c225e470801040487ffc18620a310b18878c41a1209570f9b832dc3d6e0bb70680878244afa16370fe6834143c66081d0bff8990c2b861e6b06b5834cc11661d8b0b1587cac3ed60973064e820f465860a5712ce8970c166e0a4d05d68f0f24b8726c3057c87b5c3cc60c171ca18bb0e101a091b184049b0e623a1dc49d61cb0f43b892ac3848d8a7826587081d0b5182cf42e7a0a5712ce89d744186080d060b4830e568617a3062682eb4728631a10bf64ad0e13c616531ca18246c138e3aa11e148a78272870c1d0ec38331c14ba0ae3056e8338a6c870c1b04c34990e103a1ee30bff8320c77061e3d0f29832743e560cab0699822cc10561e6b0b758dfb43b85278385ca83502770717ff1efe8770c4a0609f5040e87b8c2ffe3f03064e820f41506093d0ff182bac2e661e2b0b2682cdc12da15951c0185fb4110e0c1b04fd85fec2c6a15749f81c7b8c11560cab0b99822cc3c5616eb0ff182d4c149a223d059b4940e103a17ff0f01824dc17ea2603064e8d00c3e552603840e820f4127a3803059b859342c5634038699820ac4b793803860e825b42b2a17ed044382a1c1836091b04c382bec14ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x271505e88a4942d2226ca9a9bc80dc2cad25378fa38331c1836091b040d8e49461012e379d1b82c3c76262fd69d1bcc8dc74d52a3785438a26a646f0c01060e85aa463d2282b0efa8ab0c2fb52837901b831da606f0b77101bc5b94442e1dd497ebc302413c60a850b428599257af0c0904f1830b4145a0ce70ec78797c137e1dbf0ecb877b4110e0a87060d8246c1036392517894cb5e478a15d0916bc34ec47961f850b4882b6249af17f11aab87fc251af15d11a308bc4a41af081d0f7185ffc16460d23064e87f8c2d0617ad0f518234a5aaf0a1913254d55e10020809045882ac466613157962b85fc242af16771633829da5caf08af16338573a4caf1e1b1cb489f9a54af08010404825c477a13c5799e885a0258af080117f38202248af0801040482ca42c2e2c1716f34fe5e1002081d1a738ba5c68d20ceb0b75834cc11660d4b0655877542baa1ee518cbc2794193a1e950b404ba5e6ace2de69b4bc302413c60a850b428347c192e166504b6877343bea24249c4bc246c669630978f0d8e492412f16e5178b4fc5e6b2a1f16978bc20743dc617ff0b6a8b85c193a0a95049e8565c1586096d0ee68780c5e261fe3048d8f21a5c2f08090bff8580c63023b21062482c42442f080104048b05e1a961f4b069982acc12661d730ab985fc45fcf1ff1114c8acc24fcf081b0b8d8306c3e361f4705c38f59a5bcf16e50eea4d79e3e8e0b871a234e79e3d62171694f3c248c11b931e792ad8a39a43cf081d0bff824cc166616b3069985ccc3d661ecb0ee585aac46cd34e78bff8f3b43c063f669473c207464b63e9b064e4fd9e3dc617ff0f998d64c76da08b305418b7b246cf3c6710354f59e2f9a3f81148d4d59e103a1ee30bff8352c2e963e6d0699822cc3e560ceb06b58770c2c061e0319564f19e55b617fe9633cba9c48c62e270ba885b142ba23ba7048d85f6c3b0e382712934ee9e19b61f3b0f3d8271c504e1665040d85c6c2eb20c1b0f8d8776c170e352c9753c302448c62e270bc487e142d2215d106a88949c1236175b0b1d834ec3cf60c4704e38aeac61c61665040d8ea4c3cd23013060d85f34173637049293c30043c3617db0ec3835043cd2352c9713c307414b61e5b060d8246c3bb61d871e13cfe046a5a0c5904b48b612704f3f811ec24a09e18020c09174387b142cca1f850bc485d443eda1fc90ae88a72c16b228509ae3c200410121dc50bff87ffc2e021f0105f085f843fc20811060885c242c4e172705d38319c11ce0ae704f385f9c590e08b9065c85a9c194e0c2705948961c3bc2392506708206c14361e1b060d8586c12361e9b04438236c11f61ffb0f2d857ec138e2c010efa8911a688f3f81128d4911e6b0e163506048234451360bd11c0985e242d8a1f6d0fe485dd43aea0b4d0fc1829526b0f0991191d4961e1a0a24630efa8ef142fa217511d024ba1e181209e30b898a494108a16c515d585e22790f165310e54b21e3b8a17ff1d6d89eec680e0bd30fe98309468d20ceb0575834141a6617330f6582c2c184e0bb90efa88d6c3cce17ff1abd87f442fa208d105a885a9c59ca329506b38790c764225089a03ce5ec4af60ccd1c5d83414184e1dcd0bb3877d449f61e6b04b5835ac1a661733045987cac1396174b157d8fbec76422b7a9f7dc2074193a0a950b6a85b9456f52afb840e8d3ec193a0a9511b68adea69f72f7b0bff493ee2ffe1dc30ae18f5ec2d4e377b17bdc580c56f5377b8bff894243c062b7b86538359c46f7246310224f5ee11a217d11abdc918c194d257b86828a5ea72f715b906534a5ee184e0bb9116d8309c17723a6a9b3dc7e9418ca2c010b638271c1836091b067d8ff1413ea387b860e8942c19fa1fdd041a4feee123629e119358e8aa4f770a6110dd8309c724a081b0f0d8306c123608870f2d8271c5802289a90ddc333451763469067585bac3f9a1dcd0699822cc3cce176706a5832ac7c3138bb8fe68799a51771e331f9d82ee4184d3f3b911d87b8c2ffe1fcd0f3385794184e28891f848e4941ace31ed05018206c3fea1fe31ea58329c183616a704c88a8ee3d36323b846882f4244770d05040e85ffc3f9a1dcd0f3385d9c5eb63cdb06138300c2b861df51c9285c6c3e360b871fc08fb6c193a1f2b06998352c3baa16e5136d4fb6e103a093d11b689b6e4fd60d669d6dc2ca4184d2adb8b418225418e922db99a58b00279b7081d0f35835ac1a6608b30f9585d2c193a0a950aea4bd6e103a17ff0ee18ad243cd60a95114848d6e3f9a3d5b9c59887e45f66308092adc20742ffe365b0ee18fc241ad61f5d1a644d96e103a0d5d05ae8a2143ba9325b840e8d16c127a0d3d15304d16e103a17ff0ae18f9b41ad615d5045987cf47621379b8648835024f371fed1dcdcd5cc2fd92b9b84fd85fec2c6a17749ecdc306c3bf615b49acdc57543baa1ff10bf885b04114216809f4dc20043e5616ab069987acc3fe60d4b0b59832642baa2063196c4926e2dea3bb3138d4a26e18121df5104dc5fb42eda1f6d1d1585e224e37096d0bf68221c150e0c1b048d85b1c198e251b85718846c2dc5291b85718986c2dc5211b860e8278c10c60a6313a94986e183a09e306518228c14ba1fa30b894b06e183a1d87066382b8c2dc60a6310204806e3f0a37049ff5c20042dca3e810f9a49fae181209e31c928338410360a1b0f0d8f8e41836161b048d877343d361dfb0443823ec3ff61e5b04e38ddac2f1230a10fb687d4417da236b0556832d42e261d750bc1829526ed716ad0f4882fb43b6a1e7505e848dae18120bed0b5685e2461421f5114b5c32d42ee9316b9f1c885ae724a3e6b92408bc4a5cd73a6b1c92877d47c713a6b97898246c5901326b90fc8cda46f653c6b8b4b820342f3d346b97d58a86248d7087115f94e1ae6a421fec9435c598c3ff1306b99a98316240d70c9d0b018ec825f5716ab16cc89eae3d663bab8b598b34257570c010b488ecaa47571e23040787ac412f135ab84698a6ac43e21dea94d5c2004101208d305f585fac3fd6) (ReplayFast.packedGroup 6 0x7ec18fc285e22bd831e1b1cc48246c2eda56c19d158a782cd831e5b151b51b0671a60c99316082a62d583332d062b8bb0c198d52c184068f56ac58308010bf887fc43e420ac10b4053306715a1788ba60c20043b8a081d0bff87ffcf0821e6504b28359416ca17650533830dc3e1e0bef0ff78597c12be0b5f066f877541a960b4b0ba5834cc2e6608b30b15833ac13960d6b1a349250411720cb9069782b3c152e0b29172f525063dc617ff15a48f9b43c060c83056787f8c6b020b530f29834bc109a16b9062f825b4152e0b291614877d457360c1b0f4d8221c17a20d110f9a878b43c660becbc20c7ffca10217290f938795c1aae1e0f048785c3c2b1e0b8f04278793c4e326d810f0b51e0610ee1605040756e06143208c50b32829ec3cf60c1b048d8261c2fb63140b6c0c2ca41a0a271f0ee285ffc3c66768138c0832e49d0217f6b8c0dba042fee2b1f0bff8e52c3c063068b740c7b649d03215f0efb5da063dc617ff1c92821dc2dca1dd506a587d2c1a660ab30eb9833ac2ae63ad12c408fc243c061df70ff18e32c54be17f6ac40c7714124a1ff10f588203aa1031dc50bff87ffc7bfe0cb70b8f9e4042c061ee50eea8352c16961f4b069985ccc15660ccb0675821cc139615731a34883fc2e4a092534009580476417901bf0087ffc15ee2de70ee28d59c2e4a0925101b5f8063b8a17ff0be987f4c3e4a4800ab00c20243ffe0af70ff888a6410920b10a500c786c724a2526a900c95bc2f9a2a76a100cdcc43cd57c01840d8786c1836091b04438796c513564019231899d42fa21f511d025a0062f6a0a34a400c2004103a1ee30ff18d39c19d616eb0699822cc1a960cab0eea8c65c2ba93dff840487b8c11323c5f058287c14110a0c850bd38575c17ae0d0f0bf782c7c193e099f0ef18d3fa59ff160505d74d3fe112e0b2905dc8d57c687e3f7e907fc7b9451113f7f8f19834146d7e39250f708206c3c360d1b0b8d8995c1836091b058d87c6c3af6163b0afd85aec170e16e5048a858d47f021dd504bf82dfc1a960bff0699877fc199615ff04ff87bfc2f6a0a350efa855fc3afe16ff057f833fc11fe3ebf0b3f85dfc3efe08790f3f4fafe12b22a5f0f2c4dafe3b8a097716f38352c2e961f4b0699822cc156609330f95835ac2ae6275f0592822942fe2213f0f17820043bea08d1114c85f442d02159b04b88246c645e091e909fc20041a961f4b069982acc12660d0b0ab985fc4629222990b404d0fe14c21e3304bb85ffc59a20b61049982ccc3e6616b3069985ccc11661eb30fd98352c3d961e6b0585859ac2d9616ab116f85b942daa2ef10b0187b0c3b062b76916fc5b94103a17ff0b6a8bd7c193a16030f6182e0c3f6a2e1697afc2a547e9e091e93afc5ffc3b8615c30b018db04119e2c670f174d57e3b8a17ff065c878bc5cbe08ce90afc78cc1a0a2c66972fc34143c662c671c928a97e3bea08d1193b4897e4cae39249e2fc200410121dc5118f820c418620a310b18878c43c4e09570eeb820dc3e6e1eb705db8580475160c17059482ee4609617ff1ff98d59c14c22f230b0187b943b861e6b04b5834cc2e660ccb0f95821cc13961e3306828fa2c3b9a2f8f059b49c7e68d20ceb158fc34cc1a962de6918fcf5dc14c2250f1c8f8947e177232589c8fc87bc142e1f97062b8765c144e1697048b878cc1a0a16170ee28b34416c209330f9985acc69ce0d33045987acc3e4a3d910fd98352c3d961e6b0b6585bac2d560d171cb78b89c146a3a41104b487be18021dc5060e85ffc16522d6f0f20825042b6e1fb70b2b8b34469ce0cb9066b87d5c3bea08d1068285f443d36159b060d8246c130e17db1e134b5be1a0a3aae9ab7c32f418b1256f8be68f9aa72df1dc5040e87b8c2ffe2cd10f3082d8412660b330f9985acc69ce0d330b99822cc3d660cb90fd98352c3d961e6b05398772c2dd616ab112787b941aaa0c9d0b4182b0c3c060b35049a87f8c43ce08750636831426d5f1e69064885b62755f0c010604888bc148216410508858443b121de7040b8349c2ba22cd105b085b943d36159b049987ccc2d660c1b048d834cc11661eb30b6387ecc1a961ecb0b6585aac5f1e2c010fb38c8be3b9a2f129117c90bc2bee0cf70f7b8be2a485f1dc50bff8b34416c209330f9985acc69ce0d33045987acc19721725049287ecc2ce60d4b0f6585b2c2d562f4f16678763c149e0d4f0f1985b945f1e098f0ee68b8da599f09e314a78344c3c6616e517c7822fc7e9f1dcd17ae4bd3e18020c1d047283394165e16e517c78297c3bea08d104b68e53e55121d7494a7c278c689e2a4f0f09878cc2dca2f8f17ae82afa549f1e3315eb8b8da449f16d5040e8ae3c2ffd344f98278de3c2b4a1da517474c13e3b9a16e5055f8be3e731e16d49bc7c5b942daa398f1ac74ae3e112a0c9d0b018b85c3f6a0ac29ac7c7734167e2e569cc7c20743e2a0a95051a8b85c19392e8f91478278c3c2615af0f19877d47ca9228f8f19877342cca0a7b0f3d8306c1236081b04c385f6c7f02352d062c8cd4c5a1e0a2f04578ad4c2c5d2d0f86008a4ac1839250f86048771413c60a850b4287e9c2fae0b0f040f85a7c3b3e0c97059482ee43c660d050b32829ec3cf63b13060d8246c3b9a081b04c385f6c2aee0d1f1fc08d4b459a20c5904998d39c66a617af069985c94124a1f6f137bc7ac42ce63494957bc24bc65ef0ccf0600877d411a217d10f4d8266c1836161b040d82cec12761e3919bb858641a812b77851a8b85a66ef1e69064887d627aef1dc50bff8fe5c11720cb90b928249448ae1e331d3b4b9de78921e9a9b3bcb004712e09c69d3bc3414576d2a779c648e49264ef0c09040d8286c3c360c1b0b0d8246c3d361ffb0f2d857ec17a216350b4889c546d952bb79a9b8a0dc606e2eb71f5b886dc406e0d270afb833dc6d6d21b7901b855da7d6f20370f7b4bade406e16169b5bcaadc724a203710ab4aade1812081b050d8786c1836161b048d87a6c3ff61e5b0afd858d4406e1677053b877d411a2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26e90ff9517c6100208090ee2820743dc617ff136c967442d0209710b4a85fc42ce61e7304b9855cc1a661733045982acc3ae6160b0685821cc15e60d6b0fa5859642e2209d50af2832746d8215e90b618d724504a1e930b4982d1475521f08bfb8c200410121dc5040e87b8c140216b10ef287fc44e1216730f39825cc2ae60d330b99822cc15660c730eb98582c1a161f2b0ad9821cc10960c2b0b2587d2c13aa16592e388327494e21f090f8882d1413820ca50bae87ea42f0a09930b46529c610120a0905288a454165a09230b46571c6103a093d12a4531c61802081d060e82d042d621de506a087fc41aa21573055987d2c13aa0a95064e8597414ba1719124987e0c2e7216c5046287dc2d76308010600820742ffe0d053798856bc185e2b15048d8786c2fb60cc7199682dbc3b9a1eb134d082afc3fe259d10b39855cc1a660ab30ed587d2c46320b430fa19d2c42d020b410ef28350413aa1619054a82e64193a15a905918ed8ae9630c01040e858842d2a0d4104ea879a42bca0b99064e87da4143208bd0ad1877bade63237b05a78ac54123667318f0d85f6cf6631d871a968fe045a1e0c58b998c5ffc19ea0c950aea50cc63b8a081d0f7185ffc3dfa09fd0627831fc2c3a1e1d3318832e42d5e17cf04c8904c2c26370a11c92504c611a20bd10f4d8306c103639252b18c341446f566318ee28307413c666d105e983094114a5ed106828e49410360a1b0f0d85c6cbd820c1b0b0d8246c3e361dcd0f4d8221c3ff61e5b04e382e1c3e7e3f812ce889facfba216b10ff8859cc1a661d730be79d0442e060b0311b58fd642e257dd1840085a0412e217f10b39834cc43b216af1ac385f3ab3a3093328e887cca93a317ff300887b0aa3a30d330459859cc2ee652e0af68c341446f617cea768c7f442fa256d185a88b392cda30801040485ffc2d8632b30f35835ac1a6608b30499875cc12e623d0b668c77142ffe68d1057a880dc7bfe08a50b928cacad1a3168f069f9c34618021e3330a88296c3cb60c1b048d82a6c3d361ddb0f0d8761c724a1fd11fc2899d42f2217c106828d4b286a31dcd10a05f546100208090ee28229468d20ceb0b7587bac1a6608b30f59859cc3e6608f311e8585469ca21ee106828273c48c63e04a728c30049f22091b0f0d85f6c3b0e0d411c928d4a43d360c1b04fd85fec148e163505a893146180217ff0521834147f02352d062c8b43c163208611ca782dd42eda0c42bfc8c302413c61dcd12d253e462b36175b0b1d834ec3cf615fb04038311c2c6a4390b9c8c5a545ce60b0d04ea50e46139e0c01060483414b322392506a087f442fa209511c02566461812081b050d85c6c1836161b0f8d82e6c3bb608fb05c38fe0462d61dcd314887f442fa23a05052c877242eb21664b148c3024183a0ce11f5f962442f121f510fb6875d42eea09bd052a5624671c21f8515098dc12e1230c01060e878ccaa2239252f88c5aa43d5209a90ffb82fdc13225b113df08296ab6230c091ac387a6c13360c1b0b0d82cec12761f59055287e146a8a1e38aa88c206c3c360c1b048d87a6c110e1e5b2088944462b5e3587061750446e1421dcd33f09d84467a61d72bb08c2024181252e10f3985ccc15e6741105f6878b42d5a17890ba487c2419620a4906888c282e8230809060482eb4c2c20c090ba488ea42f121f911c7082f42c0231e6b06b5834cc116609330eb9825cc62ad57e1952b85fc2cfc308af1ac38573af7c30c1b151d56f862dd61eeb0699822cc3d6616730f99823cc49ad5de18bff878d415ea35c71eff5578617da0c090fb685e243d220bd11314879d42b1a2aa8b0f0c7784143d41e18ef08323afdc31e590f1c57b86181241211bb6832b4728156e1854285a143d0a2af6bd70ce54c2ffd5ae184ad8a7143e3615c7160054b8675a23dd2b170c302413c61e5b05438e904185a0a2d04f65538611a23584b270c55c43be278e18f5882dbab1c30c01060e820d464e61fd4a870c30043c3617db057d831643faa083504308eb8aaec30c0904f197584185a0a2d31b0989842bda1fa53f3058d8614ca17a53f30827b2bac375610bd29c98474817561860e97984dcc2091b0bbe833f47691696198658300292c30a8704e38b004758961618f8487db46d717e61aee082a1abcc309c725305b986f94270a1160085b1c138e0c1b048d833ec3b0e5720a530cb00492417261852d96a843cb5626186048278c185a0a2d0ec7826fc3b7e0c3f0ef682fd4110e0a87060d8246c10360987057d9bc8280c3081b0f0d8306c123608873bd0c796c7c8157a19b2085fb2cf4317fb0ffd8306c2c3608870f638eb12e7430d390f5287ce2c74328ad1db650e8612360afb2ed0c2bf417a96da1859d85cec1836161b04438596c3d8e279aacd0c56e4199d69a18f95832ac2d560d33045987acc2ce617730b598935a9d431fff057b5da863f4a56a186328b0042d8e09c72d50c306c12360cfb26e05ca8618121e5b0543881cc3fd97ca185fa8eecc924270a1048d82becae4164a18f968e1ac7acd78a184f1828cc10661712a450ce5143ce570a18f0d8e62412361e5b04e38d5cc75416f21860e9d7047ac65721860083074106a1fd5040a8305496433973052e5cc8618121e1b1cc48246c3eda1e5b28e08898c2f117521bf1087e7aaa43091b0f0d9d7028a43080906248212411196921af1087e7a92431e5b05438271c77363aa0a090c77d46bd97e21b8e097886152e1d772de082e7c101209cd3be082984724a1ed5040d8786c1a960b4b060d8246c1a66173304438796c3ae6162b04398272c185647c11ff587c243c5a1df5144d82fb43b9a0bad33e08317aef831df5320082b3acf831671062651f0619620d2d044656f06101a235ab5e0cc2cc18014bc18ff88fea42fe153c184fa97b04eb8261c12ee0c246cdb830afb26e0ce1ec7f8975c1ace083002ab831fa3052e597062ffe1e03049685cd2b38316e10af08350293830d330bd55c7062b720acea8e0c85a413c561c1854389924ad81) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21f9041a8246c2b363aa1055a8fe4ab6730c0904f1934e4150a168505878767c177261e1369cc34144e254d39a29c877841a0a0bb93560514e6e1423bb3249c944e2d27316b13d1c524e683c20d051d3c544e6d78224d33730504e618020c1d0fb282394146e081f0faf85b7c87425e60bd1cd7f6480724a38b51cc7a4470c14a39ac1c8eb443ae60b7315bc8c8ac1a6617330ff9820ac10d61e6b05b585fcc746558398ff8859cc2ae60d330559824cce21140399f6c89d6464115fd98f95832ac1a6608b30b3985dcc641147d98b2a9f54417721e3325ecc307413c652d905ce85e742ffa1ffd068982c4c3bce15b73cec910643c7d79d98f1a85ac43bca4a69393487abc3fe208d10ab982acc3e9609d50b8a82dd42ff61ffb060d8586c3d360a1b1c9293b42a5b30c0106049f5642c820a110b08824442b121d89040b82f443d36099b0ecd8306c2c360b1b0bfd85b1c16f60bfb0b4395d6488320b66abacc78d413c63ac50be6929a43d4e27150b8982ab43b6a656904da5f566bcb25d59bf2c878d4e4d14d59840d8786c1836091b0f4d8356c3bf608870f2d8271cabc151598f96997a2c2b33bb31fc08c5aafcb3441939345796618020c093f4c8790412821e8904c487edc94b24419069b52966103a0c1d04f1878d42d621de53fb887fc419ae16730ab9823441a660ab30f9587d2c13aa171520cc82f443d36099b0ecd8306c2c360b1b059d85fec130e17870b6382f1c2d0e43511d6285cdc152a0c9d0b2e829743eae1f830f0c8a4847f021f750b9c85c4c3f7a1eed055282d8c4e21419984c887d5afd330c0106048278ca9320c2d0516858b43b1e1e5f05f68221c2d0e0c1b058d8206c2ff61d9b06a082d442fa215a10eba55266181209e3370c85a143d0a0b0f040f8767cbc321e352f8c5026615621da919d257c66180216b13fb887fc4125e16730468834cc3e567d1906a08206c18360a7b06828bf5afa330c013f0c87a6c3b360c1b058d8206c19361f9b059d8261c2d0e1e3921a88268498e20d1ebf0cc33842fa15e19a20c8787adc335819220c85a3c1a7e085f38688302413c617cd1c6495064183608870ff685fb4195a08ad0fb685db474915419852d8e494bdc144198bff82bd4e98158198600830743c6a7de90fb28239419ca16df3fb89bfa6165e08d112f082f443d36099b060d8586c14b617fb0b6382fec3aea357304da5f7a6180275e90fc085834a49175e9a6b485834b3d165e98be687fb48ad24120acf4c20742d621de529249fdc43fe252690ad7859cc3ce6157311f28df941a661733055990d443e5615b30439830ac3e960abf04ea82a54193a1619068282e6416de15a90591963a6138220ed0f88523a618121fed14e295e82c1d30c0904f18206c3c360c1b048d87a6c3cb6163b04e382f446b0e1e910f2c85e2447961f6d04218c9d2fad30bd12eb4c78e413221e58a6b4d55a494d27968aab4c5834a4d165698681834528ad3252504435e5a61a0a6f30acb4c3004110e6169060d87a844f81616986048221c2d0e0c1b058d8296c3b360bd10f4885e242d8a29b0ad34c271cd4d3091b184b529a6fee27269a62487712a4d30801060083024103a0c1d0bff878cc11320d050f7083384a49241c93c94967444db2168104b885a542fe216730f39825cc2ae63df3069985ccc11660ab3067a876cc18e6162b0595831ac1ad61f4b04ea82b942bca0c9d22f89cca42e926f291c9285aa43d5209a906a787fdc11a24ca90bc48296c2cb65ae1060d8586c3bb6173b0bcc834e43c721f6306418210c154a16c306018d3c299531e910b5682f443d36099b0ecd8306c2c360b1b059d82fec2d0e0d391554859d417d96f2986048206c3c360c1b048d87a6c3bf608870f2d9c2242f117329840e87b8c2ffe1fff0f2882a841a7a173d0b61879343cda15e304815e4a618024a2906a08206c3c360c1b048d87a6c110e1f470f2d8271c9e927f91351487ac4d1917a298f4885ad471116a29a01499f8294530c01060e87aa413520d4f04c787734db4260290ffb90d4411a216870f1c82c6c154a1d9b191287a4417a16029b0e4900a6100217ff0ff8859cc3ce609730ab9834cc2e6608b30559824cc17961f2b0615831ac1ad61f4b0b40830348b9236c10b61896f4120545c984008579413aa212b0b9083284124638e4b0e4c7ac4181d41c98ee28789418520a291d688c0843ae60b730bb9834cc2e6608b30b39857cc2d160d4b0585878ac2e560c8b06559ccc48e921eb106789ce44181e68c986008350410361e1b060d8246c110e1e5b04e395d229e930abf0ee68ccb2ae930b6f3fc8829ba8e93080106008b24457e63439045087c846cca09d50af29c924fc920d41040d8786c14d20c1b048d859e43d3608870f2d8271c16de7f9133f05f92618020c1d0f54826a41a9e1ff704c78583c11a21dcd04629b6843c7172499b6088822a49308010ee2828042d621de520249312614523ad10eb985dcc1a6608b30b398352c1056092b0f9985f2caa114049840e87b8c2ffe1ff1114c9fdc42ce61e7304b9855cc19ea0d330b99822cc1566094b05e587cac18560c6b06b587d2c13aa4189060682654151a088d050e824f4192609030b61506261802081d060e82a54193a165d2f848350410361e1b0b8d8306c12361f1b0f4d875ec3bf608870b1d82e1c1a2a70892444830bc169e1e59052e87e0c4795488984c88c282e1131e910b568aaa417a21e7505f657c2618025f11060e53c2610021dc50b409842412e20c291d68875cc16e61773069985ccc11660d4b0f1585cac5922733139c8554263dc61fff0b588779417e2225906068fe62e21320b306058eb2ac21308013604859cc3ce61573069985ccc156609330f95877cc18161f4b0b4082a6419323c530650859a42bca09d4b604c200410121dc50ff885fc43d620cb11a1c89e64fbe220b30b408c0841a660cb30664857cc3fe61f8b0625820ac15660ca5054c87f2c2f0a166906068248c2bca2388bef8c200410121f210638832643e12) (ReplayFast.packedGroup 6 0x16870bfc9be546cd17255868c82972a4ab3f810bb18561c2ff2161b04dd5b15614321df90f5d826ec2b760c1b0b0d8246c3d360a3b0f9d9f5a2a0ab09d73cb29d454c52a419931ca5be5613c60aad0bc982fb42dae08e305d687ac42d460bf10f26886042ce56395860e8278c17a21e9b04cd8566c3b360c1b0b0d8246c16361f7b0bfd8261c168e16c70be382dec17f60cc704bd8fe042cca5315054e82954e52a171306b185e4c11c572958bb68210c3ee962958ee28307419ae1e4520cc82f443d36099b0acd8766c1836161b048d82c6c13b617fb04c385b1c2f8e0b7b05fd85f6c198e097b1fc085994a62a0a9d0b2e87c64cdca1798a98ac307413c60a5d068a8ea442e26176d17a85d456183a09e30b2282a94c02a7c151fc09066417a21e9b04cd8566c1836161b048d8276c3f7617fb04a385f6c198e5b850ae285e64102616d3047185f7415457c1584f18261c2b0e0c1b0b0d87a6c110e087b0ffd82f442b8a176d04e98a5ac17d960158f629df94130e0c1b0f4d93f9683320bd0bbf2c307413c63f81287282644d9ca0a9d0b2e9679418360b470b638358c2e260aad0f918340c14a608e305e38586c118d59e5840e8776c3e8e66e50bcc87da42dae1eb12fec82fc4193a16730ad189e4acdcb081d060e85f742dae08e30f5885a8cbfb20bf1064e859cc3bd22792b672c307414ba1e190fc192394183616db0eed85da42f3148e5861d82cec672550e5860e8278c17a21e9b04cd8306c2c360c3b059d85b1c16f60bfb05e385c4c155a7565052e834543c321f8305da834e42e061e58bab2cf5441a060bb4b2b2c358c2fba08e2bcb2c7e4411a20aa104f48335ae2cb1db305d9985961a6617330b3982dcca5c16e65860e8fe0468c6352d0afc83464454608e2ad32c300418120c1d3bd2876042b3a0c8f36689f5443c6a526906829519663d21ddb05ed85f6c1836161b048d8296c16f60bfb0acd82a1c1a2a17d138448c802ef4b080137129b34413be59d10b40858841a0a5aa526e291814181239250f708206c3c360c1b048d82e6c1ab60a7b05838796c138e76a5275285e243eda0cc505f68894c2cc94ea58b4887b3aed4b0c0904f18c284dc0a212905f656a9618124dc523028e4943dc2081b050d8786c2e360c1b0b0d8246c3e360a9b05cd8356c3bb61e3b053d87e1c10b615db043d87fec3cb6163b0afd8271c170e08f11f5f858d47f025e2529929841461415325860485b44da4a16650f24894a2da4b0c09060e96e142f3261250bc885e2412d21f6d052e85dd4137a1d74b092c3024111209493dc25789611a24af8b712c20043c6a55c504ef967442d021621068283004bd0a4dc523e293b4447ca334b0f4d8266c2b361d9b060d8586c12360b1b040d87e6c14b60cbb0f5d87eec2ff609870be382d6c17760cc704bd995141a8147c5860e8e4943dc2081b0f0d85c6c1836091b0f8d87a6c3af61dfb3cc253716110e25251cf25571618020c09060e8278cfaa25269276888f946fca334b0f4d8266c2b361d9b060d8586c12360b1b040d87e6c14b60c3b059d832ec3d761fbb0fbd85fec130e17c705ad82eec17f60cc704bd83414ba8a0d4116729951411a26345055285b1466ea17890556898a410423b710ec98340c2e060a5d0f2c932a47f024eb8b1a2df6142ee21f6d14a857516100216210b409b61412323462b2a2c3004183a09e30f4082a44e08a5a450b329f614ab0a17710fa887db417da0aad0b898bd4414ba39911a965691618020c09060e8278c198a0ac50bc485dc42e2616ad13148208410f23b710ec98340c14ba166313498238ae08b0c0904789f614154a57850bc48b5d43eda0aad05f655e16181208890b569ee1662d215c4adc2c30743e3215bd0bde8a4843eea1f6d0ae25f6162cca558514d85b6166fb259d11a1c82bbaab0b0c090b56859244c5179858f2d82e1c7f0227eb3f428c284e11215dd068a5fa16f4520c08af42c23448d0a2b1511f28246c3c367b30a342ce4943dc2596930745aa163b8a08a51a34833ac2dd61eeb0699822cc3d6616730f998b24411e657e0a242c2d048fb2083f0647878dc2f3e5d7904ef87b7c2d627d510bf29ade4bfb20bb906828300418127a050fa882d4411a20d41040d8786c1836091b05cd8356c3c7608870fc38796c2c7609c70bc4825648c0a16d13082db81417da0d49150987b3adc0b09e30bb687bb42e260c451b8251816c8021ecebd02c3004d3f216353f7c85cbcddf2081d0bff8290c724a0ce1040d8286c3c36171b060d8586c12361f1b0eed87d1c11f61ffb0b238271c170e3f813dfc82dd43aea0c830bb69ede2f7f3081d060e8278c2ffe0a55041e85ef4137a1dbd064e85e642eea08e30b01856a42eda1e2310908eb92d3f309fb0afd8306c12361e9b0f0d88192fdf30c01257c9bbe647ca17d10f4d8306c103617fb04c38291c98a20d40a57cce49464ee1ecea97cc2ee41a0a316b1fc08761c170e091b0f8d8e2042e363924a27cc229468d20ceb0b75834cc116616730ff987ccc8d817f7986328b0045cee0bd0a7bcc21843fa9777984c382972aef309e3048987784d5817b798b6188e4c18856b798f35835ac1a6608b30eb9825cca5c17d798fe68dacabaf30c0904f1878ccb4f20c2d05168339c116e1d8f0f2f826fc3b7e15df05f687f34110e0a87060d8246c10360987057d9af0449a65720ad3cc300418125fb9052085904142216110ac48779c102e0967323c82ee417a164798f4d8566c3b360c1b048d82c6c130e16c7066385a1c1a0a2cd8afdcdaae4143e17df041f8323c3c6e179f05dc95ae42f9a0d053b5c8e49410361e1b060d8246c3d360b9b06ad8221c3cb65eb924dc82fb2b3730d150aee876d293730c090f678264417a20bc9100d85e22bd7316ad244487b3a9d730bbd04715dae646f61eceab5cd7984e142091b1c92834145e256ab9860e8278c3f9a41393c5c85e74162615b705dc877841a0a0afd18408246ca1c178b9860083024b6721e410f4487edc17721de1068282bf45e26))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x621d85978594411a240b51ca785914175a23a8aa0ec202414120cb10528877c4f1da15710597823bcc03b08d10462988d2ffdb0c010404830243c8209310698856dc3c6e173716688798416c21f61049982ccc3e660cb30b59834cc2e6608b3055987accbbc20d050fd9859cc19e615f30fc58312c10561eab0f35829cc2fe60b0b05c582fac2ee61e0b0b7582a2c2d560d371d688d1a4869a4b6d0578855c42ce209d70f8482944dcda78ed8ee287b8c2ffe2d890baa99db4178a17450ff182cb442e2168d0b618248c6d81676d8ee287b8c2ffe0ca505c28ae2296db08090ee2820743dc61df1065887ac43e1217b93f3682514194a0af904d18568c3fc60c9d0f4982a4c4ba215e5046e5f9b613ae566d3736c335c11a208c5362a559b63b8a17ff16c482d142eaa0ca53e3685b0c6d82178504348a79af8db0809040e87b8c2ffe09430f498596417b21fe3122285b2411a6173d040c541b6891a52ad068299eb4bbc21e3f0b47834fcc80209ceb3d6c5f7c107e0c8f230256eb610020809067582bac2dd61eeb069985ccc11661eb30b3982e2c191608f30ef885ac419621eb1199c87c242f7209211bbc506b61812081b0b8d89f2418361f1b0f4d829ec3e8e0b870fe89b9943c921664b956c2bd47bfd52ada25685f7c107e0c8f2e56c3414d95b0c0111f28df946696492d2768512b618022cd10f3082d843ec20933059987ccc196616b3069985ccc11660ab30f59859cc18961e6b053982e2c2ee616eb054585aac75a2346921a6990b4117e098f055f8df9466964ed1068288f94925b1e9b04cd8566c3b365e85060d8586c12360b1b040d87e6c14b60cbb0f5d87eec2ff60987052382d1c2f8e0b5b05dd8331c12f6654506a082d44d699642d86828300418120c1d2816876042b3a5464a816c3004183a09e324e682ff42ffa1ffd0b4e876749da21e9b04cd8306c2c36081b0fbd85fec16f60bfb32e687a0416a20d150bba87bb43d6965cd86008350414aa29850f76855d2939b0c1d04f188f946fca334b276887a6c1336159b0ecd8306c2c36091b058d8206c3f360a5b061d82cec19761ebb0fdd87dec2ff6098705a385f1c2f360b5b05dd82fec198e097b3da68b394ba9a0a230b119e3843be208710ab8877bc9c9a17f8a3a6c2864cf197b4d85a899a34bc996b4d86049a63498a21e91065a8e222869b17ff067a98e82ba9b0c0106a09553411a26544aaa6d95143db263450b2885914154a16c519ba8e5e4155a23a905d682fb2bc9b0c010f40989329c9b0809060482a94198a17890fc485ab43e120b490b3885cc43be1624d840487714103a0c1d04f183414d31a0a230b1191e343db2161933c6877bc2ae21df1065887ac43e1217b904a28d62c6ef20a1d12dc59e36118a0bf8a3c6c30242b5e5d8d3270877bc17f20aa5066285e242d5a3704aec6c77143ed209190ef7855c43c8a08f90ef88a8ac1949698d860083074c91a3f811a9682c64123217a1043082974fb0a351332b259a3618121e9104c895b442fa21e9b060d8296c2f1217491810832c43be208710ab88ffc43e9d648d86828d18a891b0c0106048278c185a0a2d0ec7826fc3b7e15df05f68221c150e1687060d8246c16365de106828206c130e17db0ecd830fc68c6430d8be887f4417422948b686c3004181209e30bff99034a7ea0c2d0516858b4116e1d8f0f2f8577c167e0bed3ea896744feaa68d504438321c7c320c1b0b0d82bd410360bfb061f82ee4c5ea16210b4a8350413aa0a910572826d2c81b0c010beb82c3c103e0a1f068f97864b3a27d5105dc98bd42c420d0517eb829ec12f60c1b058d8206c3b360d411c9282a443fa153f5860e8278c2ffe64f505ce87ff43b3a17df045f96744e2ca7f55346a9f5447c320af50f1f82ee4103a62f50b10825c42d2a09d5057285794193a52f50fc882344154215e90f5754bd669c25cf4b17ac20042d020b4125ec573d6f56a0bd1052a87a6c18361f7ab27ad121417727d513cea903d42e6e098f055f8297cef4940f5840083004103a0c1d04f185ffc148659d135bc9c594feaa16810b10825c42d2a5de106829a35413aa0ae50af283274107a59b50fce8217418460a230b1187edc3d3a0c130509834fca4d22ce511f287f443d36099b0acd8766c1836161b048d82c6c10361f9b061d82cec3d761f7b0bfd8291c1136093b04238331c12f60d41052a8238cc76a08d133da82a942d8a3b710441879a45a4a3376b3dac30242cca382515c8823c43d3220710b2482882c76b17ff0521856bc188636c10af485b0c15420c030fc88f08476e159b5860083074d3aa08e5067283174146e099d042f972d4165e25e10af49ead43f220aa0bd5ac2f443d36099b060d8586c2ff60bfb0eba87bb413695cb58468902d42d8a78b5060d87a6c4bc20bd0bc5ac302414b617fb0bc482dd4187216392654502d6c46a4b350b32829ec12f60c1b058d87e6c3b3608f105e88bca453614b35860485ffc14866635060d87a6c3bf61f8705e89cf545e520991044187ad43dda1d750ffd8201c180e161b048d82c6c2cb60c5b056d85e24ac6b08f10fe4598d613c61f9b0bfd85b1c11e2271514d8831142e256235850c977542cca483504c887e1461420bd1048d87a6c5c4a0c1b0b6388e52906b17ff052190f5418361dfb0fc39cf5411061eb50f76875d43ff60a070b0d87c6c147608bb3f705cf5613c60aad042987ad287ab0c3b059d9fb82bbab0a7b04bd8306c16360c3b059d8766cfad179d5841f85e7cd3ab0801060083024103a5a650f20824c41a6215810bc082a243c6e17372ce885a0412e216952ef0834141a6e7165282a9bd543f2208d105508335c2bd27f55064e8579413aa68d586a587d2c1a660ab30eb9855cca5c17f558ee28db645f556f55860e8278c92aa455505629066417a21e9b04cd8306c2c361ebb04c385b1c17f60bc70b8982ab4eaca0a5d068c8a1aa8aab166504bd82c6c3b364fe4a4aac278c154a525520cc82f443d36159b0ecd8306c12360b1b0f5d85b1c198e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99b060d8586c2ff609870b63824ec17f64723055357c8eb3fa0aad0f7685c4c3aea5323052a51c8e183a09e3219185c4cf2460a5d2991c5db42f061774a191c2ab42e061db4ae91c3074f2460a5d0f0c878e4e74216a51ab75e48e16060969066c5a48e18021dc5060e85ffcf48608b9065c85c943f8a1625391187d9411ca0ce5040f8797c3ebe16df37f45c88e88460957068782c3c3b1e0a4f0ffb9908c14c27091063b5908ed5062b14a211c307413c65d4326e182ff42ffa1ffd040182c4c2d3a1eaf1a7087f3c45ae091b0f0d85dec724a1fd104cd8586c12760bfb066c876d42b6a1e690f96834529b870c0904f19130c858676c3054287a14199e392504c88206c18361e3b053d87d643b321e3317eb5db0e724a081b0f0d8306c12361e9b04e39444458020d05132b9c972858754c33cb482edc133e1e3335d8894b2a9870c092b708278a89870a61060e8278c3c66434305118588c12260bb70ad7894b459a22b150682824cc12360d330add8331c2ce6474d27a482dbc56a61deea1a1de5a4ac620cceaea1c302413c60c2d0516858b4137e1dbf06578773c13220c1d046882f443d36099b060d8586c2ff6098705fd85dd43b6a1f8313da5e90e181209e32a21830b4145a1d8f0f2f878cc17da0887060d8206c724a74fcaa21d9e0c160a0d0f0bf78327c133e7f8304bb878ccb6fa50831c925fe0e177247fd25c18b004758a5b7d04bb59e0e3c665582a3c1c306c1636081b0ecd9760a970716c70ae38306c3e361e9b04ad98ff2bb075f7d06005b60ee1420bb91c9290ff2ab070c0904f19f20c14c242832f4182a142d0a0b0f040f85a7c3b3e5b02af41c3004183a5883060e91a0c2f3a6282a341d8a0c1a9e5e613541c246c2fb60bb906828c7a2c5070bb921fe50a0eb6fa46fcbe41d820c12ae1dd7041b87adc176e78832dbe8295af1070bb92b5c5620e11ca0ce50faf85b7cfff95083a03083022c1070c0904f194c0c150a168505878207c2d3e1d9f0abb96df4b6070bb90682859946a4a6d38a981de00caa065b7d0f7b857dc18ee17cd0ee69b3f2aa0759033c819140e17724e02bc81df54418ed590385dc9f80ad2070c01060e877045f260d14b081cb0847e2222a0bf01c3074d406179d2701d0ff4ec070c091c92833843c364dc5048d9de82d407740306a7831dcb5c248e90b4382c6c3b36556931fe5300e3f0a1f58ba01d0ff4c26215f728ac949a2f0070c01060e8239419ca1f5f0b6f82ddcb6fa7ffdb51c83024b5c267a10bc495ff63ea21f6d0eba51ff6110e1687060d82c6c3b365a3cb9fed23a411a268bcb1feca024181143fd8604904849da2376d0b5687a6c3eda2de0b2fec5ffc6b8e0af506b3567f6183a59b904da527f6181209e305bb908f4f17a4ed11bf28cd2c3d360c1b052d93df4c4f946fd849385f343b9a1ef705bb857dc19ee0c770b2b855dc8efa6cfd85dc989f299fb72ad0bff5d3f618020c0904f1830b4145a0bed05dc8221c2d0e0c1b058d8206c3b365f7d8be889f143fa14f7d84b682fb4155a16ad331e51df62ffe72ad0fbb56df6e2fa0b0505eb8783c1a1e0bef0bf782c7c113e0c9f0f4f8267c183e17cd0ee6965f2f2fb1571047c565f617725de1313e8587ae2fb08013c3e82a042e520b2706ab8243c2e1e158f0fc78213c2c9e1e4f04478cb142f9a1dcd2e3e989f61a0a725d36565f1f614c25cacae3ec5ffc151e0af53c20829841a0a64010efb5e1f6103a1ee3235e83474163a16fd0f7e827f43dce16b704db8313c153e175f0f5f831fca77a0bdeaddec79acd6f20d3304998b342a77b17ff0be6877343e7e49bd14ec966f42c7e6cd1057a8b34484021ec2acdec78d4bd7a4330a4dec5ffc9d7a0af50b1f97af417724330af5ec298417725caca75ec5ffc3d863e2116689ade28d7b17ff2f9e8589c2e4e0ba706338239c13ce0be70bf38d71c3cce0af506b382ee4817a17cd3c5ec3414e4b958bd846891a12d17b16872cb482c6c15221d9b05e8502f69da20d051abd57cf6103a1ee3306e85c74178617c30fe18208c3b6e17b704a78567c15be15bf053f87f7c3b9a0cbf3c9e8298417720d053200820baf27b08012ce8978f42d0209710b4a859342c5661650f15578f62d621de50546884ac7412082ab31ec5c4c2f1209c528ee568f62fa21fd1054887a44180224350604508f62b9a1f2d361e570f6168247d8b61ec300418120c1d04f193564724a37e511f28cd2c9da20bed0f4d8266c3eda176d060d8586c2e260c9b0fcd8296c130e0b5b0f6d82fec178e1789062287a444c523c6d3ab2876c42e060a5d06a085da418aa2191058c82d44120a3d14b8eec78d4883151dd860083024183a09e31bf28cd2c9da2096d0f4d8266c17da0c1b0b0d82ab42d5a081b052d85fec130e17c714d88226c2f3617130bc485ec416e209c917a88b3941a820a5d06b4888a2c1bb0801040487b8c2ffe17cd0ee69f174190208310618828c43c6209570eeb820dc3e6e1eb705db858243c121637059b9597457e63ff30b39879cc19ea0af5069985ccc2c560b2b06158b9cc3caa088d19788324c1519565d853082ee41a0a5de13656824dad4bb16b11f1598972e4bb0ce126e291f12c4bb16b10ef282232f8bb08010ee2820742ffe499d0f32825941aca1765061b87c3c3fde165f05af8337c173e0c5f21ce830a475a21d7305b9834cc2e660d4b0f1585cac13aa16d50f78833d45ce5439dbcce9f676101209d506a587d2c1a660ab30eb9855cc9781799d853082ee41a0a77c0a4cedb43414c20bb90600952742fae0b0f040f85a7c3b3e0a1f2ef0834143c3e2fd7053d879ec12f60c1b048d82c6c103609870bed8766c861a648caa4ec300410121dc5060e9ffb4a0da1f6504728339418ba1e5f0faf85b7c1082099d0bcf8297c59a21e6105b0824cc16661f330b59834cc2e6608b30f59977841a0a1fb30b39833cc1896082b0f35829cc161617730f0585bac2d56085f1d688d1a4869a541d0f8485d242ce21df10b9898874168a0ca504c28e9c42d9d) (ReplayFast.packedGroup 6 0x24d6a625d512c3ffe2662aa25c5ffc3ffe704aa225c2f3c183a4a0104b482c6414b9704b851f9106415ea34e7166882bdabf171e1b0bed8761cc865778b86048307413c61fff05309c774147e41730f7a9802c19c21ee11c928206c14361e1b068d85c6c1836161b048d82c6c3e360d0505cd85b6c3bb61dbb053d877ec3c0e0d070fc38791c3e8e15db047d87fec2c8e1fc70f2d8271c2c0e0b8725599e2847f02166538059d02c8e1608e30bc985c4cbe160a5d0bc18774c2dda17890f48935cabe170c09060e8277417ba0a45124a9302a8e170c0904f185ffc14860b632a858298c10c6094d06a68310c2e261f7506228c802aa170c1d04f182834105a4e0b0b898314c188a0bb105c68585414ba176905de85e629c170c09060e8278c18c61fa3066982b4c14ba0a550f8c858543eea17990b688777461424c0b86a482ed2e8170c1d04f182b8c2dc61793106985c4c86e655c0b805c26443f0a30a0b005c2a942d4a09a50ad28302419c21ee11c928206c14361e1b0b8d8306c2c36091b0f8d82e6c1ab616db0eed877ec3f0e1e470fa38771c2bb6087b0ffd8591c3cb609c705c38fe04a9e616d104c887a442f1209c50be48c58cf9e60c1d0bff8290c153a1f2306818310c52d62ae8be79c307414ba17690bcc85ef446a154f386048c28411120c1d04f18fe04aee617130ae2856b4169275650fd88297411461663047155dce13c60813056285b4c15c608e321b982a8c9ae61d8d127150dce183a0a9d0bee87c642f314d738bff8290c1546088304c687a34176959738ee287ffcfb660af6b8b9c2a549d255173857687f22c2e744f90ee2505ce724a081b050d8786c1836161b048d87a6c14f61f47046d85cec2e8e1e5b0b1d8271c956654730b52826648d6616d12eb4551ce181209e32ed9879648d6616d10f4894b4c2f1223cb0b62878e42b321e19042185c4cf14209e30b3285e4c11c616e306b185d34129a1fc8b1d9c77143ffe7db38b02879babb67099123595b6ce3b8a17ff0fff822e419720aaf05e783414c5660a611c929c77410361e1b051f8306c123609910f4d8796c956646b3846887bd417a15ab38b4c835643c714ab38604824a42c521788b159c3024996609290b148b89c2f114cb3b4598264411a22ecab259c30041aa20a3915a283502d1671fff051f9106414c208d1068290cccae661e1b048d8271cf141573386009e284539616c704e3835041836091b0b0c8776cc2654333860083024dc6629cb17658918c5c4e0d410b48858642f1216c520998246c2fb661338ec39923282671f3b04e39b0cc5d0d6e3386048206c14361e1b060d8586c12361e9b053d85cec3cb615d10b4885e242d8a4c3314925b0ce10861738a619c599410860b59059c590ce18b22d0f052c5e0ce18121e1b1d028246c11122344a819c2ca43bea78d33269997f499fa085f069f824dc2d1e1e1f0f1f830fc2c3e0b67068298f4aa7a7201504f158f4e3b8a17ff05dc878cc8da63e6b23be831bc2c0a60dd065c87cbc42be09cea4e9c786c2fb65ed2a8e9c8f94835a76d3048d97b4e3b0e346319a98d4b2eda70c090acd8796c7cc946d38ee28298444be477d36688581418dd52d38462881a2c5a708010600856a43cd2157906a0856c42c421680b269c589c99fa0d36bc69c78d4e42608052069877142cae60d38b0285b5a81a743530fd382c3c103e6b530f198e49410360c1b053d82ee45fad6b538f1982ee45fae0a7b23c1825ea86a70c1d04f19ae4c173a179d05fe85ff43ffa0d130ef385a743b3a64530f1982ee43b8a47fd0f7b8281413de0c01276890d4487fa1e9b04cd85f341836161b040d87dec2ff60b7b05fd997343d026961068a8ffc42b6964538f1982ee4724a0ce1040d8286c3c360c1b0b0d8246c3d361dfb0443823ec8f2608bf0ee69ca828f27178d052a8ddac45116b938ee29864c2bee160505b758e4e10020c0122c9835042c4209190b4087fe42d62246aa2c9c2004168278e10b40825c457e5719399968c4b4610161938f1987714ed260cf70b02859ba9d271ea3045e5da4ec5260c7705bb8349ce526160d05dc9284c87f9729385dc927f4ec0562938ee285814177247133f899c284b5c248e90b4382c6c3b3663fd38498303c7249709386008307411ca0ce53ffe5fc4e18020c0905208590414221611243182f428e271faf35898303cc2256b1386008302413c60a110b088244413020b8105e885f343b9a1e9b04cd8306c2c361f7b0bfd85b1c16f60bfb2f915844e847a4a12a089c2f842c4e172705d38319c11ce09e70bf3878ccf4270bb930ac9480494271dcd313e5c84e10121dc50bff92f8c17c217090b1385c9c174e0c6704738279c2fce6fe3045c832e42d4e0ca73009c234413227f7923429e5a2dfc709272bf1878cce2f957e3b8509b60c724a5be2bdf1c7a841a815be3863292e0c58014be3860083024a34669230f208250410620931069882cc43d12098905eb856dc3f6e15810bc0878cc833279632bb182ee43b8a17ff06829218c17a21fd10b2b82984cf461e7524b0829d419ae17ed048d832e4110e09070ec38331cb87a0c1b04668fe042d8e17370b7182b8cb3a2716535428834cc5ea09d70b4a825c4f2c957638ee285ffc2f9a1dcd0b2b96df411720cb9066b8341411a20bd10f4d8306c130e4563055287b14a1c94563b62a98e52f2c70bb93dd192584123617db0bbd8761c1a8e0cc706829928442264a63348187fb4758a0aad0b638ea147b354a6384438321c150e0c1b0b0d8246c130e0b7b05fd8251c198e64a13e519a40c86463a850ada5218e3d36159b0ecd8306c12360b1b04c385b1c198e16871fc08c4e2cf4708d1355182f42f7471dc504f185ffc2f9a1dcd0b2b9f17419720cd70fab8234417a21e9b04cd8306c2c3617fb0b6382fec4e2a43230b895468e18020c09052085904142216110f08824442b121d890ef38205c177264a2b551c7a6c3b360c1b058d85b1c2d0e3ac4be51c2fec108e61030eda856d43e5a6902b251c2f443d36))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x417b86048796c3cf61f0705438994c2f11567b854982372ccf71e3304fa98c6ce642091b057d8761c96d5527b8b6682cdac4f7367b04fa83414bd755c7b8fd28b00472d23152ba3dcc1ac14b1547b8bed8761c7f8a7b6b1835561ee18ca22dab43dc78cc80f5487b8f34825a44aa5507b850c85e62c0f709f522f5501ee9dd64bbabfddc27d456315fbb8ef987a2c67094fbb8ee282e146d2157bb8ee287d1410da1ec8bdddc7d9411ca6bbbaed085e7a97770d0521dd5ceee3dc63ca304d187f8a877761bb0bcb8215c5b2616553addd7784419555bb840087c84103145bb84fa88462f3771f4705638306c163609870fed990cac3770917044b8305cdd755ebb945c932eadd776f3b3e5d8585aed7746bb2b5dc246c3c36773aa35dc79ec150e3aa10bf68302413c656c114f08574c6e897cbb8ee2972ee2c0a1716b65dc56e4105d4cbbbae08ddcc43f20afd041a87f5412360a8704e38ea842fda24a90fa38306c130e50eab79dc215c2f2e573abb9ddd704db81573b8b0b9a4ec14c216973f758c964d7d62f130f4b8246cbbc25e6104cb574ee18021e1b0bed82bec3b0e387b06a09edac9ef20858b49dc30043b8a79db045c85c943f8a16251ec8935ac1a2e169735f587a5ce3ba09971dd9979847f02091b055d856ec198e16e305718788c2d467fdb05a085ac41a821ff10b0c879ccddd617330ad487a2c2af21716bfedc200418027ddb0b39834cc12661d8b0b40858841a82271b0f348565cddd61f69050c8fc5afbb71ff10bf8832c410e2343913cc87c5ccf561596bcedc77142d2e435b04128789475a21d7305b985dcc3ee60d330b99822cc156616730b4582c2c19160cab04859636cc636091b0ec38331c7f0216e30f1185c5c3d620bf10f3c8d0e46cc958dbbf759836c6a966beb2eac87a5ac1b7631b048d8761c198e3f810b718788c2e2e0ab105f8855e43cf21fa91b32859646d8217790aec50d6e180208090ee287b8c2ffe5d1b3f7585c5ce49661eb1a348d8ac2ce61e7304b9834cc2e6608b30499875cc17e6160b0f858762c2c561deb0ad9821cc3be61e8b0615857ac1ad6599b05a082ac41a82479b318d8246c3b0e0cc71fc085b8c15c61e230b518a854178a15850ec287c243fc616590ac18aa545229479b858b8d52c2c326beb0f4b9c774132e631b1dd98246c7f0217db066385e642dc615a90f1187794b1d1599b84009d26c2d02354b35f587a5ce3ba3df304cb98c6c776648e9048d8fe04110e0cc7124d8306c2dc60ae30acb85b1c3c4616a304b88834c8c361f16ba4dc200410121dc50b39879cc1a6617330499875cc2c161f0b0f4585a04c636091b0ec38331c7f0216e30f118a8542b0a1d850f848596410a22914b18dc30243cb60a87104d5746e1002081d0b8b9a68481327e1b0bf88df642ae6168105598302c15320c9905d48874afc37080116e987c84fbe20c99045888b62cc370a01349c5186e3d62701b0400820743dc617ff0b619506c6a021ef90ff1834f43fd20b532af55506e10121dc50f7182f14128a0d4532f587c22e03708010ee2820743dc617ff04a19cfac178a0d450abc87f8c16ba25ed0f60829a2d7d775c11fdd9b702e7d708090ee287b8c194a35010ac287f8c3e12086d1ad5557ae19421e4cb2f5cd98c3fc545eb8600830743eca08e50bea85e7ae3d71eb90597547ae3d7241eab0f5d6f8419d541eb8adc82d3afdd7171b193c8f8e2ddd720790bcc53baec2d646eb2b75c323c101a4938a375c3004183a696b0fb282394e5d73c6b0bcf82ee43bc232a8be75c77142ffe1e030ec28b98ae9d708350fea963ac18421fdd2590563ae18025f6b0fcc821841a8150eb860096dac183940eb840085d0466715f6b860e9edac106a1fd50fcc828542f7a0a5cbdb5cf58c18395b6b8eca89acad6d715712dd652dae18020c1d3ebc8934c3b2a0b951e39820d2dad76a693360535ae3c36091b2b608a7843d8a24c4bcb5df004d781596b8406925aad2d71df5297c525ae17721de12ee08e202c2d7081d0f7187ffc2caa48ab05e185f0c3f86082305f182f9c3fce1db70bdb8253c2b3e0adf0adf829fc3f7e0b2905dc9deac13ee1dc52235c58143add786b840d8786c2e360c1b048d87c6c3e8e09c705c38fe04df5716e3106982b8aef576eab1b3b92eaacf573e4b043c8fa4af7571dcd04fb9e4f4197d4bab8682827dc87560a613ed550eaeeb567dab8efa976aee2fa3e6ab6d5c7fd456294dabb655820baeb573925040d8786c2e360c1b048d87c6cf27a1f4704e382e1c197e3f810ee68946add571dc50bff832e42e4a09af0417878cc1a0a09f736558298444be74ab047a82bd4e4ba093eb655cb19c3fea7968ba55c33849402091b101b8566c127e68ab8ffa8d61a91571dc5040e87b8c2ffe1fff3ea585bf43dfa09fd0efe85f8c3dce15e70b5b826dc189e0a9f0baf87afc18fe161d0f0e82efc1652642b045c832e42e4a1f25049285abc2f9e612b0b7b9c8acdc55612b8bff823d415ea60130b1f5b8ae100217ff0561879ac1ad60d330459824cc12e6174b1acd5c8ae2ffe0a611668824cc1a661e6b0561823d415ea79690b1f590ae2ffe4ecb14ec85abcd7964fcb0b7b8b34412660d330f19879aca3961ec2a7e5c7714164a3ac90f35834cc12662cd10b7b5af2e3b8a63cb0b7b8581412dd63cb840085ffc3c6616f728e587b0c3cd60d6b0699822cc12661d7304b985d2c75a2359aa8e5c5ffc11ea0af53c3e858fce7fa43fca765c77143db24f4b05e983094164a08a52465834142dee58cb266582ee47cd66159112f9b342999717ff047a87b0c3cd60d33114c88762b197717d047a9274291970a610b7b8b3447c420bb90682823d4f0fa3e6aa7a5ceb243cd60d3305f98342c2dee2d3135a5c77142f8a1e050502857646b920818bea5c7ffca06617bf043f82b9c2dce0cb7055b85e3c2e3e1f1f06af85afcdb660bb93bc5834143ffe4c4b25598296c3cb60c1b048d8776c3b0e6a4b9a969112c68c5724b86258592c1a6608b30499875cc12e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb293655821dc14c23925040d82734183671dd0f4d9a2ac151d7e97a84b83414d92e0ccd043b89c64b52e1e173d4bc7fd4a40d5a978ee282a3ce3ba0a610f0b877d4bb5651d305028283ad92f08770f0b82ee4d12e0a8f04e69c77414c23a6ab44bc7fd4c2b148978ec39b69ae12f1eb1304b5425e16521e16b04bc7fc491421678bf8bc5fc42d623438b78bc7ea466314f178f718578cf0cd5717b3bd8315ace2f1df5062b51c5e14f61e7b060d8246c103609870bed8e494e8f5431784f187ffce22e1e330519820cc156e178f0f8f85afc2dde1ddf323385c4ae22f1fff0f3785b5c181e166f0bd7876bc10de1fcd3c359d702cc2f1fff0f37821bc2dae156f0fd78303cc82e1e330fe68bc4c7626091b17eb82a1c13ea4806b20bc29943f9a2f13048d85ebc13ea62e0b80bd7f9c179d50178ee2855c43c8a30d10ef857f9e6d126400b7f3c30246d121fd13873879244f9147e78fff82f3cb7cf0c090fc28a494b5ce1789042185bb415a21dd306319379e167217390fe4835642c320a5904788776c18361f9ab8f3c7ffc172e616b0fff9a39afdcf0c010604832442d220d410bc482dc4a2e546e78fff8e494d4955ae7a4738a492d5cf3f4b17898ea4c68c270e6b173dd39c16521e970acb8585c3d9a4cfcba73c7ffc3bbe173f05cb985ac3d9a0af6b473c273415ed48e7843193d9ae1cf0c01060485f443fa21f5105a88f4a2decf1fff317d53d9e19da6806bbb3dd19c11a5576786048278c92ce0a850b42878cc15fa0d0521bd9f59c10ca6966beb3df99c19f616fb0f7d8306c16361f1b04c382b1c10762112b4b3d6684da714967a8b382194aec15167a0b398984eac14167863295d82fccf0c013133820d43faa0c1b060a8776c1a820861062c5699e2bda0a6504f65299e3bc21696b933c306c103675c0b133c206c130e6f20be33c2644b8f667a2b633cacc42fe14c67aa338796ae8cf086d0f845519e12363152b233c271c12364866bc33c20742ffe0a1d1f5c5219e3c3675c12a3d5419ec2d61696b033d7deccbfa08f53c698309adf4f0d0d042653e9ec2d60c16bbd3c2484103157a7848d8566ce2f547a7860f9e41c112d5ba78f0d8e494a3f54ba79cc99369ae74f088705438306c123609870b639b69e198e3446a6d3dc31c1236159b0f2d8336c3e760c7b0f3d82a1c138e60270fa382b1c18360b1b040d8261c3fb64e27043e9e31c181209e3295382a142d0a6a26a953d0a9c3bea0896a153c947c4b1264a71a495b29e103a0c9d0abe927043e5564a7a4539629c724a0856ac53cd4b4fff6082ea453d1c9c814e4b270efa8585a814f0801040e825941aca0b650bb282a5c3fea6920a393c5e5c724a352d3ffd85f3a964f2a190f95832ac15560d33045982acc3f661ecb041585b2c3f960c0d0efa85ed4146a16f504b68265c3bda1e2d04e685b948f823feaa713c302413c65f7b251382a142d0a17d73513d6c0c192d4a27b613830dc136e17b70f1b8285cb84f62070b2b5b09e1002081d3413825941aca0b650bb282fbcf9f56827b43d877d4f38e1e96a813c5d443f916027bc6393f1c69257fc7857185b8c3cc67ec6a7e3c2004103a4bc704b28359416ca176504339f41a978f4dc72fbd821f415c616e304318798cfd8e0c26a6e3d671c10fa1df5064b9a1ecf38f09cd0b0b5671e15c616e304318798cfd8e0c972c638278afd8f0c0104f182ee45fae5a071a2385c4c724a09870bc987c8c17260c1b0b328b58c2db61ddb0ae28316414b22827051c85da42f8215d0bc63c77d4142d58c78b8982e4c41d148c7a62385aaae18f1e1b0bed8761c198e7d46bfa3dec1c3d2e0897042b8585c7f027b07178982b8c192e179705308798c139a687b38c38a862fa8f0c1d3643821f458360ae30b718298c3cc61e23052e8b0843e4617dd3f23830dcf60e0a96bf23d391c2f6e7b07042b5391ecc8e09b72b23dec1c2f2d66478ee29511c2c4e0bd70f1b8275c2dae2a1906028595c2d5609cd0f589311e3d663bab2fec5511e10121dc50f7197a1c54321f2b065582aac2d560d33045982acc3d66168b041585dcc3f9616b306069f61c2e0a08850bb782ebc180a09770f58879e2fb0f4587056a87d54ab0e2cd123835561e134e392b23835161eb30e7987bd838309ab30f47071d689ec1ce30f1dc50f8b85c5c140a09cd34d057a1e18120a1f128d85b1c18361e3b05838221c8b761e353fdd87b3c12da1ded0ed6825243f0a16d8b643d7deca10e0c3704db85edc3c6e48870b2b5621e139a7d5118f35221e139a16f532695421ed60e5f06b043c2f7cd0f609cd0b7b57c1eae0e7b07064b99c1cd0f55707bd8387a5ace0f09cd2383c585cf60f392505dc8844ad60f0801040e825941aca0b650bb29f41e17de1fef3e7d5b41e3b7216d8a683ce6243eda2df8aa83c246cc5c2631aa283d5484c5c179078594965aab20f0a5b0f2d8256c1836091b0f8d87d1c3b0e15c7128d5b81e4e4a4f7b35e08246c15f61d87126996382b40f081b0b8d8306c3e3635e6a903c3414f425620784e6940ca840f080105908b6e2b80f0c010604859943f0a5ab30bc485e643eda09a12b1a5a01e10861dd2a403c302413c662e1235d830b43fd97ffba43d83072bff74dfb069f5bfee3b8a087d150c8238c3e5616ab136c87d1c1a661eb305028306c2ce616b30ef78206c3d766392a6fdc30243c660ce30fa38331c1836091b052d82a1cc5c23e40a8fdce754180161fbab509daea83f709870fed97bee3b8a1fff062c9d1ec3ed216ef0f37879146a0225091b4052bee103a095d0f2e855e2c5f715b905e750bee3d726730be7dc5bd4ea415cfb8400820243dc61fff0618828c43c6216090f0482cdc63262e7304aa8fe62c1f750330fcb503eea0660c96bfbdd40cc18ad5f7b8f7382f9c6b8d4f7b8f2d82a1c138e7f90b3bdc2ee43c660d0538c956dee106a1fd5062c8296410c20c2106a050dee183a081b0b8d8d68c18361f1b067d82e1c49a608350fea820543b7a0a5cb8bdc23446d1217d0b0bdc2b3411ed) (ReplayFast.packedGroup 6 0x16050f589fd54faa268d533b79adbc130a6c56b3b7ceb44e4d2177304598b242d6df1dc5040e87b8cc3d61ff13925859cc3ce60ca5069985ccc3e16162b0f458d99470961e79064e8348c152a1fe304ea8354c3ea66fa6b737c7714d0f6631b24748eecc10fa2a19048d8221ce74e0cc7060d8565c15c616e30b639fd5441a60a050f8b551bef38e16170ee285ffc9d5e1dcd0acb9c6bc14c22cd1217d824cc3e6616b3048d834cc11661eb30f2d8336c3e761e7b0413859cc3cd617730b7585aac75a23469150c8570c1a2e0c831cf39d2bc118a1f1705028d252e35f1dc53f57986be46325cbb346a5fabe3b8a2a192e5d9fd529d5f687b150c87cac195616ab0699822cc3d6616730bb985acc75a22cd13e57d04bc2e2d5caf8ee282814fe2e5fd8ba57c5994b7ce29250bb189512f15f1fff05cb562be3ffe5fd7048d8566c3cb6175b066d858ec3e7617bb063d879ec150e09c704139e284939e0bbf0fdf82b9c196e0af73f1782984139a616b150c87cac195616ab0699822cc3d6616730bb985acc75a2612f8f37904becc5e1dc4bf17dbf3c154a462f0666985ac10fa47e6b317c581449ad462f860487ffc75267fcf0bc485d442ba2742f043e985ac3d9a173f3f7382f3ae85f09e33cdd85b8c15c617930b898318c10c60cd3056988f2c9bce1e58bfe7c30243c923b92b7e7c30243b8a1fff0b32823142d8a16ef0bc4828143f1209cd30b58a8643e560cab0b55834cc11661eb30b3985dcc2d662d411d688b3444c5549cf86049323c154a52cf336087734a19e0a77365587e14724a0ce10bc48286ce59e161b042d823c2e59f1f6d281354b3e181209e334c797d3c143250cf241b9e1ac2e263925141387964148a093906a487b4c3bd950cf866687734c2d6087d274757d3e1002080936a7828c42c6216b70edb834043dae5d4f0666985ac543277f70f95887c44b395d4f9cc991aeada9f66c1040087714199a1dcd30b5821f4849e1ee705f3824042b4e1767150c855c43e560aab069982acc2ce60a8b3127829842fe22bf3041287ac42f7277f6b127db2ac194d424f840e87b8cab1e504f0be187f0c10460cbf3dd5855c416aa2cd10b268c7441665504f86048278c8b1e478f3ac7857442ea2178906229b63c2e25478f86048e49410360a1b060d8586c3bb6085b0be787e146a8a5c06b6c7db6ac3bea2ed4bac7cee9c2f9d558f8f77857bc8b1f2a1935fb832c4918d698f8ee2828142c0a09cd30b5821f4851e1dcd0ed793a3e143241b7062c8776c1836081b065d8a09c87aa087906a885d4471d1428fb44b920dc886e1f850ba75323e181209e30b3285914118a1ec50b6285c4c2f121f130f5687e249e1e087d30b583334cd814f0f8ee299b04199a1dcd30b59543c881e0a050ad387bbc2bde1ed705778a8647fd2173105a485a443e9d550f8404877143dc60a570493823dc3cee16f704fb8a86411560cab0b99822cc14e61ef30bf982e2c3c560beb0bb985bac3e121fe31a34875c41346086d0469879342d2a2db91195834943df1440f840082024c3ee0a310b1885adc3b6e0d010f6b9dfdc91560ccd1cc98c5aaefef2a19045585ccc2fe60b8b16dc89d72d7ef0ccd0ee6985ac54321f2b065585aac918e2fab0699822cc3d660aef0b3985dcc2d6616b11d688b344687217f0b0fbd1bdc194e6cab112f8e4943dc2081b060d82e6cdeed46f7a57b9b6ac5d4e4dab387b52bde14c2225f1c9287b8410360c1b05cd87d1cdeee17cf041782734c2d62a1916cc8573c3b9a7fc6b87bc5f3c81ee66c0b07bc5e34974d40f786668d63c68d6616ab7bbc5a446e094f77840e85f3c105e0c9cb3bbc20043b8a081d0bff87ffc2e521f290454832a415520b270f938795c1aae090f0b878563c171e1f8f04278593c3c9e1e01048e878ccd72e087d0682989dc11720cb90b9285894124a17f70efb8785c16526cab053091e5ac4ef1dc5138c8785c16524dd723c09b75c3db25fd7048d8566c3cb60cdb0b1d87cec2f761e7b05438271c104e08770ee2912dc104a3ad10eb982dcc1a6617330b4582e2cfd6e3925040d8306c3e8e59b70b3282314141e0cf911d585a8c11c559b785529d0dc3b9a1e8f20db9e5f4141d41b7850c97adafd6f6dab374057ade1812392506708206c14360d1b060d8586c16361ddb042d826ec2d7617993a5b85e242ea252d32d5987962e96f0c09044485dc4ff2d44b784f19ecdc141e08c50b3282614ee6e48373c3585c4c724a79bb063182b8aee6f0ccd0efb9b2ac14c25b96bd9bc30243b8a1ee30bff900dc130a0aa53a1b833343b9a1e8f0ab8970dc2f121f6d3e1b834cc3b160ceb1592823e4758634690658835142d461df10ff189e8c3ce60973059685ccc116608730579835ac149209c30f0185c42f86f167321eb570de3f122b251e698203ae86f6897241b89d14886f417b132b8897c504e0a44a41bc302413c60c45062993302806f16650b6293f5abfaf1e1b1c9290bea9faf0c090f2d85e243f122b250699859cccd820ccd0ee687a3c2ae243d78bf882984db564e80b6ebde75c2fed4dd78bff823d415ea316b308982a3af3af1dc50f718b9ac199a1dcd043b87a3cb2ae58d705078791459f21571047c834cc1716178b0b3987b2c2e6608b30bf882b2c15d6170b0faa89114972e1fe3051a997043bea7c7d05475635e10120c0904f191c5c8aae091b0f2d85d6c138e5557055282b14198a17130bc487c4c3f121ead1412899143e120d330b38859cc3be2173105a485a443bed55578b328261492ad45578f0d8e49493a559578ee282094589149578407820243d6270970b3c87d542d161e8b0ac5834cc2e661eb30eb9833ac72961e730525828ac68d20d230ef885a347f4a22ecb62bc30042cca5b81053d879ec1836091b040d832ec3d7642fb043c85704f7c62d56bfcbc21e45aad5f978f0c85e62df2f0c01050c821e43bf21ea11fb451e5e10ee09cd2dcbdc25c101d6b97a9cb9fa5a972f17ff0ec185762a72f1dc50bff822e4197217f70efb8785c1a0a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x251f56c07f6076b02ad8176c094be42c2ded8185dc8289b5b039c813f898289b1b031e376ac087a5b6b030b290b0b756061772d280cac0c2ee53901e581860485e941a520b290f148289c142e24caccc0dc17c5431e98184188789c2c6e0c170594ac6061a0a0bb93cff646063bea0a26f0c0ce9053901a18192258206b8303fe8140c0c7784144dfe8184f187ffd6d021e330519820cc3e3e17132a908271b6d03da81534098784192de681a283aea034d03fa816340ce904aa421e5afd40c27d5750328b93ae076a063ffe1de105cb7aa0612b63f4b0f8d8571cf141f2818fff9c79c3bbdd281840ea72042e3a1f1d05f38215df90352c10fef9c3fc13ed9c81840082075110290810f32825941aca0b650bb28219c3fae1f0f05f782a5c2ffe52c1344b82e7d51031f9f057a9f883110317290f0785c3ca78241bec840c77142ffea101065c82ae42e4a09254a80b5c041a1e08970f178233cd12e6d6b10af75c078e02a701048b9d7fb4e0356eb34b571c062caab3014580a4c0556021ff7387f859db5603617f6980831db16031727375f85a9b66030c4f273f74c0746029301848b9c6fc162da3018efa91aec12361e1b0bed8761c198e0c01060e9ec1c2d521ea921ff85e63aa031ecd3b3f6540618020c1d0fb28239418ce08370bf785d7c2d2e910139756a406100209cd0b729231c2fe235490f6a644063f5e44bf05bb6840618020c1d0bff91efc9ffe1f6504728319c106e175f6300823d48d76091b057d9aeec15eaa400e300ea804d0f60b7704e685e7c13ea43a1235d6a80610fa6fff235d8246c15f60cc705ea82b8c2dc6179f0f118a8643e560cab0b55834cc11661eb30b398352c105617730b59a10054803085f384985a5b080316e578008297c3cc608ef05bbaa006139a2cd11d68972bbe0030801056682ddc59a21ed50b4a85a042d623fe9069685a32dfff1df50b4b53ffe18020c1d36ff85aa43d52172725ff877d4122d4bff863b977fc191e6eeb21ffc21f4139a687aaeffc2bf4ddd56dffbcff9a5acebff53c10f4b557fe862e6616b2ffc7714164a7d50bcffc200410121dc50f7185ffc2caa567f20bf963fc18225f7b04be859f45432617f0f95822ac195616a7069985ccc11661ecb058585bac184e689706b385b94cb821fe312849e3fe2e8a3294ac7fd43fc182e0a57387fc2734c77d50ffadbf829849efe687b3ce38bd748dbd4f7f950c85aac3d6616b316688e9ac2c2d5b7fa1bf9a1ecf38e46df307b89c9442d5437f843e8a8643e560cab0b55834cc11661eb30b3985dcc2d662e6b0b0b8eb44139a7caeb0bfc7b64e17d417f8f739821c10fa2e6b0bcb539febb7e16aebb3fd5f84bfb1567f8bff823d415ea0cf5235d8246c3c3617db0ec38331c9f7e79872b2399c1cd0f6087d150c87cac11560d330b99820ac12561e2b0b9589c6cb9f67b0704cb9b9bc2c2d4fbf866a82354d0f61ee7303351efe3b4e0d0f0bf79f6fc183e089714a098efed0f6087d17355f6fea5820896aedfc2264e97d6dbfbc838f6429b7f0c01060e87d9411ca16971e358caa2b37f1e352bb35a6fe3cd2159126015c6fe3b8a17ff055c9737a837f0801054099ddc111d6ebf844c92b7a9d7f30e336838246c127617db0b0d82e641336167b0ae8828e42cc962bf840082024918e17f10538879c478ad74bf86829c2faa97f2c012d34961ea897f09cd3c5fd85ac543216ab13d59a682e17f1fff256f820a414ca09a52b9f82e5c9e7f5fd71da292acaae7f1dc50bff82ca474821e29052d8596c3cb60c1b0b0d8246c3bb609bb0f0d82aec3b0e42fb1fc082984df2e0c170bcb8215c184e16170f8b82734140a7d51381f8565c2ae2705f346a967442fe22a191f0c859cc3ce60cf5069985ccc17e61f0b0ec5858ac3d16503f0fe2858941a2e7c5f252f87ac4ecbd703f8ee69641aa07f1dc50ab89c17cd6f268d53f5785fc42ce61e7304b9834cc2e6608b30eb982fcc3e161d8b0b1582cac14d60ceb0ef987a2c185615eb0b259dbbc194a41ef28f79f17a93bf1dc50bcb8215c184e15970f8b855c4140a17f13ea89c17c54323df2a36fc2734c2f57adf8ee2828142c0a1daea56fd62bcf15e1e33061390b7e2f2e08572e6fc305c3b8a7c9f0b9287f142c4a0925068b9e71c2ffe16172daf8565c3b9a687b043e8330c974e46bb26b5881e412361d8706639fd1ab6bf08010bff92e7c2ae2605f382f9117cb3a217f1346a859cc3ce62319069985ccc3e860bf30f858762c2c567c5f0f589d97c2bca0b2304ea9bc5c76c5765f840e83274152a243d3ece834343bca5fbaa52fc30742cba0b23052e98b4cbf2d7c5f840e8f7642f72358b050e857946f921fe8a22fcb34412660d330b398e79c3be1705fa463832c45f55605f8bff859f4543208ab05559231c5f5617330559822c417160a8b0bdc8d62a973f1f17046285c5cdb3e2a192463822c45f556d9fb43d87ac4918e459f053091a7a8b3f081d0ff8859cc3ce60d330b9987c2c3be61e8b1b328e12c2cf20c9d053482a543bca7d9ca34fd0bec5c4e091b066d87cec3cf6082714928210ce95d7c9f8ee2820743dc617ff2a37823d419ea0af53d708585c139a781f05308335459a21e61217d9a1ec12660b330f99832cc2d66091b0ee6834cc2e6608b3055987acc3cf615970b3985a2c18961e6b0bf982e2c3c56172b05d5859ac2ee616eb054585aac75a234692e0f87c5c6cca0be90462859942e2e09850b0287ac4194a384b0f3c832741a461fe30ba99c5cab83f1dc50502855c4edde1df106528a8ac83dd781f8ee29b9bc3b9a15973f579a3bc140a15713faa96ef4faa268d5217785fc42ce61e7304b9834cc2e6608b30eb982fcc3e161d8b0b1582cac14d60ceb0ef987a2c185615eb0b259dbbc194a41ef0bdc947bee7760a79230d507be3dc60af91ac58268cf0ce1fe2bb77c7714103a1ee30fff825141a8a1e6d0ff193c5c193a0a9511c250bbe3b8a3ad10514830a4e4d2676f05b98c0842e661e2b0b959ce42d1df1dc50f8b823142e2e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dbf0aefa27863f9ad8a0f8f0e878526c2c0a175b0b1b84107da1e1866687f343b9a29690be68287cc5ce80e10682b9b8414c2d6e10efa9b433adc31dc54b70c581410dde6e1859482ee571c1c6e18ef08315b0dc309890adb878ddb5c31fcd4d70e0d843bc20a16d570c7ffc2f7e087f0b7382adc2f1e1f1f06af85afd05c1c2e1e0c0a0d8305c3f2810b2a87ffc172e0bb90ef0a13842f4a4ab3052d8796c1836091b0eed8786c3b0e46e6c270c7ffc1a0a7016dc70e838501c2616b0fe6878cc107eb0e10efa9837361c31dc50502833bc3bea51d2d070c7f347bfe2968c070c7f347bfe1e96dfb0c78cd0181df61f7b0a7d863c662bd6f7b0fad842caa3dff43b0a5d843c66671727ff65d863b3e1e33307b82b341a3d8761cdb0878cc2aee1ecd1b4b66d86ae2ee520f5b0f628506c2083ee5b0c7ffc2f7e087f0b5fad5843bbd93618fff87c7c2d3e1d9f6c5060d8613c61fff5ab08244c102e1fb7043f8315c101a0b2933bd6d587a9421fff6cb087f9c2f6e159f0fdf9da84aa0eaaa0ecb0c77142ffe1fff6550a0e841972ae610b7382adc3e3e0b9705e782abd5542091b0acd8796c9566783315716b98618020c094030b9184142216110f088562413020b810f5382a9c144e1dd12e3d82ca43d36099b0acd8766c1836161b048d82c6c13b60b3b04c385b1c16f617db057d8c54c2d0e52d33db587f54106a16a566d085fb3c8c388617c3082ca4142e8a20fc30f218419ae1f57050b83414af4e3152e430c3414c3f5886186048278c150a16850f4285f5c192efbc10497601863c6a9fa10fd385f5caecd9fa1c7d082ca4144e0a17551063e87cf4259bf066b87d5cf8ce0a16f3d0c300418120a110b08878443d4e0aa7051389a8c3d36099b0acd8306c2c36091b059d8261c127617db2e9160e8618020c090fffb168418821589779085b9b9b430c1d29e9825d43b2a0b152a7087c643fba1f98e2d0c7ffd23420ab70f8faaa8412361e5b04e383414f1421fff05cb92accd5cd91a18604b62843d12fea105948285bfd431e330682830746ee621f9048d82a1c138e3aa10bf682bf449521fd5041a881e43e8e0c59052c8306c2f7a1fdd3bbc6aa863c3692a0e550c22e418ca0ba5044c856e5454192a1857d8761dd141a2a18fabbf28570826f66fe50c7ffc3f4eb4a0ee50c58646f359ca1860087e142d2236af196b63286101a0a274a506d2874e421f1eea50c27d5c94194a1842bb6283c9431fff0afa82e5b894315710b66b8f03f1430c59130285e6bb143d0a153908577bd1437b6b7a60820d4174a5d3b050a8942ba143c0a153908287bc1430c97059496c0b8143ef2104faa7c843c660d0546c067c8616521e96f790c22655e430d05739073c863ffe081f0f2f8357dae431e3365a085a5bce431e335c2069c87ea42a3210682a2c85364209f5669066c8613eacb2126839d703964356a15ea062c86181209e35990c2a142d0a0c970594aef0346430c0904f1830b4145a1d970594820353782f6210af67348610ca56bb42107d4862b3e15bf06829b2ed4a41e5218f19b4a034a431e3369408219474821e5b2a908fd2b3243c121040f8797ce3d64a6726df8e90414b60c1b067d981eb424309f5399070487f042fc2106048278df4420c2d0516832bd044286216b107d886110e36433db5758863c660afd0682877b463425f8ac310c27d4c6c1fa21b33d829942f4a08651fa58e903544308b9313da28862f4a0b291d209b6fc98ce0d16f110d7f6419622d98e110c7ae42d5d82218f5c832bbf84375c1040d8786c1836091b04438271c13ea84214a108b004c635942186048278c185a0a2d2d336108614ca62e0fc10c302413c60b89054285a143d0a0c89049787ae520420d057f4064087f78280210f0f82fd5b78180218f1a82bf43c660d051d498bc4cf376091b0b7185a6c1a760c475a208333c15b208d90f3482e43f7830b29197b6ef063c665b02ede0d5d9c3c3d9bc18ef08203417725a67044382a1c1836091b040dbd303c78308010404877143dc61eb10ef8859cc3ce60973069985ccc11661d730b7982fcc3b161f2b067582bcc3d161e4b0615857ac2c96339939dda7b04178a0d4504a2b3b043fc61f093e7582cb41a464fbb0b46833043fc99ec1840487715ad821ee2e760c7ac495f58ec1840e858f42b461ef8eb60c32946a0235950ac287f8c840e57bb0f846eb06100208090ee2833ac2dd61eeb0699822cc3d6616730b458322c11e61df11b32878842ce240eb182287c23d9833ad11668b33063b8a0a05315f7d3061802d8c1060e753063b8a0bd305928d1a42dd608b30f99832ad5181d8c18bed82bec3b0e74ead460c3075ee820b9d068287e5c16520bb9406085f7d5a821ef6c060c300415fa080d0ef08c20412361e1b0bed82becb6f5f741fda08315c165215f7068282ee4aef2ad41041f7ed0712828d4156a0aad0336830b291e1ca720356838b4165a0c341544818b41eea08b64cc636091b057d83004183a0d054e409eeed0881bd418682a0e03ba8317a50432a85047481ad41966882734faa18d41dca0859556b02687b0682a89042d2efd81047a983dc5325b941844c83415928208657f208e90392839e414e406250667322a190682a89053c82e18150a0c5a5c3d2ec1811fa57f9062eee0b7763408fd2b3c8315b93fdd85b3d7081ce418fff8229c16ae0b0f0ec785e3c149e0d4f6120ac9043c660d057120833343f9a1dcd0647831dd3302098ed920c771418ee1605060778906122ea2418594a56038483ec410f1983415e882908105dc8245bd8830ccd0fe68323ca0660916fa20c2ca4122db441860e8278c2ffe0a430ec9827743e058441af5d8ac63f083617f0b3b6e107108283810594ad604112e0c27682062106144eed810594ab603a08317ff41c0820a410ca0b2972c08e904c5c217970f0b82a5c182e095b75408246c3e360a6173408761c198e15c70f4b985fc7f020ae304e69225c162e20d332ff8565c93be71873d6f82bd45432c381bfb8917c30703) (ReplayFast.packedGroup 6 0xe9b1f3688223b53631fcd4528726c610021dc50fffa9ac4110208310eeb820dc3e6e0cb70f5b82edd6d6216370406b04c414ae1e050fe6abc836d63165527d3833343c66e980d358c300418121fff59588250413120d57055b856dde56216552e137cac7fbc21e36d958c307413c61fff765882e741a26084f0bdfbd8c42caa8e3128197b2c6181209e30fffa02c4185a0a2d0ac78797c2d7e1dbf0594b02c42caa50330666878cc3bda088705438306c1236081b04c385f6c198e0d053d83702c72ca215dec058c7ffd3a62c1310402b5cc4121e0b8f0f27b8b44111e0b295d9875cc6b2e60b29559882e9c2fce9b310f33aecc63c661fcd41c066cc62caa411332fe6acc7ba628a516a6883335ffc20c0904f1bf4c546630a850b428767d7781fd318f19b50c56301dd318b2aa8b433a6308f52fbdad8c4100ad131557082ca4101a1ff55898b5344199affe16c988767da021d9318f19b24c413a294314e40724c7e2620d3f51207c4c61772df60d898f3f843dbdd1318fff82e3dc5a2080d0447704c77c62090f0427a88c37c63ee31040f87d7d4461ee31db18bb345ec628e3184e687bdbec638e510bef6d8c7bfa2f031631885ca42e4edad0e318c302413c61fff511882a142d0a090f0ff78207c3e3e1d9f766882ca43c660ccd2d81688c63ffe97d10594bb0c43cca170f0b6fa00c3d863a4310f278337dd9a21e330666b50c6ae2e94318682a23447249a431840eaa0c4113a1e3365a0833343f9a787d0ebb6a0c7cda241bf63c8abf83e06308010fff8220419021dd7065b82edd0063ecd10f19833359681dfd18fff823d4bef68fd10efa832db1fa3b7d10b94b6b436fa31df50fffa5f4610fe0b8f04af8357d0fa3f281766885955a5a1dbd1bbd38200337a31fff41b083335e7a289e10f8f7cf463ffe93d10fe6832db27a31fff61e887f342e3dc3d18ee287ffc3f9a0ae704af82bdd13a2d9d10b77828143cde1dc50fff82f350da2173f6250855c5f3a31e457ea8b7543b3a31fff24338246c3cb64ab305cb627463b8a1fff05928d1a4179a173f7ea882e5c2dde4ab31da29219bbda30c1d040d85c6c18361f1b0eed82e1c14b20c5904b49c953cda30d050b2a87f3585c186d1cb28b9344199ab560ed68c7c3d9c819ad1840e83274115617330bf982c2c103217d8e968c3414199ac2e0f168c5954ceeda2d1860e878cc3f9a9cd10fceb6d4466599cd1f3f0a2783d9a31fff726885955a9a20ab75a68d40cc142dd4d1f9409fdede8a1e4d18fffbc3442e4e0c67047382b9c13ce1e670fe6a0d843bc20c26c468e86046659f0d18fffbfd44106209570eeb820dc3e6edbe1065b7fd46183a09e30fffb390514a2eb510fce8308c144616130f0987edc10fe0afd0682878cc3f9a08e36da8e0d84e4ce1f46f5a8c30043ffe825149a882504156e15b76d7064d463ffe835106af87d7dcfc18351c728b6543faa30ceb35b58cf4bbaa308090ee287b8c2ffe1eb1280b877c43b0a15850b3987f8c1a6609a30ac1875cc3bd67766eca8c7ffc15fa0d05617087f343e3e0b970ef082ee582a24ab350a8c7ffce02dc1518fff8296c3cb60c1b048d8776c3b0e3fc52225831631ca309e30fff82c4d6bc217becb28c7ffd13c216bed328c7f354e41c65196ab87aec13760c1b0b0d87d1c2b0e1ec737d5729479e42d8a0c528c7ffc3bbe179f0bef8577c3c6e083f5c28709463bceda10c128c7ffc116e1e5f0b5f826fc3b7e1d977a28985ad13c1f451c42885f7c143e15df0f3387a5c1652687b0efab1e4370a3d0a163c8823d43d2e1ff561f087b7b10a3503361c8903ec122e0c27307d8765ceb76df90c028c77142ffe08b97bc877e463b8a17ff63c89a1ec10cad7917bc8c32e4bb7e3d90ebc8c22658f22687b0bd2b9c838f230ccd4dc88227c183e5033044b66e463b8a17ff7cc8822e419720ab961c8b8e44143e8390f1c8d85ac192e8390e1c8d419c2f3d83918f19bb6443d2e0b17048b9d2fbdb230b2930b5924e42e5e1ecf068297f5cd956091b1c928566c6b0e2a5efcc8f06442c6e0bdf0f338a5a43d2e0b290b06b46443b9a09dee8c8c77142f1a1e334b70926738323fe9130b585e5bfd235033060b8309c10021dc50bffb39042d2e1e330ee68585c81f615974c8882bd419eaca910fb087814c2e659d1330d93c2395231dc50682b74455e225cbb04009c17cb77acc9132ff96744d1aa4a696c8885a0412e242eee648cb34416c21e610baa824cc16661f330659834cc2e6608b3055987ecc2ce60cf30af987e2c1896082b0f55829cc2fe60b0b05c582fac2ee61e0b0b7582a2c75a2346947886bc46162e354b3e4f63c461012db11538887ac41962566d0f8469c4610121df10b3887c2414a278eced88c7714103a1ee30f22855c4194a1df1151587ac415f215a304d1832743fc608690f49959ebba23082904328e904c2fe1e5b058b8246cf976d91105308b34493a609330f8b85c5c1a6626f6ec88d97fd870199118ee2b4445422217a50432985fc583261aee888c77143ec21e052c43684463c661dcd0b0b8565c1a0ac611118c8352c2e960d33045987cac19d60d6b1410947ace17e0b16e308cb34458323e210f5c90b7bb4230c01060487ffc1482164105f0828442c2215890f1385e9c2dce15e70ff38205d18220ccd660885954a0660a26e608c7f3412cd8c11e208822e4144e0b2948c0b9046fef20d053f8971047f02208f577907e047d0220b67779087fd4144de8118f1ab0f842caa3dff04e68349b60239181579074046181209e35990878cc139a8011e5a08585bffc31667051b8207c3cbe16df6b906bf863c66cb40e7f0e9f842cce0a370faf85b7d2fc3179f73f0c7f359e41a7e1e1f0820c43c4e1dd70f9bb6f863d6e0bb70b1b87f3414ae1e33060ba328416526e07293d93bab47c309f5579070f86181286e16ef07f7863f9abde18ef0a0d83bbc309e30f19b17841a260b130ef385f7d6bc31fcd0fcb82ca41a0a0bb95fb0717861812e9e10ec48259c3f9a818141b07a787e3c2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f4705638306c163641faf714c7ffdd451ae298600830257b9216410ac4b6845545217ff04beac0438c531fff0673822dc2d7e1dbf5ee4668a745a2083ef514f0b843bbdaa29e1708259b94531dc50bff859f418fa097d150c87cac11560cab055585aac3c660d05069985ccc11660ab30f59826cc2ce615f306a5820ac13d60bb3053987bcc2fe61e2b0b95823ac2ee616eb0fe585acc68d2165716688eb4577920ccd0ee6bb304825e173704eb9d9fc2f8a0a257084823d415ea0cf506a18285dd4120d37059482ee4dcd9bbc9850b82ca4f18e1dc53069820041012d501060685cdce74e1fed0f1682734d4ba6c672fec6f727a39208e70f9b8563c2cbe1e5f0f5f856fdcf62c0b1150c87cac195616ab0699822cc3d6616730bb985acc19ee2cd11d6882734825e166ee8e4c200583920a810b87b2ec38393081d0f71bb3242e3a17c30fe18208c17ce1db70acf82b7d4ca21fdf0f19827dc1a0a08570ee282ca41772fc81066687734c2d60cbf5964911acf279b2c9966882d543eaa09330599834cc2e66082b0f1582a3415e2164cf664c2004101293490f8085f843fc20811060882e9c18ce1ee70480b9ec591921e670fe6822651942af20e464c77142ffe1655063e8a86412fa1f2b0455832ac3c660d330b99822cc1a0a1ecb0bf982c2c2dd60c27059482ee51602fb4906a18ca546ce21dd8fda4c77143dc617ff0efa9481c1ace16e5045a997042c8678ff0ff164d26103a1ee3642482c743dfa09fd0afe877f42d6e0a9f0baf858743c3a16f75aa4e55254ca20bdecaa4c5ffc2caa1e330bcb82ca5d29208f5057a9481c2c7de9498bff822641a0acb41542482ee4199a1dcd0f9fa092459a2ce4904e1879acd6f20d3305f98342cd695ce498ee283094164a08a5382f8f74c2ce61e73069985ccc43b23e0904e5877943f224f770efa99004a40e39250b1f8206c116a0c1b06888d31304931dc5049982ccc3e660d330b99822cc2ce61e6b0bf982c2c2ee6369935a58eb44184a52e10aecb6f442ae21df10f58825bb5093c221598072126181209e359c482a142d0a1dd70ff78207dcf62087d0abbbce2454321f2b065585aac1a0a1e330699822cc3d6616730bb985acc75a22cd1064b82ca577820bb9066685995998247170fb77ce2713c20a1ed9c4c5ffdb3e2165543f8a32243aeee7b1150c825f418fa1f2b0455832ac1a0a0d330b99822cc1a961ecb0bf982c2c3c1616cb0b7582ddc3c66c98948c4833350021c9898bff823d415eab58166448585b2313dc890b0b82ca596820bb90ee6985fc11ee16770efa87b8df91217150b4a87c5412aa0a35290387ddccb82392d053b859643fc60ce12500891142ca6091b040c831ec2bf608071492875e42c6a57fd0ae27f2263daa16e566447722614c2b5810b0b82ee44b59cc89a90387ddb19130801040ea12243cca096506b282d942ecaafb0c244c30043b8a0c1d0bffb9ec45432097d0b3e831f43e5608ab065585aac1a661733045987acc136616730af98352c105609eb05d9829cc3de617f30585878ac2e5608eb0bb98782c2dd616b31d688d1a459a2b9090fb28239419ca099d0f19834142d2e0b2965a082ee4199a1dcd6660904bc14be08ef3b3f85f14144ae109047a8350c15ea0cf5042fba824c03a0b2edc84c78cd921209cd040088f441011c9098ee2820142f8a0a250b02828151411e109840082025ac122bf3490485ac4196217e90b4087c242d2a1ed5055082c347631d609840085bc412e23fe90b40831a43bca09c10f6a87e348a41ea09c904825c42ce2d208c504c27342c1aec090b8b7482614a29ad0c904c200410122bf30b58832c42d021f09042885a55bfe1ec098594b2d0417721dcd30bf829bc3beab80904b8859c4ab760a2f0b2c88c2370130801040485ffc57e616b1065885a043e1216956ff8821442d920c4d313e82c343e5e0af50f6a77fc63dc617ff2bdd87b243fc60ba30fd689e94161a090d0b8687b542e861592c3f8c200410120c810618828c43c62e7b1150c878cc3e5608ab0655834cc2e6608b30b39820ac3c5616eb052bab7c596820c16d6f8c7b8c199a1dcd15f982cdc16aa1f55044685934189a0a8d04a98324c4f01d9f1c4f8820dc2c6e08990fe6a8f8313e397e16038821f590e20b9f68508333452d20d05044ca7c843b8aa6f105928229468d21dcd04ef997fcd6d6086f0f58aeb034de31e330ee685f3413bec4716678833bc2ae21dc54e78820943c4a3ad10eb982dcc1a6617330b4582e2d1d826ca76e78f3b0410dd9cf18ee2821bdf3a2c4a0e678c75e5cce2d8f14a7882ee43d2d94f1a4e98246c2b361e5b0f3d85994dfce1e96ec78c2985c44259d104378200410121dc5040e87b8c3d62e37105e2820947ba661eb0b39879cc1a6617330eb987c2c2c560af30f458d99495f670970f3c9b29c1a460c3d051e87f8c3e8a1f530f8487934109a09710f0685a0411820a48f1b8c7715dae2724b158c83294130a1665238b87a5bdae308010ee28789475a20c290f4b875cc16e61773047982ee48e2e4557069985ccc11661eb30b328246c2d160a73058582fac19162c910f758566c3cb60cdb0b1d87cec138e4afb1b32828049d1e1e790b978835c14a2d870f338c302413c60aa50f5282314198a0ac50f4b9155c12361e5b0bad858ec1a7609c70bc4825642e261ead663887b84724a081b060d82e6cdeee1ecee638c7b3c1802ded134df85a441a823705048cbe28388e31dc50b0282814563255feec38c2074d94e36c10b1e85f6390e31e330fe6a0d84eb821e1b048d8796c7482a120e038f9ec4173e1e330fe6a0d84152e0b293cb56bec6173e1e33054b82ca4f52e0d05544085ffbcf63d5b164d88285c3ffe8bb10b878563c171e084f0f27b2ec7c5a2e9b0c5d8c7e5c3ffea3b1043f8357c2d7e87d0d1d8c305ddb629db10b2a8315cf38ef450ced8c315d94a1edb18666bd6c42fce1fcd7a287d6c7536216556a68756c618020c090620876243e4ec250c2d8c278c1a260b1304f387adda981) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9f0ecfaf7242e4a0925064b855dda9b21fcd050f75366f17e17aeca6cc77142ffe9d590b2a878cc3b9ab0d90afb85bdd7b92fe99045c832e41a0af840d86cc7714103a1ee30bff822641a0ab7590f7e827f42bfa1dfd063f858743c3aa849065cad5236eb31dc50bffa2d65d6b284897a28822e419722a1930bf9c17c115deb59855f9c17c54327f7ac5acc7714183a09e30492834957b92e7b106118288c2c460abf1f4c9bfeb3ab3cd595ee487f34107dcd598ee285ffc11720cb9055c85c943f8a1625049287f342eee0bdf041f85cbc3d9e1e977a2882ca410fa1e33068287734d95609df05308e4947ba6081b0b8d859cc3ce61573060d87c6c1a66173305598776c170e1d8b0f4587eadb4b2dcf10abe76966103a0c1d041e830f42c7a0a5d1aca825a4a0f60ceec92cc307413c61fff0b7e82ff42ffa080305898279c16be0a7f0bdf87e5c16521dc50bff87bdd90b208b9065c87abc3f9ef6310b2a983ec10fa0d0562cc721663b8a17ff73d8bd665fd32167d063e8a86513521f2b0455832ac2d561dcd05dc834cc2e6608b30f59822fc136616730af98352c105609eb05d9829cc3de617f30f1585cac11d617730b7585acce0beecc11a348b3442f8a0a250b02827bdc21208f506a1833d5d4122a650f577d6663f9a17dedacceb265f3320b5f053fb1c643dedc599916b8246cb74df999f4cc8597c2b7ec719067b7a667e3321f0f04a7b1c6418edf199f0cc830dc2f6ec7190b2b786663ffe9e990fdf8257dbd31fe998ee2a1c642ffdde99e38c93a833d33ce99042bb42642c2dce998594b5a643fced099069375a6611320bb97d4c8207c15be16df57f07ea674e32ca990ff78237c19be54bf65a072a66181209e351988341545320bc3684c857db45331dc50bffaf7241972ec9904d79c2fc3fbdec99aa5fb5c03593308010ee285ffc3ffe1f0105f08589c2e4e0ba706338239c15ce09e70bf3af72411720cb90b538309d4e325dbf0f33742663b8a17ff0fffb1c643cca0a67061b87c3c3fde165f04af82d7c19be9349065c82a5c16520d052a5fa6d034e3316555ef071c661a0abb18c38cc2ae412fae7b0dd8cc77142ffe1fff6fb4822e419720ab90b92824953a3208a705ab82c3c3b1e178f05278353df9d20916ce8cc307413c61fff53f482e742dfa0bfd0bfe8200c1a260b130ef3856dc2f7e1f970f5787f3c45ae0b29048d8786c2fb65ba71c92821f5b43217df04068c154778a1e9b04cd8306c2c360a5b059d824ed4c3215a50ed2824e43d3208d8d30cef0647caa0b390fc289c0461c1da19860485954fa961ecd0f19822fd783290197c0c8306c60aa17ed1f2a8296c16da7ec0de0cc3024154a16c53259b3fa418361e9b0f1da728411b217890f4c8596c795a161b0b9d7e06618129019060d8296c16760b39049c87b442ea21e993f6093afb20330c010f4d878ec14f616654ff483365b9420b98cff4c30043cd21759196b73fa618120a5b059d85e24795a16910f4c93afb4fd31fff4df4822dc2d7e1d970594a7d8337d31fff4474b77a410fe16e7055b87c7c1abe0b970557a0fa42caa70bec1f4c7ffd96c21de10eef777a618020c0940f48250412620d310f4487edc19ae0a1762f4af7843c6dc5e98b2a878cdb3d209cd3ea5767a610fa2a19632887cac195616ab04eb834cc11661eb30b3985dcc2d66a800c0f4c3004181217ff717485904142216110ac48205db4220a27066182ca5c822080d0ffa8259c16ce2a190f9585aac3c6628d7069987acc14c2167306a585acd5201e2e9de748207c2dbe16977e74c78cd4481bce986048278d09d216550f19b53a4150a16850ecfb8283a9d3e4e9062ba0143c9d30b294da0a50c53e5184e9d474820fc143e1e970594878cd2101a8e9c1b0b1b85324188e98fff8579c136e0a9f0baf831fc177e16af0bcb9e41ce17e0bdeefb4c20743dc61fff5734aeda50ed216fd0f7e827f42bfa1dfd0af3826dd78d18769f3d8821f5b6d1bb6984dfb18a3b6d31fff55b4bcda4156dab698fffacda42f7ef3698f19b39a366d309e30bff87ffd9cd20bd30632878cc14660833043f85b9c3e3e0d5f0b8985b1c138e0c1b048d8776c3c361d876f34859545432167d04be87cac11560cab069985ccc1166617f062582c2c2ee61e0b05578eb44bdf6392505cb779a63ffecb613ae08777b5cd30c4f6720739a618020c090fffbd6a411eaca6904a0824c41a6216890f4482624156e09b70adb87edd0e51ca69840e87b8c3ffed3a96314a31a43dfa09fd0afe877f42bcebc69854f85d7c18fe161d0f0ead524177d8c698600830242ffe1fff73d8821f41186a8690b20856242dce08175790825f55451a8698bff87ffd7752087f0f8f8357ddc521655150c859f412fa0cd505cb87cac11560cab0b55834cc2e6608b30f59859cc18960b0b0bb98782c2d663ad14c946eea6183a09e35ee48308c144609134d1485ffc15ea5ffae9d4c307413c617ff0fff82e741a260b130ef385efdec620af50fcb878fc16524502fad4c307413c61fff7c5482e742dfa0d1305898779c2b6e17bf42d8b9ec410fae1a944d4ceb442ee608b306558a865ec61e1a98bffa39442fbe2a190b3e831f412fa1f2b0455832ac2d560d330b99822cc3d6609b30b39857cc1a96082b04f582ecc3de617f30f1585cac11d617730b7585acc59a2a2a90efa87e5b45531f97059482ee44a6e0ae34654b5404117e1e635400827bb19531dc50be2828942c0a0a0504f78798c139ae109045f7e2a6183a09e30fffb18a5de521f9d04898205c3f6e087f199687d1c1836081b052d8e90418ae0bb91c92a7ca63bea7192f794c300418121fff6d948250412620d310b4487a24156e09b74394f9ec594529ae10f1b76ca62ffe1fff571482efc2dce1f1f06afb9ec410faee290b2a8a8642cfa097d0f95822ac195616ab069985ccc11661eb30b398312c161617730f0585bac2d663ad11a348b344172e99298fff82ee4c2fe0aaf31d9b54042e7ee129540085bbbc253786b0f318e49415c6) (ReplayFast.packedGroup 4 0xc0b90b9387c3c129eae68e05cc300418121dc50bff87ffd02720c410b2082f842b121d89053385b9c2bce1de70ff38205db4221fcd04b3bfa642cfa0c7d150c87cac11560cab0b55877341a661733045987acc1a4e1f6704d9859cc2be60d4b0415827ac17661ef30bf9878ac2e5608eb0bb985bac2d66705f1d68bb30468d22cd10be2828942c0ae109047a82bd416ce0a2776c082ca4d62581398600830243ffeb23904a0824c41a621e8904c48589c186e0ab704db856dc2f6e1fb70fe6878dc3b9a16570b9bad3443b8aca29150c82494e0bdb2398ee287ffda87208e70b2f85afc3d7e09bf0adfb18a42e4a09250ecb859bd68721fcd0aef6d0e6f17e0cf6ea1cc77143ffec0390f328319c1abe175f0faf82b7c2dbebdc9049285a5c3f9a179f24558a8643b9a0b77382f8297b80731dc5040e85ffc3ffe925943ec85c741786159f0fdfaf72411720cb9055c826bd85b21fcd0fef61f663ffefed905df821fc15ce1f1f04af87ffc1132cdd90eef83414c5f61fff05cb8778542a21dc50bff87ffc10529bd1279f8ae4b9bb31dc50bff87ffc2caa0d0560ec985fc155e0cb973d88a8643e560cab0b55834cc11661eb30b3985dcc2d661fff057b8eb4459a2612ee0ecc7ffc17720b96ff6cc77142ffe9ad90ff78337d7b9208b9065c834bc159e0a970594878cc1a0a6cab1c92877d411a258bd193b66b663b8a17ff416c82e9c2fcebdc9045c832e4157216a71c5db0b662caa74bec16cc771529b2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8d7060bb0b65fbc21636d3dcc20243b8a1ee30bff87ffde1720b050b8287c14110a0c850ed385e9c17ae0d0f05f785fbc163e171f044f8327c3d3e099f0484aa2e4183e1e3360dc822e4197217250492878bc119e0897068282ca5968298b936558333454320a6104bb87cac1a6616730ff887ac4175dc1b98bffb62e410fa0c7d04be8a8641a0a1f2b045585aac1a6617330f59859cc2d160a730bf982c2c2d669ab905948225b3573089765a082ee4199a1dcd048f825dc59a2b8b905d787ac457e616790ab8825c4ab7615a90bb788c248aae1e2f048d8233cd9560a192dc0823143cb6163b0f9d97adb71732cff0ee2762e6112e98b9e5a083334a065a8b98b2a87f341a0a47a6f85ced664199a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17290f0785c3c2b1e0b8f0427b8b44111efde10f0b7a1e6100208090ee285ffc3ffea7b90640820c416121e2704ab8775c106e1f37065b87adc176ebdc9045c832e41572) (ReplayFast.packedGroup 0 0x8010fffba1e41502))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124)) (b8 : f 8 = false) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b60 : f 60 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 85, 90, 120, 152, 169, 180, 193, 207, 249] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 42 ||| pos 45 ||| pos 60 ||| pos 76 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 120 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 249).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h85, h90, h120, h152, h169, h180, h193, h207, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b42 b45 b60 b76 b84 b90 b96 b103 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
