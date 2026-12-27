import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(39,false,true),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (39 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0


namespace Packed32Bank.R1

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
  (∀ z ∈ ([(31,true,true),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H2 := by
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

end Packed32Bank.R1


namespace Packed32Bank.R2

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
  (∀ z ∈ ([(31,false,true),(31,true,true),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(31,true,true),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H1 := by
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

end Packed32Bank.R2


namespace Packed32Bank.R3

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
  (∀ z ∈ ([(8,false,true),(31,false,true),(31,true,true),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(8,false,false),(31,false,true),(31,true,true),(39,false,false),(47,true,true),(35,true,false),(25,true,true),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R3

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 131954818023496) (.fork (leaf 113) (leaf 2)))) (.fork (.fork (leaf 130) (.fork (leaf 469803011) (leaf 638797008801739530532833755139))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 8246941245443)))))) (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 91818415939715))) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 110512261177481) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000834017453136398098442))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 119691183188135269071143044)) (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 113811198713999) (leaf 88520417992845))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) (.fork (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 84023517546408279781031942))) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 121508719730843) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 125906229469349)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 127005338443943) (leaf 127005875314855)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 1384489) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739076749) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129968307114532419996565646) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319406406267060242) (leaf 33538661834789))) (.fork (leaf 29140480991253) (.fork (leaf 33538661720085) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 65424767508519) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65424633258007) (leaf 65424633159703))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 1515577) (leaf 35737953558553))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 55531042086981))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687948871)))) (.fork (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 127008023060679) (.fork (leaf 110514274869385) (leaf 119310502125705))))) (.fork (.fork (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 44535388872717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629957))) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 1695823))) (.fork (leaf 44535523106831) (.fork (leaf 61028331806735) (leaf 52232104534087)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364644900102929432590) (.fork (leaf 113813078204559) (leaf 122609439694991)))))) (.fork (.fork (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 53331750412365) (leaf 101553901283135817486237712)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 1744981))) (.fork (leaf 51132995625029) (.fork (leaf 64327672045651) (leaf 46734814781461))))) (.fork (.fork (.fork (leaf 64327135158293) (.fork (leaf 64327403610181) (leaf 48933972254741))) (.fork (leaf 64327403610133) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 1761367)) (.fork (leaf 65426915254295) (.fork (leaf 65427317907539) (leaf 52232641470487)))) (.fork (.fork (leaf 65427317907479) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 142056975131983386175389846))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 53332287348761) (.fork (leaf 53332287332377) (leaf 66526963769369))) (.fork (leaf 119311441764553) (.fork (leaf 136903762043081) (leaf 136903762026697)))))) (.fork (.fork (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 143870437670901272314216604) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (leaf 140202699579599) (.fork (leaf 1843297) (leaf 53332690051153)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70925010329693) (leaf 53332690018385)) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15369789603) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))))) (.fork (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872)))) (.fork (.fork (leaf 108807456308923179341512744) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 68726792429645) (.fork (leaf 59930162339885) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 61029808201775))) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 132507191861423) (.fork (leaf 149916247450678124873580752) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 68727329169461) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 136905641205973) (.fork (leaf 139104664461525) (leaf 139104664330421))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))))) (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975031351) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 140204310323415) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (leaf 70926620958785) (.fork (leaf 141304358904001) (leaf 141304224686273)))))) (.fork (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4325661))) (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4292895) (.fork (leaf 4210983) (leaf 4227369))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4210995) (leaf 4276531)))))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4211019) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260177) (leaf 4292945)) (.fork (leaf 4309329) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))) (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4276579) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433))) (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4432411) (.fork (leaf 4465183) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4407783))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 1204235) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 1597451) (leaf 1597579))) (.fork (leaf 13422911560) (.fork (leaf 13691347020) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362435670) (.fork (leaf 1925259) (leaf 16107266160))) (.fork (leaf 1990795) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876))) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 1204283))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422977096)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14228283476) (leaf 14362501206))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 16107331696) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 13691543628) (.fork (leaf 14228414548) (leaf 14362632278)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925283)) (.fork (leaf 16107462768) (.fork (leaf 1990819) (leaf 16644333688)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 11274772520) (leaf 11274838056))) (.fork (leaf 109962437656616) (.fork (leaf 11275034664) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 12550783022))) (.fork (leaf 1597499) (.fork (leaf 1597627) (leaf 16107659376)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13691805772) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 1597547) (leaf 1925315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107724912) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 116561923440716) (leaf 13691084876)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 136353669906516) (leaf 136353804124246))) (.fork (leaf 16107921520) (.fork (leaf 738238467) (leaf 1275109379))))) (.fork (.fork (.fork (leaf 1275125763) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 4496449539) (.fork (leaf 9060786307) (leaf 13087318147)))) (.fork (.fork (leaf 13087334531) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 37934023614467) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 21442020302851) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 118482109776551452418818180) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 25840603750407))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))))) (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 79724190736521)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011296305306026116)))) (.fork (.fork (leaf 1237015) (.fork (leaf 47832447049751) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 48929945346057)) (.fork (leaf 48929945329673) (.fork (leaf 48932092846089) (leaf 3959660571)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))) (.fork (.fork (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 88521223397525)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 95119098552453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 1368103) (.fork (leaf 56628003282983) (leaf 56627600613383))) (.fork (leaf 96218610196615) (.fork (leaf 100616656707719) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (.fork (leaf 57727112241161) (leaf 89464347826477860678582308))) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 1417261)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 130304812884139)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 131781917195880447467733156) (leaf 1499191)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 93696104730989123407855638))) (.fork (leaf 105015642841255) (.fork (leaf 135801968418983) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 135801968320663) (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 35737953558569) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 132990990575935767857922200) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001260109979))) (.fork (leaf 1548349) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))) (.fork (leaf 69823350956087) (.fork (leaf 96114251522628260181950494) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 4362592289) (leaf 17248559281)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 55531042021381) (leaf 117111478853765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 117111747289221)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 98531217821732469624815622) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 119310502125765))))) (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 128106595147913) (leaf 128106595131529))) (.fork (leaf 59928820162573) (.fork (leaf 130306960629963) (leaf 130306960629901)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989293708) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439695047) (leaf 131405532717255)))))) (.fork (.fork (.fork (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 131406606491847))) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 51132995624981))) (.fork (leaf 64327672045589) (.fork (leaf 121510330785941) (leaf 134704470319301))))) (.fork (.fork (.fork (leaf 121510599237781) (.fork (leaf 119311307415701) (leaf 141453323896930263275028676))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (leaf 135804116164807) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089448598))) (.fork (leaf 53332287348821) (.fork (leaf 66526963769431) (leaf 136903762043093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 1794139)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 122609976598687) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 70925010329689))) (.fork (leaf 70925010329681) (.fork (leaf 70925010313305) (leaf 70925010313297)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 130307766132963) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 135805324288227)) (.fork (leaf 128108608643239) (.fork (leaf 1908841) (leaf 136904835915977)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 128108474212521))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630988)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 140203907735727) (leaf 140203773452495)))))) (.fork (.fork (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419347177) (.fork (leaf 149916247450678124873580720) (leaf 1990771)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 64328208916533))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 139104933028021) (leaf 136905641074869))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785076) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672183) (leaf 136905775308983))) (.fork (leaf 140204310323383) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641238713) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 8389615675)))) (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 16846119099) (.fork (leaf 68727732084797) (leaf 139105067245757))) (.fork (leaf 139105067180221) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 2105473) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 4309251) (leaf 4227341))) (.fork (leaf 4325659) (.fork (leaf 4260137) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4292909))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4325683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 4211007)) (.fork (leaf 4292927) (.fork (leaf 4325697) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4325715) (leaf 4342099))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4292959))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4309347) (leaf 4260207))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4260215)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4407683) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4473253)))) (.fork (.fork (leaf 4456871) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4555181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4555183)) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4473273)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4456895) (leaf 4424129))) (.fork (leaf 4489665) (.fork (leaf 4407751) (leaf 4440523))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4489677))) (.fork (leaf 4538829) (.fork (leaf 4506063) (leaf 4538831)))) (.fork (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4522457))) (.fork (leaf 4407775) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4473319) (leaf 4424169))) (.fork (leaf 4473321) (.fork (leaf 4456951) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1138707) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13690830859) (.fork (leaf 14227767307) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 1335315)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11677319187) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 548883)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 14227767315)) (.fork (leaf 14362001427) (.fork (leaf 1794067) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 16107044883) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 16643981331) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14227767331))) (.fork (leaf 14362001443) (.fork (leaf 1794083) (leaf 1335387))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 16643981347))) (.fork (leaf 100066832859176) (.fork (leaf 12550733864) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 112161729380396) (.fork (leaf 117659287601196) (leaf 14698250284))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926))) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1531971) (.fork (leaf 13422362683) (leaf 13423304776))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 16107044931) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 16309125196) (.fork (leaf 117661971955796) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 14698594390) (.fork (leaf 15772336214) (leaf 131955757547606)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 192) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨extraU0, (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3000100410000003).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3800140008001a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 8 code 3 10 == pos 36 ||| neg 72 ||| neg 103 ||| neg 104 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 36 ||| neg 72 ||| neg 103 ||| neg 104) := by
  have hr := Replay.Compact.run_sound f s0 8 code 3 10 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 36 ||| neg 72 ||| neg 103 ||| neg 104)) (b36 : f 36 = false) (b72 : f 72 = true) (b103 : f 103 = true) (b104 : f 104 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [72, 145, 207, 209] := by
    by_contra hno
    have : (pos 36 ||| neg 72 ||| neg 103 ||| neg 104).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 72 : Nat) ||| 2 ^ 145 ||| 2 ^ 207 ||| 2 ^ 209).testBit k = false
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h209 : (2 ^ 209 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h72, h145, h207, h209]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 209/2=104 by decide, show 209%2=1 by decide] at ek; simp [b104] at ek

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
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (39, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 39 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b36 b72 b103 b104


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x18000c8a1a440a45809107114188b020002228211400883f0a0f85c0f08370a0b8501c20ec2836160584198504c2806107a141d0bc0d08350a0a840285872103214090b0442004287c141e080e0a1b05c1608060a1d050682028286416090401050f02838101814340be0a0402050e020602c0808100a000587fe03fe40ff21bf80bf901fce1df80df902fc867e027e403f30f7c077c81be435f015f202f9e1cf80cf9027c0c7cc11f001f21f7983de01de436f20b7803790ebce0d7805790cbc825e005e43cf3073c033c869e414f004f21c79f831e011e410f000f30fdc07dc81ee61bb80bb901dc876e036e40b73866e026e403721eb80eb9035cc3570157202b90e5c065c812e7862e022e401703e73079c039c86ce60b3803390e9c834e014e43273824e004e43c720e3806390d1cc147004721c39061c021c820e7c00703fb20fd807d986f602f6407b30eec06ec8176433b013b201d9c3db01db206d90d6c056c80b661cd80cd9026c86360236401b3c3eb01eb207581b5982d600d643ab306ac02ac8656412b002b21e59c1cb00cb21a59052c012c871660c580459042c801607e641f33f81e606e64173007330ecc06cc816661998099900cc87a603a640d3386a602a6405321c980c99024cc113001321f19078c038c86c6782c600c643a301a33028c0c8c8246601181e19070c8186068641433808607064183204180819000cc3fd01fd207e90df405f480fa7c3bd01bd205e819e9827a007a43dd30774037486ba415d005d21ce9c19d009d218e90474007487da60f6807690db482da00da43ad3c1ad00ad219680969805a079a41cd303340d34829a404d038d20c69c08d010d200690fd407d481ea61ba80ba901d4876a036a40b53f0cd404d4806a07aa60ea806a90d54c155005521ca906540254822a700540f9483ca40e5036520b2980ca074a41a52052819290494f00940f14838a018a61a280a290114c3850185204290414001487f2707e403e486f24179007921dc9837201724339209c801c90f64f83b201b243590159301640e648332604c818c90464803207d241e9381d206d24169203481d4906a4c0a903292094900a40f2483927819206924149004930e24062481126084800490fc483e201e24371382e200e243b120d8805890cc4c131003121e890744034486a27f82a200a243910191302440444802261f080f09038486c202c2406138742034240a12190809090084c3c101c1206090d040504808278702030240810101300040ff883fc607f01bf105f880fc077c41be3817c067c413e201f01ef10778c0de035e20af101780e78833c7c09e031e208f000f187dc03dc40ee30db805b880dc43ae01ae20571c32e012e201710f380738819c61a700a710138871c031c408e3c10e000e21fb00fb181ec06ec4176301d80ed8836c40b60336209b1c03603d620eb103580d5882ac602b01cb10658812c062c41163f00580f9883cc01cc61b300b310198c3a601a6205310c980498804c70f180718818c4346014620231870c030c40862083000310fe8f07e803e886f402f4603d01dd106e8c0ba033a209d100e80f6883b4703680d6882b4405a039a20cd181340634411a200d01f5107a8f81d406d4416a006a30ea806a8815461950095100a88794039440ca386940294404a21c500c510228c10a000a21f9107c803c886e4782e400e443b201b2302c80cc88264601901e91074881a406a44152380a4072441922049008910048c3e201e2207110d88058880c47f0e880688814406446091001110f08c1c200c221a110508010887047060802088204400203fc20fe181f806f8417c203e01de106f0f02f00cf08278007861ee00ee10370c35c015c202e10e700670813870c700470803843ec01ec2076186d802d8406c21d600d6102b0f86580258402c03cc307300330869860a6002610e3083180118410c3801807e841f4207a01ba105d0c07403b420da102d00cd082687806807a841d400d430d50055080a861ca00ca102508228002843e4383c801c8436420b2003210e90c1a400a4219210490009087887e0e2006210d100510c044038420c2181080208400421fc00fc103e0e1bc00bc101e08770037040b830ce004e0807043d801d8206c1e1ac00ac101600e60c1980098218c18230003043e820f4007410da0e0b4003410ea0835001504328304a000a0879041c800c821a41f05200120871003106044008410020c3f001f0207810dc005c080e070ec006c08160433001302018187a003a040d021a800a810140f0e40064081204110001021f0183c001c0436020b0003010e80e0d0005010c808240004043c030700030086804140004021c01ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe730a1cc3a2c3073043d081cc298c3fb318990becc2cd437b30e3509ecc3dd43bb304f50aecc636433b30e0108ecc2e443db30e410b6cc3f4435b30f71096cc38c439b30f9b0a6cc3eac1c3518d98200843660a7a1f5987ff85d660a021b598acc84d6638b21d598525855661efa1959879e84566082a1e5982c1859660af61a5985e1849661f5605268e2cc14f428b309e70c2cc379c20b30a6b0fccc39ac2f330b7b0dccc3f6c273304150eccc13f41bd11599829e866661c32119987e487a6613d21699879e86a661fb6129987be872661cd6149986f38292a31330dfb084cc2fec3e330e6b0b8cc2dac36330a5b098cc379c3a33043b0a8cc3dc432330a4b088cc27641bd11e1982588586627d21a1982d8848661c3a1c198782850661f22181987b8840661f361fe987d585fa61f761be985bc82c9227d3053d0ef4c3c2c2bd30e5d0cf4c7da423d3043d0f74c28742dd30e8b0d74c2f8c25d30bcb0e74c126429d309f50c74c2ae421d30e8302b947da61cba04088bb4c100436d30b2109b4c3c840a011d698764855a61f0a0eb88cb4c2b8c22d3058507f4479a6147a1669872e86ea234d30ac30b64449a6147a1c698ed4851a61e8e186985f1841a60b561fa987fd827d22f530517074746ea61c7a13a98928828f23b530f0b0ad4c42a433531e9108d4c14f43d5310a90b54c6f443553043d0954c3d1c395305ab0a54c3fec31530dc70c94442a60a7a1f2985b385ca61ece1b2987d584ca614d61d298203854a6178e19298a04827d222530b3d0f14c142c2c5312290585468a61d760fb88914c3f4c38530af302de450a6091e18298747840a6142e1fc9828b85f26099e1bc985a7852822793056d0ee4c3db41bfd15c9859e8672615aa11c9826a87b26162a15b08b64c130c1e791ac9825884b261e161cc9878285326090a1d908c64c291421930e450fc847d261e0a0b248ba4c385c369309cf026544d261c9a0a4a8ea4c3db42a930b6d04ff46526156e114985db87926142e1649858b86926099e124987a787682389304cf0a24c373c309309cf0824c3a3c3f130b3d0bc4c122c37131a8909c4c3c4c3b130a130ac4c144c331305bd08c4c162c3d1304330b44c3c7409951a89859e84a2609161c8985b18522609c6188982de842260b161f0987ae87ac22e130e5d02d846c2614d6051a8984c15843a130f050a84c387432130f9107b8444260ada041e8f04c2cf42c130ad50d04c135424130b150e04c2e540b79140986f183cf23013053d0804c3c2c3fe3043d0bf8c287437e30e8b09f8c2f8c3be30e450af8c126433e31f0108f8c2f2c3de30a8302b945bc60b2a05548d78c12c425e30f0b0e78c3e7429e318510c78c6dc421e305ab0fb8c126c2ee305670c6846dc6096213718785875c6143615718723865c6174e11718598879c61e6216718296869c616e212718a4883fca38e304f70a38c3fdc2d2118718734841c6169205bc8fd8c12c42f6318b1078546ec61c2e0dd689d8c64c43b630595026a456c61f2a05bc8cd8c3e8c23630e53052547ac61de616b18209828aa35630a85052544ac608021cb1829e852c61dca048c8c58c3fb42163041d0ec847cc6156e173182db86cc6142e1331828b874c6099e15318747860c232630ab70898c16dc3c630a170b18c145c346304cf0918c3a3c3b011c3184e8814022863051702db460c60b2610318fc083a4a3fa304ed0be8c285415a91bd1878584f461c561dd1829583a2a2ba304b10ce8c3cc423a30b310f68c2dc42da309f102d846b46096212d18785873461cba14d1852e863460b6210d1828e83a2a3ea314010ec045d461c461b5187e1816f226a304b10ea8c3c2c2aa3049b0ca8c159c22a305b10f28c3a2c2ca3041d0d28c154c32c11251852e87e4238a30e4f0285451461f660eac8c28c117420a30f9d0fc8c12c42f230f0b0dc8c387427230a1d0ec8c16c42b230e8b0cc8c166c23230b6b027347a46143a0e8a8b48c122c352304dd0f1044a4608961c9184e583a2a2923044b058e462460b560f868848c2cf43e230b570b88c123c362305930988c3a4c3a231e110a88c39a432230dfd0888c290c0b791e11872c829a22c230f8b07314684609aa1211856a870461d26141182c9860460886101184fe816f23fc30a17024745f86173a1be18a7084f8633020a3c8ef0c16ac2bc30ffb077a46786091e11e1874787b86142e16e1828b86b86081e12e1826787386169e1c208a70c2e7415e918e1820e843861fda1f6182d885d860aba0e8a8db0c12c426c30e090eb0c14240b61156182d58159a32c3054d08b0c38f43cc30e870b30c3eac098d1a61878584986099a1c618543851861d0e186182d5841861f561fa182b385e861f4e1ba1874584e861d660ff28ed0c2cf42b4311a1024546686142e04ce88d0c2c2c3d43050b0b50c3dcc354304f30950c162c39430dd302de45286167a18a182458428616161f21828585c8617a61b2187e984c862282058a8e90c2cf42a430b0b0c90c142c22430fd30860478861d9a162186e6868860a960e9c8910c29140b611c218f608122a2843048b0c10c123c20430e8f0fe0c285c2f8305170de0c103c278304cf0ee0c2d3c3e8115c1827983d0a338304f302de4470616c605bc8f60c142c2d8312c10d60c3f2c0b1512c1859e87306161614c18285863061ba610c187c1816f23e830b0b0ba0c4d0436830e4b02c544d06167a1d418585855060a161941877e8450616e605bc8f20c3c2c2c830f870d20c159c24830f2d0e20c3e741d15144187f683a2a308305ab07a344106142605bc8fc0c2cf42f03048b0dc0c2d8c270304e30d00476060b2615818f4083a4a33030f4708c0c16ac1ff51e81850985a06167a1a81824584a060b7a1c8182b1852060a26058a8c40c144c210304e302c547c061f0a170187648126236030b3d0980c164c3a030e930a80c3d8c32030e1302de44406167a1e01829185806084605bc8d00c16f42403041302c54700614d60e9a8a00c122c30030f2b0800c12ac0b15) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb370ff645a761c221a9d874b84a7608ae1c9d850b852761e2e189d820784276099e1f1d85c7876022e3b0ed1028046c762a3a131d87cc874761d1215b48a8ec2b6c323b09db088ec16ac3c3b0e6b0b0ec3aac343b049b090ec2c6c36d91c1d8282850761c3a181d873083dc2203b0b0d051e47fb6280204e48bf6c39d416191bed85d384fb61cce1ded82d5857b616d619ed8755847b609361eed878d86db22ddb05670d76c3d9c25db04e70e76c16ac29db0a6b0c76c2dac21db0a1b0fb6c11ac2edb059b0db6c3cc426db1df50598475b62ba20a3c8ab6c2e9c32db10ad0233445b61e161e6d85f6859b61c7a1a6d87a3849b6158e1c6d82d5851b614d6186d82b3841b608ce1fad820585eb614161bad825984eb60aa60e8a8ed6c2cf42b5b048b0cd6c168c235b0ba3024947ab616ae16ad826b86ab6142e12ad828b872b6081e14ad8267862b61d1e1f508856c16ac3e5b0a6b0b96c2b1c365b0e3d0996c28f43a5b0e1d0a96c28742c59192d8785844b61ffe1e2d876583f8a2c5b04b10d16c3c2c245b049b0e16c159c3ec1142d871e860b630a20a3c8816c2cf43f9b048b0be6c3bf4379b0e4b071944f3609621dcd8785857361b8e19cd85e3847360b561ecd853585b361e8e1acd874d84b361ece1ccd871e85336147a18cd870e84336143a1f608fa6c3d741455174d8a3a8123a369b09c509a6c3f143a9b0e250aa6c6f44329b199508a6c159c3c9b04e70b26c16ac349b0b6b0926c286c389b059b0ec6451361e8e184d8563841360b561f8d853585e361d561b8d824d84e360a361d8d8200856360962198d87988463616621e8d822885a361ca21ef48d46c12c4251b049b0e46c5bd43f29148d8770862361ea21f948846c2b6c3e1b0e270b86c56d4361b0ec302d444c361e7a1d0d8761854361b8e190d82d58389a221b0dd90f06c3ce416b1160d870d868361f560f3a8906c151416491c0d87c4850363fea180d85548403616720b588ffac14f42feb0f890dfac2f6427eb047d02d4477d6080215f58258867d614a211f587c887bd60a0216f587a8816c235eb04cf0ec044bd614d604668e7ac162c29eb05bd0c7ac6b941d9d10f5850b87dd6081e1f308bbac2adc36eb0a1709bac103c3aeb04cf0abac50043e6119758ba482a3a22eb0b3d0f3ac78442ceb0e690d3ac14a420e112758294816f238eb0eb30745451d6142e0bd68c3ac2d5c20eb0a17051b47ed6140217b5855886ed6092213b582c8876d617621c708adac14f4336b05a908dac2c0c15511eb587b386f422d6b0b3d0d5ac122c256b1d350e5ac162c296b04cf0c5ac3b3c216b0a170f9ac145c2e6b048f0d9ac383c266b10410749474d60a2615358749864d6091e1135850b878d608ee163582bb868d61baa123587ae81032386b1d490a1ac4f24306b0a150b78440d6156e1fd582ca82d522fab1db10deac675427ab1db10eeac6b54276115d5850b8103a33ab0ab708eac668428011ed5873b85b561c2e0a8e8d6ac103c25ab0a17055b4735616260e928a6ac102431ab054507454435630820e3c8faac2cf42eab048b0daac3f4c26ab0bd30d0047556091615558585865560a1611558e908795617a6165587e5869561c1e125582c5871560a2e0ece8a2ac3d0430ab0f31082ac53641ed51f95825885e5609361b9582ad84e563ed205b08ecac278c2b2b0dfd0734466561d561195823587a560b561695853586a561776129587b386f92392b1431074745256167a18958594861c2212b04cf0f8ac3b3c2e2b0a170d8ac145c262b0e4f0e8ac383c225115158745864562ac20f46888ac3b243c2b0f850b0ac3814342b0e89090ac2aa4382b0adb0a0ac3b6c302b05ab080ac29ac3fcb05670bf2c11ec37cb1bd1059244f961ffe1de588f2857961c7e19e5879183f7a23cb0fff0f72c128c2dcb0ea307bf46b960a2e0e0e8972c5ea4169d1ce5820085396096218e5829e843961e161f65875585d9609d61b65820d84d9609361d6582ad8559609b61965851d845961ff61e6586e385996144e1a6582d3849960ace1c6587f385196208a1865826384196138e1fa587d585e9616d61ba587cd84e9617b61da584fd856961dce19a5853d846963e8a1ea58a1285a960b621aa5878284a961ee21ca58e12852961d1618a5852e842961c8a1f2585f185c9617961b25859284c9613ea1d25824c85496090619258210844960a721e25879e8589608521a2582808489608c619b88e12c298c323114258200860960a7a1025878587f161cba17c5852286f163ed213c58a62877161d1615c582428671614c611c586f487b16166a16c585a086b1609fa12c58280873161f821da88a62c14f4318b0be30862c711417951f45825885d160a7a1b45878584d16143a1d45870e85516319219458d68845161d161e4582d88591617c61a4585e5849163ed21c4584fa85116093218458596863a2208b04b10fc2c3c2c2f0b1e690dc2c6214270b15f90ec2c2e742b0b043d0cc2c2874230b0e1d0f42c63242d0b0e8b0d42c16c4250b0be30e42c2f2c290b042d0fb44621609621085878587c1617da1705821e86c161cba1305852e874160b6215058745864163592110585318781637f216058735868161bf61205859a87016149a14058226860161ee21005852587fe61cb617f985b582f9a37f30a5b09fcc379c3bf3134907b8457e6080219f98258847e61e161ef98b9c85be630121af9872e84be614ba1cf98d68853e60b6218f98745843e635921f79853185de633721b79828084de613921d798bb4855e62cf2197986fd845e61cd61e79852d84c222cf3053d0d3cc2cd424f30e350e3cc716428f30f750c3cc292c20f30a210fdcc3df42f730a310ddcc105427730f710edcc2dec2b730a6b022d466e6080211b982c487ae61bd216b987ed86ae6087612b98735872e616d614b9852d862e617f610b987b887ce60a820b348b9cc1004367304b1099cc3c2c3a731e190a9cc2914327304c5089cc2b143c730f850b1cc3914347318c9091cc16c43873) (ReplayFast.packedGroup 6 0x1bab82b384eae09ce1dab82d5856ae16d619ab85cd846ae0b3618f28f55c126c2d57055b0d55c10240b6112ab87ce872ae08ba1d908a55c12c431570ef10855c37c43e570ff10b95c4b2c1fb91b2b859e84cae09161d2b85b1854ae09c61cf48c95c122c2257058b0f15c2ccc2c570b730705468ae297a167c8915c2ac43857048b0a15c1374305704f10815c3d2c15391fcb878285f2e083a0f708de5c371c27970bc70ee5c3f1c2b9705ab0ce5c29ac23970b6b0f65c286c2d970e9b0d65c15ac36d912cb82588732e1e1614cb856e8632e083a10cb87f687d2e29aa05b08ba5c792c09611b4b87a384d2e158e1d4b82d58552e14d6194b824d8452e0a361b6c8f25c126c2c970f870d25c512c0b61124b87c88712e2da60f308a25c2b4428c5184b87558412e08d61f8b82d585e2e14d61b8b87a384e2e1ece1d8b871e8562e30160a3c8cc5c159c23170ac70c4547a2e1b8e168b85e386a2e0b56128b85358722e1e8e148b87b38622e1c7a108b851e87c2e0962170b878586c2e1f3a130b822e863423a170b8b07454542e1dc6190b82c98442e3daa193c8f05c12c42c170bf105f04682e0962120b87858702e37a21ccc8a05c29ac3d69180b82588402e31c20f0a8ff9c6f442fe70e3d0df9c6f4427e71ad1051e477ce096215f38755867ce08d611f382d587bce14d616f387a386bce1d3612f3871e873ce147a14f3870e85c2231e70f7102d8443ce16621f73879885dce13a21b7385288140226e70aed0eb9c69cc2ae704cf0cb9c668c22e70a170f39c13cc38a11673887a82ada34e70aed0939c7b4c38e71da10a39c4b942d05187382a883cc220e71a69029e47ece3a26053c8bd9c3d1c37670ac709d9c16ac3b670a6b0ad9c3aac3367051b0899446ce1d2e1eb3822b85ace142e1ab3878b84ace081e1cb38267852ce171e18308c59c7a0c212110b385f686f4a3e6704b10b99c3aac3667046b0999c16ac3a670a6b0a99c286c32670e9b0819444ce08021e338798858ce16621a338728870c224670e270e19c3c9c286705ab0c19c39ac21051033879887f4e166217d3856887f0a37a7050d09e9c2e7417b91dd387498574e3f4605928ce9c3a4c23a7188102c947b4e39a6048a8b69c58341fb11ad3824584b4e3ca61cd382078534e1c1e18d3850b8434e0a2e1f53824785d4e1c9e1b53876784d4e1d261d5382c98554e1616195382858454e1c961ac08f29c2cf42ca712930d29c285c24a704cf0e29c4e4c28a70b4f0c29c3d3c20a705170fc9c2c5c2f270e8f0dc9c2edc3421139385858764e0a1615938e108664e3d2611938e4a83a4a3d270b3d0b49c2b5435271b13026a44a4e167a1c93855b8524e1c9e1893856a8424e09aa1f13858585c4e0a161b1385fe84c4e1c8605bc8e89c380c2a270b0302dc4644e0802111387988784e16621613852885c72342704010909c3aa4382705a90a09c372430270b8902804404e1d261fe38c318164a2fc70baf0df1c5da414dd13e38de88778e332a15e382b38678e09ce11e382d587b8e16d616e3850d85db235c7048b0971c137439c71ba30a71c3a4c31c705930871c75543ec70e4f0bb1c153c36c70a1709b1c385c3ac7040f0ab1c133c32c704f708b1c3fdc3cc718310b31c7d5434c709cd0931c2d2c1d391c63856882cc228c7045d05564618e15c6106387b1852f23f4704e30bd1c2d8c29791ba38a1084e8e28521da38cf085b722b470e03079e4668e167a11a3826787a8e1d9e16a3850b86a8e0a2e12a382478728e1c1e14a388e08164a31470a3d0851c5f843e470f470b91c5f0c364705190ef044c8e08021d2382588548e174e192387338448e0b561e2385b58588e1d561a23824d8488e1e361c2382d88508e1e62182385988408e17221c308fe1c11440b6117c3825886f0e1e8e13c384e38770e0b5615c385b58670e093611c3853d87b0e3e9205b08b61c12c435870f0b0961c3fc4398705450a61c54541fb918c382708430e16221f43874b85d0e08ae1b43850b84d0e1e2e1d4382078550e099e194385c78450e280216828f21c4c0c2c870ad305054690e0a7a124387858710e0816144385058610e1ea6104382a987e0e1e7a178386e386e0e178e138382d58760e14d6158387a38660e1ece11838e4883f723d070a170d7a45a0e220218308d41c2b6c250709db0e41c16ac29070e6b0c41c3aac2107049b0f81c2c6c3b19170387a986c0e1416130385d38740e1cce150382d58640e16d6110387558780e0936127c8b01c14f434071efd0901c16ac38070a1b0a01c2e9c30071bdd0801c3cf43ffb0bc70bfec3f1c37fb0a6b09fec2dac33f91dfd829e857f61ffe130c8cfec3a6c23fb056b0ec647bf60a7a16fd875586bf6093612fd86e3873f63b1a14fd879e863f61e3610fd8dee87df616d60e668bbec151c36fb0b4709bec16ac3afb0fab0abec286c32fb0bab08bec2a6c3b191e7d8728851522cfb1edd059e469f638fa04b0893ec3c6c3b191c7d824d851f62442187d8785841f60ace1fbd87f385ef617960e8a8ddec3d9c277b05010edec29ac08d515bd87ff84232337b0b13054c446f60b2a09ec8f5ec122c2d7b04dd0d5ec152c153912bd82d5868a2397b059507aa452f6167a18bd8245842f60a261f3d8509873d22e7b0fe90d9ec40f40b25133d86e3874f626ba0bc68a9ec165c1621193d8270829d2227b0ee302c9478f60a7a163d87ff868f61b86123d857e83cf2387b053d0a1ec3c2c307b04530246440f637620a8e8feec38f42fbb19dd051e46f760a7a13dd878587776172615dd87c983fca33bb041d08eec3fb42c591edd82de85b76081e1add870784b76142e1cdd828b85376091e18dd87678437628020a928faec2b440b61175d875586d7608d6135d82d58757614d6155d874d8517232bb0b3d08aec2a4c3cbb04930b2ec500434bb0b230a7a4497609c21c5d87718106228bb0a1b0c2ec3d1c20bb1d6d071e47e7613ae179d85eb86e761ed20a9889cec3a5c3b3b0f970acec285c333b0b1708cec133c3d3b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1309a7c57043a9f0e210aa7c3ca4329f125d08a7c7bac3c9f0ba10f4d4593e211e1a4f82aa8493e1cca16728e27c7524289f1c350c27c4f24209f0ab70fc7c3adc2f1f05b70dc7c59cc271f0a170ec7c385c2b1f05170cc7c2a94231f0fa50c4747a3e156e168f875b86a3e0b6e128f850b8723e1c2e148f828b8623e081e1c488847c16543e1f05550b87c2adc361f15d50ca444c3e16ae1d0f8b3b8135a2a1f0b130c87c2a64221f174d07494783e2baa048e8b07c7f841d251a0f824d8483e0ace1ff28e07c38f4281f0a3d0c07c3fb4201f041d0d3547fde1d3617f785638522a37ef046b09fbc700430951df78594816f22bef18730cfbc286c23ef051b0f7bc16ac2def0a6b0d7bc159c25ef0ac70e7bc6f443fb914f7824d863de0b3610f782d587dde16d6177787a386dde09ce13778de8828f23aef192b02de455de1c7a19778bae86d2a22ef0b570f3bc6cc409ad1677850b869de0a2e12778267871de1d1e14da8a3bc140c1e79187787cc82aa220ef050d0ac347ede0b5617b7853586ede093613b782b3876de158e1a0a8adbc2974179519b78886814c2236f0ac1029847ade1d5616b7823586ade0b5612b78535872de1e8e14b7874d862de1ece1a0a885bc37443e6f1c5b0aab45cde138a1b3787e284cde144a1d378712854de37a219378cca844de0ace1e378273858de0b561a3785b5848de14361c3782cd850de16621837892b83cc2206f04010febc38ac2faf09c50debc3f1427af0a250eebc38942baf1bd10cebc665423af05670f6bc2d9c2daf05ab0d6bc3eac25af0a1b0e6bc3d1c29af0b5b0c6bc6f4c21af1f910fabc2b442eaf1f690dabc14c426af0ee10eabc11040a01155782bc8655e1ba20b3088abc3e8c3caf0ed305254595e0ac21a57878283dc224af04010e2bc12c428af1c630c2bc408c0b611057850d87e5e0a36179782d586e5e14d61397824d8662a3b2f04010acbc6a1c332f175d08cbc6a5c3d2f05ab0b4bc286c21e51a97824d84a5e0ace1c978db68525e0a36189785358462a212f04010f8bc14f42e2f049b0d8bc2a6c262f0e9b0e8bc16ac2a2f0fab0c8bc29ac222f0a1b0f0bc2b6c2c2f0b3b0d0bc16ec242f046b0e0bc14ec282f1d270c0bc7034202f1dfd0ff3c56f42fcf0b030df3c380c27cf0b890ef3c14042bcf0ed10cf3c38c423cf04d905dc47b9e096216e7878586b9e1d9212e7888a8739e2c4e14e78b938639e13ba10e786ee87d9e22ce1767855486d9e15b613678e0a8759e0b56156782828659e160a1dc688b3c10043ccf053d0b33c3e2434cf0b890933c77f438cf0e030a33c280c30cf12a70833c14143f4f0b050bd3c2b64374f0f5909d3c69f43b4f1fb30ad3c16ac334f05bb08d3c286c3d4f0fab0b53c38c4354f0bab0b8e44a9e08021ca78cca8529e164a18a782808429e17761f27876884af22e4f1a870d93c4c1c264f05050cad4749e0a7a152782d48649e1d5211278d098789e1f121b468b13c12c4344f0f0b0913c3e14384f0ec90a13c4454304f10c70813c3aa43f8f05050be3c2c14378f0adb09e3c16ac3b8f049b0ae3c376c338f0a3b08e3c3aec3d8f05670b63c16c4358f05690963c3a2c398f04d10a63c3c64318f0ecb07dc4431e382a1f478cca8684a2e8f1751059e46d1e0ad6134785e48751e16d6154787e383cf2328f0b3d08a3c2d5c3c8f0b0f0eca4591e1dc61a47827085cf2248f0e970e23c115c288f0a170c23c3c5c208f040f0fc3c2e3c36011787850086e1e1562138787508761e0b420a108ac3c79a4330f1df30da54461e14021e87855885a1e09221c868d43c2714250f0fc509f14721e1402148785588621e0b22108785d887c1e0ab21ae28b83c3c54360f0e17025b44c1e240e1d0782d58541e14361907856d8441e17761e0787988581e15521a07856c82c92240f04b10e03c126c280f0ebb0c03c16c4200f04d10ffdc75a42ff7151d0dfdc496c27f70f590554477ee13f215fb884a867ee3da611fb8a14876023df7147b0b7dc286c35f70e1b097dc16ac39f70fab0a7dc3c1c31f70567087dc3a1c3ef70ee70bbdc75ec36f71c3d09bdc15441e991d7b8258855ee1e16197b87ce845ee08ba1e7b8745859ee0b621a7b8d58849ee08a21c7b87ea82b3228f704b10c3dc3cc420f70b310fddc11442da117bb85e386eee08ce15ba89ddc55b43b7713cd0addc41cc141519bb874b846ee172e1ebb822b85aee142e1abb828b84aee1e2e1cbb8207852ee099e18bb82db842ee171e1f3b8e9d85cee3b5a1b3b854f87d42267704ed0bea474ee1402153b859e864ee13ca113b86f283d523c7704850b1dc298c14951a3b829e848ee1e161c3b86e3850ee0ace199a8c1dc3ffc20770ba70fedc119c2fb705ab0dedc29ac27b7049b0eedc159c2bb705070cedc2b1c23b70b0d0ec547b6e280214da8b6dc3ffc35b70a07096dc3d1c20391cdb828987d3229b719d302454636e1d2e10db822b87d6e142e175b878b86d6e081e135b82678756e171e155b8e8d860c232b70b2508adc66543cb70bbb0b2dc752c08f51a5b85a98566a24b70f850f8d4716e1436145b82d58616e1e0e105b87c387e6e1e1a04ac8bcdc399c37371d9b09cdc2dac1e351d9b8e3184c8a2b3704d30ccdc3a2c233704b3079e47a6e1626169b87f087e7235370a77094dc786c1ced1c9b85588526e0916189b82158426e14120f448f8dc2c942e3719950d8dc11ec26371b090c894746e167a151b8511847aa32370493088dc288c32b91e1b850b8586e1c2e1a1b854787faa24370e970e0dc115c28370a170c0dc3c5c20370b8f0ff5c103c2fd704cf0df5c500427d70b3d0ef5c2a4c2bd705930cf5c2e0c23d70b2302de47bae1fc219bc8b75c169435d70a650975c2d9439d70f650a75c4e741c2118eb8200843ae1e161f6b8d3585dae3ad61b6b874584dae16a21bbc8eb5c10042ad70f0b0cb5c51ac22d70f9d0f35c29842cd71bbd0745469ae0962126b895583c2a38d71eab0258451ae0962186b8785841ae1f3a1fab822e85eae1d16) (ReplayFast.packedGroup 6 0x2e11850a8d846174a261184fc8e84616de2a118e938c8465fc2221187378f046227a2c1185478d0461c2e2411872b8e0461bae2811827b8c0461b9a201187e98ff860992125c97f0c12c46fc31c7f029e49f863b2e3be18bae8af86083e33e1857688f8626e63de182528b786174a35e184fc8978616de39e18c898a78633ee31e18f9783fba43c30bef1f70c41dc5dc312ff1b70ce3844dc31d971d70cbe8455c315771970c107c45c30b6f1e70c2fb459c30aed1a70c27e449c3118707f74e3865cc228e187f78c3861dda20e18efd8fd8616de2f61893f8dd860ade27618e6a8ed8616262b6187f08cd86091e236185478f586142e2d61870b8d58608ee256182bb8e586081e29618fda8c5861baa21618f048f98608aa0e0c9730c3c2c6cc305511330c5df474c3144d1530c2fb464c30f311130c3f7478c30a1b1630c16ac68c3049b1230c7bec70c309d31430c3a2c60c3162d1030c3e742edd3fa187b686bfa5f4319ff1bd0c7adc322527a1854283dc277430ff315d0c11f4081533a18ad18282a4743142d1ed0c7fdc5b430f471ad0c131c4b430a6b1cd0c16ac53430fab18d0c3bac434304871f50c159c5d430f9b1b50c3b9c4d430f0d1d50c14f455430f0b1950c96044543174b1e50c2acc594305b31a50c3a2c49430f3d1c50c287451430b050cd84c286096220a1829e8fc861ffe2f219ee08dc865b82272187f98ec8609a62b2185a98cc864582232187628f48657822d2182d58d48615d62521850d8e4861736292187a38c4861c4e212192c08f88613862e218d358d8861406262182818e8861fba2a2192108c8860b6222218fc88f08615362c2185e58d0861f5604169210c100470430ad11410c16b4604305311010c291c7f83044117e0c29ac6f8304a113e0c3d6c778304c102044af060a7a33c186e388f0628ee2f009ee0c102c5b830ba71ae0c3e9c4b830a671ce0c399c538305ab18e0c3eac43830e6b1f60c2dac5d830f071b60c3e6c4d8309eb1d60c3c6c55830f0d1960c96042e9522c182008f3060a7a2cc187858d3067c8224c1824d8e306153628c1874d8c3060b3620c182d58fd061f562f4185358dd0616d6274185758ed0614362b4185cd8cd0609f6234182238f506090e2d4182738d5064b02254187868e5061d1629418d358c506156621419e4083cb27c8304011720c12c46c83053d1320c3c2c74833e811520c3a2c648305671120c2d9c78830f671620c16ac68830fab1220c29ac70830aeb1420c286c60830b9b1020c13ec7f03044717c0c121c6f030f0d13c0c9604770305b115c0c69ac67030ad111c0c512c7b0304ad16c0c380c6b0305c1074a496060802398187c88a6060a6231818e0e88606158204a09f40c10045d03053d1b40c2acc4d030f9d1d40cb204550305ab1940c3dec45032f011e40c17046c012c8182008d20609622481850d8e2061736288193808c206088220818e0e8fc063eba05309780c3c1c6e030f0d0f2049c0608023b0182588ac0615d63301850d88c0617763d0187a38b406174e35018250894061fba390187f98a40615823101870e884060a623e0182d88b8061db2120c9b00c140c1d292601829e8e8061e162a0185598c8060b66220187458f0061ca60f3c9600c437c68030dc71200c2f1c70030fc71400c16ac60030a6b1000c2dac3fff0a1b0bffc3a6c37ff056b0b3f44ffe09161dff82c5857fe297a12348cffc286c23ff1fb7028d47bfe0a7a16ff8d2d83c2a35ff1bcb0d3f44bfe156e1cff8aea864c229ff051b0b3f463fe2eea0554887fc3c2c3eff0e3d0bbfc4a4414791b7f826784dfe1d9e1d7f850b855fe0a2e197f8247845fe1c1e1e7f8ba38404a2cff056d0a1b469fe20e611be893fc3e143dcd1c7f8702851fe363a187f8744841fe32b61fbf879e85efe15521bbf822284efe16721dbf884b856fe08fa19bf8925816c2237f053d0f5fc3c2c2d7f1bed0d5fc6f2c257f040b0e5fc282c297f04d30c5fc2d4c217f0f3d0f9fc12cc2e7f16ed074546cfe0a7a133f87d9874fe2aae153f86e8864fe1fe6113f850d878fe09a6163f82d5868fe1e7a123f8783870fe1f0e143f8281860fe1e1a1450881fc14f43fbf0ad30befc154437bf0ff309efc3cc43bbf0bb30aefc3ecc33bf0a1b08efc386c3dbf16030b6fc16ac35bf0fab096fc29f439bf0f070a6fc3a1c31bf1c3d02664437e0a7a1f5f878585d7e2f361b5f850584d7e08161d5f82d98557e1566195f879e8457e1ca61e5f87458597e0ace1a5f87b38497e09ce1c5f82d58517e14d6185f85b58417e14361f9f8235870da2f3f0ee30c9e46e7e0962139f88998767e08ba159f850d8667e1c36119f82d587a7e1f56169f824d86a7e1f36129f82d88727e08a216568a4fc14f4313f0be5084fc11f40a991f1f88b68690a2e3f04010d8fc12c4263f053d0e8fc3c2c2a3f0fff0c8fc3a2c223f0ab30f0fc3fcc2c3f0f530d0fc270c243f0a950e0fc280c283f05ad0c0fc27d4203f187d0ff7c2f042fdf0af10df7c39141bc113ef8271877be32ea0f128af7c2acc1d1519ef827685bc223df0b5307f947bbe1e1616ef850586bbe081612ef82a9871d239df0ad10a77c718c31df045d0877c286c3edf1891025645dbe09621b6f878584dbe1d621d6f8228855be083a196f8798845be1fba1e6f828d859be16ba1a6f86e5849be14d61c6f823d851be0a0a0b248c37c14f420df0f0b0fd7c3aac2f5f046b0dd7c15ac275f05ab0ed7c29ac2b5f0b6b0cd7c2e9c235f0f670f57c3f1c2d5f10730d57c282c255f040b0e57c3d4c295f05530ccd462be1ea60f3c8857c11443f951f2f850a85cbe0b2a1b2f8f4781552265f1c4f0e97c44242a5f05950c97c593c225f05150f17c38542c5f05590917468be16da0fee8917c2804385f0ab10a17c2cf4305f1dd30817c4dcc3f9f17d50be7c123c379f0a8f09e7c12943b9f0ba50ae7c3fe4339f09f908e7c2fe43d9f0a170b67c385c359f05570967c2f5c399f040f0a67c143c319f0e570867c375c3e9f05bd0ba7c1324369f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe691674c123c69d30a891274c285c71d309d71474c103c61d33b691074c15bc7ed3117517b4c3f846ed31e9b13b4c3a940a213b69850c8ada609d233699ab488da61cde3d698c618b5a608ca16469ab4c10044ad304b11cb4c166452d32fa918b4c130442d30ac11f34c81a45cd3052b1b34c27144cd30a251d34c6f4454d305311934c2d9c44d304e71e34c114458d30fab1a34c2dac48d31a6b1c34c2d6c50d3059b1834cbe440b6120698ffb8fea679521c0e97d4c10046f5304b113d4c140477530f8115d4c110467533aa911d4c11747b530f9d16d4c7ec46b531ac912d4c51ac7353052b14d4c703c63530f4710d4c131c7d5305ab1754c3eac6d53049b1354c3e6c42613aa98a7b8aaa6615232a98ffb88aa6147a3ca985358b2a6138e34a9829d892a6097638a985b58a2a614f62d709854c12c441530a251f94c6f445e5305311b94c159c4e530ad11d94c16ac565305b11994c2e6c215d23298f07845d27a5304011694c1304739135298200894a60962392987c08a4a6088231298520884a6215e3e2982d88b8a615a236298298898a6084a3a2986e283ba254530f1507aa4c8a60802222982588f0a609822c2984f08d0a60a02242982d88e0a61f0210ae9414c1004605304c11014c37847f93050117e4c2b446f930441029849f260ab23bc987f78af261dda33c99f8482fba479304411ee4c39045b930b351ae4c2b344b93057d0b084e726080229c9829e8c7260b822f7090e4c3f347d930aed1764c13bc759136c98720828d24d932971059f4eb264fe22ac982ac8cb26175e22c987778f3265e122cc9873c8d3260aca24c982528e326174a28c987888c32645e220c987b78fd266c922f49850f8dd266692274985f78ed26265e2b498f9789c4266932e4911a4c2f3c7a93294916a4c3bfc6a930aff12a4c13fc72930b6d0afb4a526265e3149824f885260a3e3e498afb83fba5c931f2f05f74d92617aa2649824f8e926143e2a4999c48c9260b2a224993c88f126162a2c4985008d1261562244998248e1261d42284982d085a7260930a011024c2ac47f13048b17c4c5ad46f130bd313c4c124477130a9115c4c16446d21338985e788e261fde3d8985f68b6260a3e358998448962616da398982a88a626289a31898da6886261e623e8987ee8ba2614363689870d89a260b563a8987d58aa261e0e328987cd88a261d0e3c8989588b2261e9a348985a68922613a63889821a8a2266a22162c9844c2db441131b4d0abb4fc262ce617d09784c4dcc4e1137098567876024e130f111d84c127c56130a1f1984c280446130ab11e84c3de45a1304911a84c2a444a1305911c84c2f3c52130f6f1884c147c42130bef1f04cd8245c1305210d694d8263da626098e438e826345e2a0987f78c8260b2a22098a268f02617da2c098da68d0261fba240982ce8e0261f5a2809857b8c0261dee2009850b8ffc61c2e2ff182478dfc6159e1f5093f8cb7c477e326f115f8c11bc67e3053f11f8c2f7c7be3043f1af84b7c64de2059e9af8c377c4be30a3f1cf8cdbc455e129f185438c7c61d0e21f182d58fbc61f562ef182638683a6de30fcf1378c3fe475e30e591d284abc679e232f19528829ba45e305210bea4f3c61d322cf187328d3c608b224f1872c8e3c62e1e28f184ef8c3c668e220f18290876c27ee30f671f384bdc61582377184fa89dc60b5a3b718781864b256e305ab19b8c29ac46e30f471eb8c3a6c27152d7187028d5c616f2257182a88e5c6336e0b2494b8c3f842a1d31718bc3885c631b60b2e9f38c6f443fed2e7187458d9c6150a11569338c11ac74e3140b0dfb4a9c61d16327188ab83cf244e30fff1e38c156458e30a59071f4d1c650e20e9e9238c79a470e318410e724a1c61ffe307189f2881c65f620f1e9fd8c3d243bed2fb185008dec6167a27b185558eec646622bb187848cec6091223b187cf8f6c616be2db187af8d6c615be25b1855e8e6c6173e29b1872c8c6c61ff221b187d48fac61eae2eb1826b8dac615ae26b1870b8eac60a2e2ab1858b8cac61e1e22b187478f2c61e9e2cb182c98d2c6261e24b182458e2c614be28b184f18c2c61c9620b185858fcc61cda2f3185768dcc61dda273182af8ecc61cbe2b3185bc8ccc62e6e2d309198c27bc7a630b1f12984b4c63e6635318a268a1424a630a9f1c98c2de47c612931855085e1a62631875023c484c6215e05b09f18c387c5c630a011b18c2ac44c6304911d18c1644546304711918c2ec444630a6f1e18c396458630ff91a18cc0c448630fef1c18c68bc50631b4d10184c0c61dda1ae29018c51347fa33bd117e8c107c6fa30aa113e8c2bb435a53bd182008af46096233d1829e88f461e163dd187ff8b7463e6635d18e0789746246639d188998a74650a231d1850d887461c363ed1828d8bb460b5636d187d589b4614d63ad1824d8ab460ab632d187c388b461b8e3cd182b38b346084e34d1823d893460a0e38d185868a346173a30d187ee883461fda3f51820e8bd461d16375182d889d4615a23b518a558ad4625963351859288d46291a3d5185ba8b5460aea355182808954630fa395182568a54608e6315182c6885461d1a3e51879e8b9461c9236518f1e8994615d21e7c9d28c2a8435a52a5185508c9461ff21ad29128c28dc78a30e371628c285c68a30e171228c123c70a30acf0a6d4a14617da30518dcf83f7240a30fff1fc8c15641d5d2f9185e8810226f230461070849e4633de3b9188478ae461cca12fe99c8c122c472338911ec8c39b45b2311091ac8c68bc4b23132f1cc8c4bfc5323059518c8c67bc43230b151f48c5ad45d230bd31b48cf2444d230a171d48c3ddc5523048f1948c273445230b4b02c94f246167a2c91857b8d246081e24918ce0811b271231bcb1448c5474612316ed1048c87847e230bd51788c9f846e2321111388c3fbc762305511588c3cc46623051b1188c29ac7a2305071688c3ffc2fd93511828285f2a4a230b3d1c88c2b54522304d51888c38543811211187768f84635c6) (ReplayFast.packedGroup 6 0x31658b7688596178a3e6582b78b9961cde3665850d899961c363a6589238a9960b56326587d58899609363c6587838b1961f0e346587cd891961e1a386593d28a19608ba30658f85881960b623fa587f08be961f2237a59bc883dc24f4b0f0b1dd2c42dc574b35a519d2c2ab4474b04951ed2c29cc5b4b1e911b524d6962e6e25a587ee8e6961e8e29a585638c6960b5621a585358fa961d562ea5824d853fa6d4b0fef1352c2fbc754b0a150c7f4aa960a4232a5933c88a9609de3ca585008b296156234a58248892960b2238a587778a2960a3e30a5824f8829617623f25820f8bc962212372582ac89c967df23b2587f78ac967b8a3325820088c9609623d2587ff8b4961cea352585bc89496161a392585038a4961c0e3125828388496160e3e2582d58b8961f5636258535898961cd63a2587558a8960936322582ad888960ace3c2587438b0960a36342587638909637a238259be28a0961fba3025820e8809676f23fc582d88bf1609823fc89be2c12c44f8b045d1de2c2b74578b05b119e2cc214478b045102984f71609622dc587858d7160a1a25c585f68e7163d5a29c593028c716095221c587fc8fb161cd22ec59d828db164f0a26c582d58eb1609362ac582b38cb1637a222c585bc8f316448a2cc5822e8d3161f3a24c582d88e3161d1628c582288c316171620c596a28fd161cde2f4598cc8dd161f362745822d8ed161f562b4585358cd161c36234582c38f516610a053096a2c2cf46a8b1b7f12a2c404c728b054914a2c2d24628b048f10a2c2a3c7c8b0e8f1722c285c6c8b0e171322c145c748b040f1522c113c648b0b4f0ebb489161fba3c4582638b116158e344587d58911614d6384587cd8a1161dd63045828d8811609623f8592c08be160b62378585688a2124f0b04011dc2c12c4570b0aeb19c2c286c470b0b9b1ec2c2a1c5b0b0f471ac2c92144b0b0fdd1cc2c2714530b0a2518c2c3894430b1bd11f42c96045d0b0b671b42c139c4d0b0fab1d42c2dac550b0b5b1942c166c450b05b11e42c2b44590b04091a42c130456f1248598428e21616f2288582a8814c2610b04011042c2b047e0b04311782c38b46e0b05011382c390416993b0587858ac161d563305823588c160b563d0585358b416150e350587a38941615ce3905874d8a4161ece31058de8884161fba3e0587ce8b8163af6360584e983a2a4c0b04b11d02c29bc540b17e31902c3de4440b0b211e02c3aac580b0bab1a02c11ac480b05ab1c02c3eac500b0a6b1802c286c400b0b9b1ffcc2a1c5ff30f471bfcc3fac4ff30b5b1dfcc3a6c57f30f6719fcc6f4447f30fdd1efcc11745bf31e0b1afcc16c44bf334f91cfcc114453f3043518fcc14c443f30e2d05a64fbe61dda2ef998188dbe60aca26f9897f8ebe633762af98f048cbe609aa22f982888f3e6081e2cf987fa8583a69f304b1127cc3c2c71f31bd1147ccede461f30fdd107cc11747ef30f9d17bcc16c46ef30e8b13bcc11444f413b79973c812c256f30f4719bcc3f7446f30fc51ebcc28945af319951abcc5da452f1257985ab8e5e62baa117694bcc100462f30aeb10bcc286c7cf337c902504b9e6083a36798fae84b2a4cf30eef1d3cc127c54f32119193ccac6444f30b6d1e3cc2fb458f305591a3cc147c48f31eb71c3cc67fc50f31769183cc29bc40f30ff91fdcc107c5f730ab11bdcc122c4f733d591ddccc6e457733fd919dccc764477335b91edcc10145b730a0513644d6e60ade25b987378e6e639aa29b98f5688ca26373040110dcc12c47d732599175cc703c6d731ff7135cc3d1c757304c7155ccc4e465730a6b115cc16ac79730fab165cc291c6973049b125cc376c71730f9b145cc2f6c61730ee7105cc2da47e733199179ccd4a46e7305b1139cc14047673045d159cc2b44667304c1119cc17047a731c6b169cc12b46a730ac5129cc5b0c72730531149cc3e343c7531398200884e609623e3987a38b8e6098e363982d5898e61f563a39824d8a8e615f6323987cd888e613f63c3984ea8b0e6633234399b4c890e60b62383982808a0e608ba30398568880e6098221989fecc10045fb3052b1becc28944fb31bd11decc159c57b305ab19ecc3bec47b30a871eecc3d1c5bb304a71aecc2f744bb33f191cecc69ac53b33fe902804c766080221d982588fb663fee2ed98a168db6614d626d987a38eb66098e2ad982c38cb660b5622d987d58f36609362cd986ed8d366147624d984fd8e366154e28d982b48c3667e3220d982808fd6609822f5985608dd661d82275999ac8ed660a622b5982288e66266b3042511acc2b1416313d5982008b5661e16355985ce895662166395994f88a566206e31598a7b885661e8e3e5982638b9660b56365987d5899661bb63a5987fd8a9661f0e32598753889660ace3c5987cd8b16617b6345984fd89166154e385987738a1667b3230599f8c881660a023f9982608be660b823799856089e6673923b9984fa8ae6624d2339990cc88e6617c62e709eccc10045b333a991acccc8a44531259985128f862733305b114ccc11744331319982b0842ba433304b11f4cc16c45d330a450e354da660802269987c08db2275330b69154ccf4a465333529028048a6608023c9982588b2660b3234999238892661f02389982b08a2660a02309982d888266148a1a8c9f8cc10045e33053d1b8cc3c2c4e330fff1d8cc3e0447912b1982778cc660a3e231988848f4663d6e2d198bb48d4660ab22519988c8e46635a62919877683fba62330ff905374846609de3de89f0cc10045c330e2b1b0cc14ac4c3309c51d0cc3f1454331bd1190cc159c44330b671e0cc16ac58330fab1a0cc3d1c48330b5b1c0ccbfa450330edd180cc69ac403318eb1ff4c1144236d2fe982008dfa617ba27e98fd88efa615a22be982048cfa60a6223e982608755a7bd327c916f4c15646bd3051f12f4c2db473d3267114f4c5f8c63d30ff910f4cc5c47dd3051f1774c2fbc6dd3041f1374c67dc75d326711574c636c65d3130f1174c774c79d3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35ad8263896b614d639ad82d58a6b61f5631ad8523886b6164e3ead85f58bab6093636ad857d89ab61ff63aad86f58aab613f632ad877388ab6595a3cad857c8c8b2595b0bed1a56c2be4495b17b31c56c90b4515b232d1856c2e74415b171f1f96c154c5e5b21b51b96c78ec4e5b04c51d96c2a14565b31d91996ca0a442a9232d82008f4b609622d2d84ea8d4b66372252d9b4c8e4b60a02292d82e08c4b61582212d82988f8b608a22e2d82d88d8b616c2262d822e8e8b6146a2a2d85c6812b2645b23a10b3f488b614de3c2d85e78b0b61e22342d923a8df32485b0bed1c16cd0d4505b2435071e4c0b66eaa0e9e9016c2cac6f993fcd87ff8bf3673aa04de9be6c3db44f9b0fff1de6cb834579b0f1f19e6c1564479b0b1f1ee6c27bc6b992dcd8fd683c2a6b9b0a0112e6c2cf4739b0def14e6cd234639b2f4d10e6c3c247d9b04891766c12046d9b0abd1366c157c759b0b9f1566c2a8c659b0aa11166c11a4799b0f571666c3b5c699b0e171266c3c5c719b04b71466c3edc619b1db11066c13b47e9b0f150e5e4bd361402374d855889d36167a3b4d82388ad3614e2334d854f88d361e023d4d85d88b536083e354d8537895360b2a394d85518a5361542314d8f568853626763e4d90c68b936689a364d850b89936156e3a4d82478a9361eaa324d84fe889361ffa3c4d82c98b13616ca0e689a26c2cf4489b048b1c26c1374509b040f1826c133c409b14011fc6c7d445f1b19311bc6c74d44f1b0a8f1dc6c3d54571b058b19c6c385c471b09fd1ec6c2ff45b1b0ffd1ac6c3fdc4b1b09cf1cc6c39a4531b049d18c6c2e940995218d9e468fa36142e2e8d82078da36099e268d8a008ea363ea22a8d8c988ca36151e228d8b8383d52791b0f371646c2adc5451348d827c892361612388d8d7f8a2362ed2308d87558823608d63f0d82b58bc360b56370d853589c3616d63b0d85d38ac361ece330d87e388c3620e631d49e86c3c2c5a1b0e9b1a86c166c4a1b0a6b1c86c2dac521b29d51886c5eec421b3cd51f06c139c37592e0d85008d8361562260d87ff8e83615022a0d87408c8361d42220d82d08f0361f422c0d87388d0360ae2240d85578e0361d5e280d82d78c0361602200d82578ffd640a22ff582978dfd62dd627f585848efd615f22bf59fba8cfd609da23f587978f7d617da2df5937a8d7d6142225f5874b8e7d608ae29f5850b8c7d61e2e21f582078fbd6099e2ef585c78dbd622021d80937ac148475eb0e55157ac295465eb144d117ac3f7479eb059d167ac283469eb0577127ac2ddc71eb0a17147ac385c61eb048f107ac283c6e113f759dba8bdd60a423775855089dd67f42042e9dbac2cf456eb0a1119bac3a5c46eb05971ebac2e5c5aeb04571abac285c4aeb0e171cbac145c52eb0f1718bac103c42eb04b71f3ac16dc5ceb0b8f1b3ac44044ceb0ad51d3ac164c54eb15c9193ac27f41e292275859e8f1d61cd22c7585348d1d61e921274923ac13e440e9387582058a1d64c020a0a983acee840a792075949a8fed636c2253497dac14f46f6b0a8713dac3d1c776b0ba715dacaad41fb933b585e388ed6380234b49edac159c5b6b04e71adac16ac4b6b0b6b1cdac3d1c536b059b18dac6d84285921b5829e8fad61e162eb587f98dad6141626b587018ead615662a70955ac3fcc656b0a0b115ac380c796b0a2d165ac527c1e7934b58258892d61e1638b586e38a2d6178e30b582d5882d614d63f3587a38bcd6174e373587b389cd61fba3b35822e8acd61f3a333582d888cd61d163d3585428b4d60aa635359c1a83fca4a6b1e8b1c9ac41cc7da92935874d8c4d60b36213585358f8d616d62e3585e38d8d62f76263594ea8e8d609ce2600951ac2cf4646b1e11111acfec41cd13c3587428b0d614660e389a1ac2fb43e3d2435897a82b1a706b0fed141ac1004606b053d101ac39ec7fab0a8717eac3d1c6fab0ae713eac703c77ab0fdd15eac292c67ab0a2d11eac15347bab0f4d16eac15046bab0b7d12eac3f541fc939d59c6a83b7a53ab0bc7196a4c756141621d58f7f8102a7dab156d176ac4eec6dab142d136ac102c75ab0f47156ac55844c0132d5823388b5620e6040a9e6ac14f459ab0bc71a6ac62bc2f7524d5887f8102a71ab0df3186a4a3562ed2167e986ac3ebc41ab0b091baa4fd560aa22f5585bc83cc26eab0aab13aac27bc76ab0b1f15aac37bc66ab0f2311aac387c7aab0a9f16aac87246aab0f1112aac2f3c72ab0a1f14aac3dbc62ab0baf1b2a4855609623e5582d88b95615a21c6a9b2acaa944cab11091d2ac879454ab0a8d192ac13bc44ab049f1e2ac147c58ab0eef1a2ac107c48ab17371c2acf25450ab0559182ac29bc40ab0ff91fcac2a845f2b0b791bcac3c2c4f2b0fff1dcac5134572b1f3319cac44cc472b1c0f1ecac286c5b2b051b1acac16ac4b2b0a6b1ccac159c532b050718cac39d4432b1ead1f4ac2c345d2b0e691b4ac2fb44d2b28511d4acd694552b0e6f194ac3e74452b1d0b16a24f2561ef22c958d418d256289a24958f998e256226628958e078c25614362095870d8fc560a362f1582d58dc561f56271585358ec5609362b1582ad8cc5609b6231586e38f4560ace2d1587f38d4561bd6251587438e4561dce291582838c4560802211582588f8560a7a2e1587858d8561ffe26159cf28e856161a2a1585ce8c8561fba22159dbc8f0561fda2c15820e8d0560aea241585ba8e0561d16281582d88c0560a8a20158adb8ff9608e62fe58e778df9613c227e587708ef9614e62be5879e8cf961d1a23e582808f79614522de582248d7963cfa25e58c3b83d8273cb0f0b14f2c2fb463cb3e051ad248796083e3ee5824f8bb960a3e36e5850089b9609623ae585588ab96092232e5854888b960b223ce587d88b39608e234e58777893961e0238e585d88a3961fde30e58b9b883960ab23f6587768bd9660623765952889d961cf23b6582b28ad9613f2336585fc88d9614de3d6585b78b5966722356585cc895961f32396586e88a5962aae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x332387f788c8e605a3d2386f98b48e5386352385ea8948e7ffa39239f118a48e15f231239af68848e711a0a6e9f11c5dd45c470af91b11c14f44c470b3d1d11c3ffc54470def1911c285444471fd11e11c3d545847041f1a11c125448470e751c11cdb7450470b951811c2c34404705bd1fe1c281c5f8705071be1c2ef44f8705ab1de1c29ac57870f0719e1c371c478705671ee1c119c5b870f0d1ae1c3cf44b8724ed1ce1c16cc23dd29c385f78c70e16f221c3859e8fb0e1be62ec397368db0e7d0626c387e68eb0e1bde2ac397418cb0e14de22c385518f30e3d5a2cc398c18d30e1cd224c385348e30e710628c385b78c30e165220c391218fd0e1eca2f4387528dd0e72862743850b8ed0e14ae2b4387eb8cd0e091e234382c98f50e20262d438ca38d50e1bfa25439e1a82b2272870f0b14a1c28dc62870a4f10a1c29e47c870f331721c27cc6c8730a11321c2b2c74871bed1521c5bb4648711ef07454890e167a3c4395c18b10e142e344382078910e099e384382de8a10e292a30438fa88810e1bfa3f8385478be0e24363783870b89e0e16223b83854b82b825707049719c1c3a5c4707048f1ec1c2c445b070ae11ac1c2fa44b070b491cc1c404c530704ab0d154c60e1df221839c4182dba7d07050d14364ba0e526a36839a4189a0e20e63a8386e38aa0e1f8e328382d588a0e16d63c83850d8b20e0ad628d49a41cbc0c4907176916004e20e1f66288398508c20e580220838df68fc0e37961b3e9781c3aac6e07046b1381c15ac760705ab1581c29ac66070b6b1181c2e9c7a070f671681c3f1c70e93503829e8940e1ffe3903879e8a40e2a1a09c29881c14f442070f0b1f01cc1d45c070f531b01c29f44c070fbd1d01c2acc5407054d1901c28b444070fdd1e01c3d1c580704c71a01c16ac48070fab1c01c159c50070ee71801c3a2c4007048505254fff615f22ffd86f78dff65dfa27fd85378eff6523a2bfd950e8cff62ed223fd87f78f7f6267a2dfd82ac8d7f6142a25fd88398e7f655fa29fd96008c7f6220221fd820f8fbf64dfa040e977ec39646dfb0aa3157e49bf6142e3afd8276840d255fb0a01197ec2cf445fb237d1e7ec2b9459fb09e51a7ec379449fb045f1c7ec12fc51fb0bbf187ec3efc41fb2f7d1fbeca1b40b7d2f7d875f8ddf61eaa277d855b8edf667da05b695bec5e1c66fb16eb08d948df614023d7d85588b5f61e22357d8248895f61522397d87488a5f60b22317d8238885f614e23e7d85d78b9f61dde367d850f899f67f7a3a7d82548a9f6523a327d9e3e889f650da0bee9e3ec5dd458fb0def1a3eca87448fb0fef1c3ec7f4450fb17e3183ec107c40fb1057178e4fef614de2fbd86f78def6723a27bd85ea8eef62eea2bbd82008cef61e1623bd966e8f6f6151a2dbd8cfb8d6f659da25bd92ee8e6f6083e29bd89588c6f67e7a21bd82b28faf61df22ebd8c618daf616de26bd87378eaf67eaa2abd85698caf60aa222bd90f68f2f61c0a2cbd980e8d2f60a6224bd87208e2f60b5628bd82688c2f634c220bd854584d427e7b053d179ec2cf46e7b0e75139ecefb4767b36dd159ec1654667b183b119ec29a47a7b0f55169ec38546a7b05bd129ec100c727b0a43149ec2ca4627b0543109ec2dbc7c7b2fdd171ec42446c7b0a17131ec2bdc747b0a6d151ec1674647b0a3d111ec5b6c787b04c7161ec16ac687b0fab121ec371c707b0567141ec3a1c607b0f3d101ec7bbc7fbb276d183a4bf760b4a37dd853289f761eca3bdd8a008af76273a33dd858888f76099e3ddd85da8b776142e35dd82478646a4bbb04dd1ceec3f3453bb36dd18eec944443bb09ed1f6ec27dc5dbb33ed06fb4db76081e26dd87078eb76142e2add828b8cb76091e22dd87678f37628021dd2966ec3fbc69bb0a15126ec7f4471bb0f55146ec107c61bb0495106ecfdc47ebb0a6b17aec14ec6ebb04bb13aec121c76bb0a4715aec119c66bb0f0d11aecc3b47abb0b5916aec2dbc6abb0ef912aeccc7472bb0e6f14aecc27462bb056f10aec16647cbb329d172ecefb46cbb0b95132ec39a474bb0a89152ec9a7464bb05ab112ec2eec78bb0f47162ec5b6c68bb0e3d122ec3e7470bb045d142ec37b460bb1ac9102ec2c947f3b0b8517cecd6746f3b0a6513cec3d94773b0f2b15cec4e74673b051111cec6cac7b3b0df516cec6a6c1f69359d8ee98967644a2399d85478a67614f2319d870b886761e663e9d827b8ba761fe6369d852982f324d3b05671d4ec93b4553b048511364ca76173a229d851e8f276095a2c9d87a38d27615a2249d82d58e2763146289d857d83b52613b0b45104ec38a47e3b31310f084bc762cfe371d8e3189c7609363b1d8a7b8ac7635e210d4998ec3b8c463b04e11e8ec486c5a3b1a9b1a8ec11d44a3b0df505084e4767f5a0bee948ec3aac623b046b108ec15ac7c3b05ab170ec29ac6c3b0b6b130ec3d1c743b0ba7120e4a87630de321d9e868887633ee3c1d8bb487632583b0bd51a0ec2ebc50d9241d87b38e0761f8e281d88398ddb2603b0a1b100ec2cec7fdb0ba717f6c14c46fdb0fd913f6c12e41fe53bed85ab8afb623aa130e99f6c285c47db05171ef6c133c5bdb0e8f0f6d4d7b615460dee92f6c16f473db0ac914f6c290c63db0ee30249487b608023eed8dfb8bbb633ee36ed82a889bb67eaa3aed88db8140255db0b3d1976c2d8c45db0ffd07da4f3b61426040c9676c3c1c69db2b710243493b61e1638ed87458a3b615661e409876cfdc441db0dd11fb6c29ac5edb0a470a284ddb649aa0a0a93b6cadb476db0fb309584adb60a7a336d878588db660ea3d6d87a98b5b614fa356d8759895b62882054c9cb6c28bc52db0aef18b6c117c42db0f3f1f36c15fc40592e6d87888d9b6179e266d85d78e9b61ede2a6d850f8c9b6093e202c9136c3c2c78db0dd91636c2f6468db0f911236c2d4c70db15ef0ba54a1b6445a306d8254881b61e223fad85e78beb62ada37ad89e689eb63d6e3bad8cff8aeb66f9a33ad8a1688eb67b6a3dad9fb88b6b61e8e) (ReplayFast.packedGroup 6 0x342b85e7890ae1dde382b98058a0ae09de302b87d7880ae1ffe3fcb878f8bf2e163e37cb913889f2e52963bcb85ea8af2e0a1a33cb901688f2e17da3dcb99da8b72e15a635cb829e8972e1e1639cb97da8a72e0b5631cb824d8872e15f63ecb82b38bb2e13aa36cb96a589b2e1f563acb86f58ab2e13f632cb874388b2e1dce3ccb8ebd8b32e1fba34cb85638932e14d638cb82338a32e141630cb87f98832e15663f4b9e258bd2e1d16374b853e89d2e1f7a3b4b98818ad2e3562334b856688d2e0a6a3d4b872882d825a9704c71aa5c3e9c4a970a0b1ca5c812c1fe5294b914582fba62970eef10a5c892c7c970bcf1725cb0746c9722711325c3ebc74970fff1525c3c7c64970b1f13454892e179e300a9e25c14f458970f471a25c2b1c489705ab1c25c29ac50970dc71825c119c6741204b829e8fe2e1e162f8b87018de2e1566278b9a818ee2e1d162b8b853e8ce2e1f7a238b82588f62e1fda2d8b87ee8d62e08ba258b85168e62e0b62298b82a68c62e3562218b82c38fa2e14d609e69745c12fc6d17328b02df49a2e15623a8b82388aa2e17de328b85d788a2e1dde3c8b84f78b22e15f2348b97318922e151a388b93058a22e0a42308b829e8822e64163f0b82548bc2e3c86370b898189c2e7a163b0b87018ac2e17e6330b9a8188c2e1cfa2d0a9e85c2b4c1fe52d0b9faa8d42e0aa2250b881f8e42e1436290b870d8c42e0b56210b87d58f82e1c762e0b879d8d82e16b204389305c37bc7417220b1505c2a8c6417300b05374882e14023c0b85588b02e5016340b87508902e0b42380b82b88adf2501735f310914c02e30de200b9e868ffce2ed22ff389818dfce3b1a27f3850d8efce0b562bf386e38cfce0ace23f388398f7ce5b9a2df38b818580a6be70a0112f9c2ac473e704dd14f9c124463e70a9110f9c3a447de705911779c29c46de70f011379c2ec475e717751579cea8c65e736dd1179cbccc79e70b651679c129469e70ba51279c37e471e70ef91479c2dbc61e70ad31079c15447ee72d7317b9c2d8c6ee70e1513b9c164c76e70ad515b9c3d5466e70e8f11b9c145c7ae70df708de4b5ce167a3573826e895ce0b7a397382018a5ce476631738737885ce1dc63e73889e8b9ce091e36738547899ce1d1e3a73850b8a9ce1c2e3273828b889ce0aee3c7382878b1ce1bae347386fb891ce4a22387385098a1ce172a307390d9881ce13da3fb387aa8bece1e6a37b382da89ece6cc63bb3820c8aece175a33b385d483d0a4767053d1ed9c38145b67301d1ad9c16ac4b670f071cd9c371c5367056718d9c8d8c1e7921b382458face09ba2eb392888dace3ba626b385098eace091e2ab385478cace1d1e22b3850b8f2ce1c2e2cb3828b8d2ce099e24b386e78e2ce089e28b386fb8c2ce0a6620b384f68fcce27de10889799c2cf46e6704dd1399c29a476670e691599c2a24666726531199c89d47a672a351699c3d246a6705bd1299c2d0c72670a431499c150c62670f551099c13547c6725531719cff4c6c67048f1319c3a3c74670b8f1519cb74c64670a171119c145c78670f171619c2ad468670af71219c37dc706704571419c2844606709ed1019c2fd414d93fd382498bf4e1d2637d3853289f4e28023bd382678af4e142e33d387eb88f4e1f1e3dd38816838e25ba7048f1ae9c2a3c4ba70e8f1ce9c163c53a70b8f18e9c285c43a70e171f69c145c5da70b171b69c3c5c4da705371d69c15dc55a70af71969c133c45a704371e69c39dc59a7044f1a69c37dc49a70b371c69c115c51a714011869c9d4c41a70a751fa9c40b45ea70e391ba9c119416212753826e8ed4e13da2b5385368cd4e3936235389ff8f54e1c1a2d5387428d54e082204e492a9c3ad472a7049314a9c2a3c62a70e1710a9c10dc7ca70ff71729c7af46ca7122b071c4994e167a3a5385698a94e762632539ac98894e0b7a3c5385a18b14e0a52345385218914e1eaa3853875a8a14e0b6a305382498814e091e3f9385478be4e142e3793870b89e4e13ae3b93872b8ae4e1bae339387fb88e4e09d23d9385648b64e24560fe89ac9c13744b270bbd1cc9c2d8c53270b4918c9c39bc43270e051f49cf24c5d270e171b49c2a3c4d2705931d49c7fac552704ab1949c285c45270bf7054e4f24e09ba2c9387fb8d24e153a249385c58e24e0aa22893851c8c24e16762093879d8fc4e0b562f1387d58dc4e3476271387d383fca762704dd1589c8b8c662726131189c285c7a2709f71689c123c6a2710911289c12ac722725111489c27b4622705951089c3d547c270e151709c12d46c2714bd02494984e167a3a13826e8a84e13ae321382678884e1b9e3c138a008b04e3166341392888904e151e381387478a04e1c2e3013828b8804e1cae3fe386eb8bf8e1bee37e399f189f8e0b7a3be387fe8af8e237a0f5499f1c2cf447c7048b1ef1c13745bc704bd1af1c2d0c4bc705291cf1c150c53c70ac918f1c3d5443c704e91f71c3b8c5dc70ab51b71c3fa44dc719691d71c3c9455c7058b1971c736c13d922e39bb18f38e142e2ce382678d38e280224e38b418e38e151e28e3870b8c38e1cae20e3873b8fd8e55da2f63933182b226ec70b3d13b1c295c76c70a7715b1c123c66c72aed12f648d8e14923d63851c8b58e1e763563855d8958e1f56396385b58a58e1f4e316385c38858e14163e6393b683fca5cc70e1f16314d98e172a3cec9331c138474c7179f1531c542c64c70e771131c3d9478c70e170a9e4b18e711a346398318918e1bde386385378a18e154222a29831c280440c70ab11fd1c3a845f4705a11bd1c3e844f47042f1dd1c3cbc5747052f19d1c285447470aa31ed1c9a8c5b470b631ad1c138c4b470b3d1cd1cdb74534714bd18d1c16f443470b951f51c38345d4705771b51c802416ed26a38d4d811d275470b571551c47544af132a387b788a8e163e3ca385008b28e156234a387ff8928e0b0238a385c08a28e092230a385488828e1d223f2385e78bc8e175e3723878f89c8e153e3b2387808ac8e1762))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa6f1835c9cac40d70b2b1c464feae167a2fab87ff8deae15ca27ab875e8eeae145e2bab87178ceae15de23ab822f8f6ae1e7e2dab825f8d6ae177e25ab87df8e6ae08fe29ab853f8c6ae1cfe21ab82bf8faae16fe2eab85848daae0ab226ab875f8eaae76562aab93958caae1be622ab85958f2ae61562cab87b68d2ae5d1624ab85ea8e2ae72da28ab97418e18a61570af91395482ae76563f2b93958bcae1656372b85508ca8a4e570b091e954ecae16da2b2b92958ccae1656232b82928f4ae7f9a2d2b87ff8d4ae605a0f1e9295c3dbc72570a1f1495c2de462570b091095c3c447c570a9f1715c127c6c570baf1315c3ffc7457222b1515c3c7c64570faf1816488ae1be63c2b828f8b0ae6296) (ReplayFast.packedGroup 2 0x20eb94358fdae0952396a97b5c387c6ed7306b13b5c29bc76d70e5915b5cd1ac66d7052f11b5c3ffc7ad7296b16b5c3abc6ad70abf12b5c2ffc72d7227110554a5ae1402316b8558885ae7f563e6b870f8b9ae1cb2366b8551899ae68d63a6b87508a9ae0b42326b8738889ae155e3c6b94988b1ae2dd61a9c9a35c13bc48d70def1c35c82ac50d7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21eb828f8fbae093e2eeb850f8dbae4e5626eb85848ebae15f22aeb87888cbae179e22eb854f8f3ae1f5e2ceb87ff8d3ae5ed624eb87578e3ae157e28eb85ff8c3ae1efe) (ReplayFast.packedGroup 0 0xd7ae4e5625eb87b68e7ae175e29eb87778c7ae1ede)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| neg 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| neg 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| neg 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b73 : f 73 = true) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 53, 65, 72, 97, 145, 147, 152, 193, 207, 208] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| neg 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 147 ||| 2 ^ 152 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h147 : (2 ^ 147 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h53, h65, h72, h97, h145, h147, h152, h193, h207, h208]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 147/2=73 by decide, show 147%2=1 by decide] at ek; simp [b73] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R3.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b73 : CertH5.Sinz.extAssign p w 73 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (73 : Nat) = CertH5.slot 8 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (8, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 8 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b72 b73 b76 b96 b103 b104


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x60003fe86ff417f807fa1dfd837f017f433fa09fc01fd0f7ee0efc06fd0d7e82bf00bf40c8b0e7e067e813f431f8348bc11f801fa1f7d07be03be829161b7c0b7d01be875f035f702be0cbe825f402f8048a1e7d839f071140cfa1a7c0c45f053e013e871f4080018fa047d821f001f43f7a0fbc07bd0ddee0bbc0445042280ef076f4008b06de0fc283e140b78337bc0f08370a09bd00de0f5e82e1603840ebd035e86af02af7015e0e5e832f43b08097a18bd822f002f43e7a0f3c073df86cf02cf4067a1d3c0d3d029ec3278127a0d85009e02c2878f7071e031e868f41478047a1c3d830f010f4107a003c1fdde0fdc07dd0dee82f700f743bbb06ee02ee8677413b803bb87b703b74330a06dc1add056ec05b839ba0cdd026e0c6ef8237003743eba0f5c075d0daec16b806ba1d5d04c200c2835770f4202ae83a1432b812ba015d81a107974350a0e5c0a85e065c02850e4286970321414bb012e0e2e8121418b8110b81170217400ba00841f9d07cec3e080f3a0f050dce0382fe0b9c039d0ece86c102c141b3b02ce0cce8267403383d3a0305c3a081d3a069d0d4e054e80a761c9c0c9d024e822700277820107c741e3a071c1b1d058ec063807f21d1d068e028ee05f8191d048e8047067e43c3b04fc070e818743438143be021c1c1d00fc87be030741df3020e037c8207435f0003a0af9c3fd81fda07ed0df605f680fb61dec0ded02f6867b00be7873e027b403da1eec0eed0376c35d809f218f905760176e1cec08f9007c87de03de40ef30dbc05bc833b406f03af3f06bc02bc865e412f002f21e79839e019e409da18ec08ed0d3ce00ec1f6d07b6829e009e438f303b6063c86db410f000f3c3f701f7207b90ddc05b680db61d6c0d6d05dc80ee015b70cb60edc836e412d802da1e6d816e066e4137201b81eb9f075c073681ae435701572066d869b029b404da1c6c1cb9c1970097218b906360236821b6006c08b90fd6802e03eb781eb06eb4175a1f380f39039cc36701672033901d60e9ce1dac0d39029c836b016b4335b04d600d687ab41d580d5bfc3558155a02ad0e560656864e6093801390f1c838e018e43473812b062b4115a00ac0a390f96c04701e5a1c390396061cf0d96021c82cb4107000721fd983f601f6437b20bd803d9c06583bb20dd902ec0cec8276601d81ed9076c874b01b67c1a580a5a192d0d6c056c80b661cd80cd9026c86360236401b387d6024b41eb2012c07590dacc06b03ab20d590f1602acf0cac0716818b412b002b21e5983960196434b20a580259c3458145a1c59062c022c821661f980f9903cc86e602e67e03981d990116870b036640b330ccc04cc806643d301d320c2dc0d3035320a990216041680a661c980c99024c822600267800b07f343e320f180fcd03e6c0e3036320b190de6018ce0bcc03cd0ee68746034640a3306e60c8c8246402303c33e0e1806190d0c8286008643833060c02e6810641030003387fa03fa40fd21be80be901f4c3bd01bd205e90ce60cf4f04f400f487ba41dd00dd21ae982ba0273405d21ce80ce9c09d031d208e900740fb4807360f681ecd03b486da02da7f076601b481b343598159a0d6980b3015a432d21ccc0ccd04b4e01681e6907348133069a4319b05340134871a4119818d3c08d010d2006900660fa683d36074c1b4d05a680d30753706a602a6865341298029a1e4d839307ea40c9a1a4c0a4df01260e2683ea40f5037520ba980ea03134089a1da8084d0026e0da805a90cd4806a07e341f1b0f5403c683aa437180d53c3550171a0aa9015401c6872a60ca81d8d0254822a002a70f94079481ca4365016520329874a034a41b1a0528058df824a066340252098c1e290714c03183d1a06290d140514808a70e140614810a4105000520e8d81a306a34151a028c1fc9e0fc807c90e4686f202f2407930ee40646837240918111b802307c340b920f0c19c904e4c03903d920ec903860364f86b206c34161a030c0ac90164c3990199204c90c640464e00c81d0d0fa483d201d241a1b02860c8686d241690121bc02183c1a0e0d030601a4875260d4805490d0682830652704a400a48083438183c920e49819206924149202481c49ff0624022483034109000921f8983e201e2437120b88040d0406e03881d8906c4816206624001b04c400c487a241d100d13c35103fea0a8907fa0144872260c88048903fa86fd02fd70444004480fd43e101e12070986c202c2406121d080d09f02840c84877d41be80bea19f5827d007d43dea0ef40909037ae1af40af50084878200bd439eb067a027a863d411e801ebc3ee81eea07750dba05ba8382606081a090504808207027060401ba810243ae81aea0575865d0202400121ff00ff1f825d005d43cea0e7407f10df8c17e007e21df106f802f8867c704f800f8819d434e814ea06f186bc02bc405e21cf00cf1e04f018f10478809d071d418eb023a043a803c400e83ee383dc07ed40ee21b700b7101b8c1f680f6a1d7106b80ddaf815c065c4176a03b41db506dac12e002e21e7107380338e1a700a710e38831c011c410e302da003887ec40f60336bc1368036a1eb5075a0dd882ec603b01db106d881ad016c70cd804d8806c43d60356a0eb181ac06ac4156a02b40ab1fc056039620cb10e5a065a812c618b008b1025a802c062d4116b87cc002d43e6a0f3407350398c366836620b3101980e98f06980298864c416681262013180cd078c43a6a0e300d35c146004621c3106180218820c6003005350fe883f401f47c37a017a203d10ee806e88174619d009d100e8864d024d43da3804d078d41c6a06341a35051ac04680da21c350d680568f061a01688734419a009a20435820d000d43faa18d008d1c01a03ea20f5103a807ea86d4607d41bd505ea82d400d47e1d5003d506a88154065443bab04a800a8879441ca00ca21a51c14a004a21c51062802288214600501f9107c881e406e4782e400e443b220d900dd502c8c33201322019102ea0ceae09d401d50f6a87a403b541d2303480d4881b5415200523e1c901ad5056a832400b5409230e6a066a8224401203e2383c401c44362204d40b110c6ac062011aa00d50faa07aaf03aa0daa82d543a201a22051186440244402221e100e11c06a80c221d550d0806aa82846055419550108825507047f8055079541caa06540c110208c34a8102200110ff0052a83f87012a03f086f8417c038aa03e183150115410aa1de00de1e05e019e104f0807807b8400ab0770037087e5435c01f2b81e506e5415c202e01ce10670c09c0172a03950eca06caf86380238401c21f60059507b0c3328132a01950f4a074a81a5703b00d4a82a5436c016c21d6183580158432c202941c95e0c94049504b08225005843cc3004a0730819843e2834c382980098438c20c6004610430c00c01e2a071507d003d0fc362837420b15018a0e8a82e860d14051501d0864502454022b8785076841c2a0da0061502d0c3340134201a10d0a0f50f0750050a81a843540042a0aa180a807054182a04140815c3940002a0ca10ff20450802860fe41f21079081c801f97c3640164203210df205f2874860d2003e50ef28379017970cf204f2814843240124201e5804807b941dca06e41ae5e0ae402e50f108388018843443051001108708439c819cb81390639411ca00e41f650210c1ec80eca08210db205b2fe03641d65001087f0035940acb0cb204b28059407803cca0e65c0cc834ca0a6501320e32877060dc005c10ce082700070787b00319408ca08640ec10360c00c83f4a0fa503d20dd2e1ac00ba5056080b007304198302600c608230407483b4be0da405a50cd28269006943d4b0752006087d041e800e821b41c1680068206a50d52055280a9601401e410720819007297832901294148208a400a50f92c1e480e4a02410e200620e04401b250592821000c943a4b00200692814943248124bf00920fc0878941c481f02078186e002e0407021d800d8102c0e198006250d12828900894384b061204c0810941048004bc3f881f8a07c500c00f4083a0606801bc505e280f10771706e202e2867141388350201c587b102a0405021c800ec5f064002408220401003e0206c586b102b14058a1cc40cc5c0988318a08c50062078081c061b001f4507a282c000c078740034040e8a1b440b450480c0200068a1d450f000300e0d441a0102a2865102514028b0f2207228280404003803ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2d1238c5c543ba9387186008a1c64e2230718e8c881c677623fb184ea8bec63bea37b18b6089ec62e421d809dd8c30045763099d19d8c315447630a551ed8c7f745b6308a90ec04d6c62ba625b184058e6c61816163294d8c30046363099d10d8c2ca47d631d291758c7f746d631f690ec049ac618023ab185308aac63f421d809958c22b474a122b186008f2c617462cb18b9b8d2c6131e24b18f8f8e2c616be28b18ebf8c2c615fe20b185ff8fcc6399e2f318b5f8dcc63b0a273185308ecc63f422b3184568ccc674a21d809198c7a747a6315d31698c21746a630c5d0b19494c63c9e39318f4187f7a52631fff1898c2f94426314d71f18c2fdc5c631cef1b18c2e7c4c630c5f1d18c797c54631d5f1918cf0c46fa122319a188300278630c011618c5a7c68633d811218c5d9c7063157b1418c3184606317a11018c25ec3b013fd185dd8bf462f76177a9be8c74e44fa321d10b4f4ef462ce22bd185388cf4618e223d185048f7463d121cf096e8c59c46ba315d312e8c5bb473a30aed14e8c73c463a3166d0b194874618023ed186308bb462f4236d18ec089b4617763ad1863d8ab4612f632d18bdd88b4614f63cd18abd8b34613ce34d18b8b893462ece38d19f008b30251a30bbb1868c31ec41a3097b1fa8c5eec5ea30a7b1ba8c55ec4ea309e71da8c5c5c56a3176716604cd462e0623518f0187f727aa317670fee4b54640021d809aa8c59c44aa315d31ca8c232c52a31d3b18a8c73c442a316331f28c21b45ca30b631af04d94615da3f909328c2bcc3cc93a5184bd8a9465602325185dd8894618f63c518bdd8b14614f634518b0b891462e2e3a609c28c585c3da52851844982b3260a31ced1028c53b47f23167117c8c574c6f230a6d13c8c31b477231cf115c8c58cc67231ecb11c8c562c11753d918ff085fc25b231ff10bf84d64618da163292c8c774c7323081d13d04a646133a31918a9c886464e223e918e8c8ba462b46369184548dc424d2308731d48c23cc2c652a9184ce8ca462baa22918eea8f24612aa26609648c5c2c3d35349184ce89246150e389184f38a2463b4630918ad1882464e223f118e8c8bc46137a37118b7e87f724e2315390a8c4ec463f661f429588c575466231dd51188c568c7a231da31688c2bf46a231ebd0fee494462f7609e69c88c279c52231de71888c5eec42230a7b1f08c259c5c231d171b08c245c7341261185dd8e84618f62a1184bd8c8462f762211853d8f0462af62c118b0b8d0462e2e24118bb38c3827023086d1408c7eb460231cf11008c7bb42c653fe18b388bf862a9237e18ea4873c24fc315d31df0c286c57c31d3b19f0c29d447c30aed0b194f7862e161d3a96f0c7a2c127535e18546897862d3a39e1864d8a7861116165a98f0c326c43c31e651f70c222c2ed52ee184458326a6dc30a8b0f2d49b8614f60c069d70c574c55c3098d1970c226c45c30c9b1e70c5c2c59c3088b1a70c74ec49c3163b1c70c58cc51c30b1305a94c386133a20e194b08774a7ec317bb0e8b4bd86152a1dd49bb0c25244ec317cd1db0c259456c31d8d05b94cd86194a236185f6825227ac31ded04a44b586133a356184e9895863da6396185f18e48252c309d318b0c7b4c42c30b931f30c7e4c5cc30bb31b30c278c3fb92661864a87f7274c3099d1530c774c64c309d31130c7b4c78c315e31630c2f8c68c3282105d9491863ba638618af18a1862ae61e4c9830ca6843ba5206184ce8fe8613a62fa18f698de8617c62a2093d0c313477430a4d15d0c79cc2ed933a18f3288e862c4a1cf09ed0c5fc45b431d811ad0c301c4b430a7b063d4e68662421dd294d0c279c63431de710d0c5eec7d430a7b1750c745c6d4309171350c274c75431ed31550c578c6a4132a18ee988a8612ce3ca18eb38b2862f7634a1853d8928613ce38a18b0b8a2862e2e30a18b518828613a63f218f698bc862bc63e209b90c774c4e4309e71d90c779c564317bb1990c29ec464309671e90c745c5a43091719104d48617260bb29290c7e4c3bf939218fc987f7252430cc30fee4c4863da6212197108f88613e60bb29710c26746c4309d31310c7b4c744309e31510c73f43fb9322184e98888658423c218b3982eca5843099d1a10c274c48431ed31c10c5af450431d930fee4c0863ff6202186038ff062f762fc1853d8df0613ce27c18eb38ef0671821da295e0c574c67831e9b11e0c74ec7b831f4d16e0c53b42c6535c184e282eca4b83086d0b464e7063f5a163294e0c5c2c14b531c18f8c8870615861fdc9f60c788c3fb92ec184ce8db063ba626c186618eb062d862e809560c27ec2ca132c18b3685a72458333410ad14f3062d2217f09660c768c698338c10ad1493063cf60a269c60c788c5183099d1860c774c41831fdd1fa0c230c5e83152305d94dd062a4627418b6182eca7683082515a0c76a43eb1334184ce88d063ba63d4184918b5063a4635418fee8950611860bb29ca0c2d14528317c90acc4c506180221419fc08f90614f62e41863d8d9063ace264192208e9062fce2a418abd8c90613f622418b288f1063ca22c418f488d10610221d809220c267470831da31420c568c60830ac31020c248c3fb93f818f388be062df63781860389e062ca23b818f288ae062b223381850885fc2470317d910404f606133a2d818f818d60612061fdc92c0c267473031dd314c0c768c630315a310c0c2b0c7d031ec31740c7f746d03162305d949a063ce23a818b7d8aa06180e328184e388a063bce3c818b288b2063ca234818ed189206142238818bcc8a2062fe23081852487792410308251f80c76a42ab12f0186008dc06133a27018e948ec06165238009580c55ec2ecd3301840088c062ce23d018e778b406183e35018b808940639e2390186458a40615160aca9880c5ab442030c7f1f00c774c5c031e0b1b00c542c176526018f388e8063ba62a018ae28c8063b8a220184b28f0062fe22c0185d98d0062b2224018e918576270031fdd1400c7604600317671000c55ec12f5) (ReplayFast.packedGroup 6 0x29691f1cce0e45c7326d91b1cc23b44c730c9d1d1cc31b454730a6d191ccff24447316331e1cc73c4587308231a1cc5bcc4873154d13b44e0e62ce228398ae98c0e62f5a2039864e8ff662dda2fd985768df6639e227d98b198ef6670522bd985a18cf667db223d98f458f76610362dd98e9a8d7663e1a25d98b868e766121229d985398c7662f9621d98ac5826ea7db30bcb176cc7aec6db325c9048449b6610023ad98b388ab662ba632d997cc88b665f123cd98b768b36615da34d996e88936639e238d98b198a366705230d985a18836664b23f598b808bd6617523b589bacc54144eb308250f324ed6666d22b5996ac8cd66103623598f458f56617962e4896acc7a746ab31d3512acc24d472b3391914acc21d462b30a7310acc58847cb31d3d172cc56c46cb30b15132cc242474b316eb152cc2a2c3b9532598400889663f923c598acc8b166155634598b55891663d1638598ac58a16617963059860d8816612123f998f20874d25f3308011bccc59c44f3315d31dcccf7a45733162519ccc5a9447331ea51eccc20945b331e251acccff244b331cf11cccc7a4c5333163318ccc327443330b431f4ccc0645d331d351b4cc24d44d3308751d4cc31d455333099194cc2804453317511e4cc310459331f311a4cc242449331fb11c4cc572c5133088b0ea54c266100220998f4e8fc663ffe2f198b808dc66543227199c8c8ec6614e62b198e9e8cc663aba2319858a8f4662efa2d1985758d4662c062519844582b6a72331e9d148cc5aec62331ebb108cc2a2c7c331e8b170cc5bac6c330aab130cc2c547433173d0acc4a8663d3a321984ac8886614d23c1984cc8b0663aba34198555890663a7a38198f458a0663d760a72980cc206c40330c1b1ff4c7a2c5fd3158b1bf4c2f2c4fd31ebb1df4c5aac57d3090919f4c29cc47d31db90acc4f7a62ce22de993748d7a639e225e985368e7a6118a29e98fa88c7a6121221e98ae58fba611162ee98bb58dba62e0a1e649374c7a7475d315d31574c5bb465d327691174c327479d30c6d1674c58cc69d308231274c5bcc71d31f591474c25d461d31cf91074c2df413253f698b388bda62c4a37699724873c24ed316ed05c44eda63a562b698f558eca266d3080111b4c26847ad315a10b804b5a63b523569841282be24ad31ec31cb4c771414b12969854e8c5a62dda3ba890b4c774c7cd309671734c759c6cd332a11334c5eec74d30a7b1534c585c64d317171134c7b4c78d309d31634c2e4c784134698ffe890a248d31d5d1c34c5ff410312869854e8c1a667522069852d8fea610462fa98b858dea61436097493d4c29ec3bcd3ba98b4e8aea66ca20a9c99d4c574c47532ea91ed4cd6445b531e9d1ad4cbaa44b5335b11cd4c327453530a5b18d4c5c2c43530a1b1f54c556c79512ea98f4e8daa6167626a98b9d8eaa611162aa985458caa62c3622a985ad8f2a67f1209749654c267469531ed31254cbca413a538a98f35857e2515335b11854c20ac4153088b059d4fca640c215a29794c2f8c6e5308530fee49ca62e620b889d94c2c642ab12b29858485f42665309e71194c779c7a5317bb1694c29ec6a531d171294c245c74c1392984968a4a63a5a087e9894c267442531dd51f14c57545c530c951a044d8a63b4626298ad18e8a619863ec09514c79c464531dd31114c26b4785315ad05e64b0a63c2e3429843d85d1a485317fd0eae4e0a62ce228298ae98c0a6118a202986628ee427f93162517e4c78947f2137c98462879924f93087b1de4c2a5c16e52bc98b388cf262ba623c98fc28f726108a1e6496e4c33143cd935c98414875724b93088d05394e7263a5a29c98a96826fa6393099d10e4c77547d9315d51764c7c54681136c98fe389b26144e3ac98bdd8ab263cf632c98e8b88b262a2e30e09e64c745c599316971a64c2a5c49931de71c64c267451931dd31864ccd2441930aa31fa4c788c5e9315231ba4c7f744e930bb31da4c7f8c5693096d05b94cd26133a23498ee98f52619862d498b618d5263fba254985d98e5262bda27f094a4c5bb439e131498eb682dca42930a8b05a54f9262b5217e89724c27846c9308c51324c29b474931f5104844a926133a32498eea889262baa3c49864a8b12618aa1fdc9a24c7f1c48930a271c24c5eec50931e7b1824c745c409315171d304fe263f861d5c97c4c7a746f1315d313c4c327477130c6d15c4c58cc6713082311c4c78947b131f5916c4ced046b1316f312c4c75f41325398985c985fca531324c10a8b4c62664121d4e90c4c30047d130c611744c5e843b0136898fb5879924d1308550b6a4ea262ce22a898ae98ca263f5a228984368f2266e122c898e788d2265c12248984658e22611e628898b858c2262a962089851d8fc2614e22f09864682d4a6e1316711384c574c76131e891584c7bb466130c711184c58cc7a133de10aa54b426133a350992048c7c24a131d150b464e426174e29098b338964262131d191084c2ca43fb93e098ede87f725c1316711b04cb3c42ba526098b438e82610f60c469504c5eec194d320995b88882610aa15d49e04c9c44581329b10e8c4d0262caa1fdc9204c309c701316271404c29ec6013157b1004c779c7fe3158714484bfc62a8637f18eb1829ca4fe30a531df8c588c2fe52bf18562829ca67e3080111f8c7a747be31fe504064b7c6180235f184ea897c6136a39f185508a7c611821d8098f8c2cb443e31dd51f78c30045de30b2d13b84dbc6112a1d809378c300475e3099d1578c56d465e316b51178c330479e30bbd17584b3c63f5a34f184368ee4249e333910e784e3c63f8e28f186138c3c62f7620f1853d8fdc63a2e2f718ef38a5c26ee31dd513b8caa4476e30a950ec04adc63f8e3371861388dc62f763d71853d8b5c63a2e35718ef38b3024ae315310b804e5c614f60c2694b8c768c62e32ec10ad1485c6133a3e7193888b9c63a3236719c38899c677623a718b7e8a9c613aa327185de87f7244e308c113d84f1c63e922c718b088794268e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a558b388a956119632559b8a8de1244ab17bb0b0b4f1563e222c5585188de1268ab1fa90b80491562c5638558e6d8a1565d4a305584018306240ab0821040c4fe5617da2f958e918e6226f2b1d5d13cac200c772b155b15cac5c2c39b533958ba288e563ea23d958f328b6563f62359585dc896562ef20b389ccac752c532b088b06354c656168a1e9890cac24943cc93e95851e8ba563ef208789b4accc541629269585148ea56592a2a958bf48ca5616f20b38914ac7614792b32b113584b2563d3a34958514892562f723895851e83062512b0801184ac59c4412b14d11f8ac7d445e2b17011b8ac28c439e127158f4e8ec567f4a0c18958ac9594176533158b9e88c562c7a0c189e8ac31b414e52d158bdd8d45612ce25158e8b8b302722b0801148ac7a74622b0ac9130a4845615161e3a9f0ac774c5c2b15731b0ac59cc1099261584008e8563d3a2a1586648c8562fd21f76910ac2c8c3d453c158f238b05610f60b169a0ac2ecc482b1fdd1c0ac9be42e2d281584ce8c05613ce20158ef38ff962f762fe5853d8df9612ce27e586138ef963fba2be58b2a85b5267cb3e2504da48f962f760bba9ef2c76045bcb0b231b924d7963b8a0bb292f2c760473cb152114f2c788415b131e58ab685fc243cb1dd31f72c73dc5dcb088f1b72c563c4dcb1ff71d72c91c455cb1fc71972c309c45cb17bb1e72c29ec59cb1d171a72c779c49cb3e011c72c568c51cb1da31872c748c4e8120e58bdd8fd9612ce38f097b2c7c642db137658fe389d962f763b6584b38ad963a2e33659f008e3c246cb27c90af34f59610f60a9696b2c5eec6acb1fc71104495962fe23965844b8a5962af6160698b2c7ffc42cb097f1f32c5d3c5ccb09830f6f4d9963d860bb29332c748c2d453a658511825d254cb1d191932c589c44cb157b0ac34f1962f7616469632c21ec118d34658bdd82a1a48cb0a871c32c5eec3e8d286584008c196108220658fc0821e27f4b2ea517d2c7ff43ab937a585a189e96198a09989dd2c774c574b09d319d2c7b4c474b1de31a904f6966f8a1e2e96d2c5f242b9d35a585a28f6124b4b3aa50ee94e6963ba629a584e98c6963da621a584f18d4827d4b1f19056c4ba963d3a36a5860c89a962cfa17e89d52c27cc554b1df305e64ca962e7635b09152c5b4412113ca58ba08b29613ea34a58f1087602494b15231c52c568c514b09e71852c5eec414b1e271f92c329c5e4b1fd515924dc96180227258f108ec962a4215d89592c57b42de933259ce488c9672523d258b8a89a225a4b22091a92cc4944a4b22091c92cb094641129258bdd8259a624b1fc71092cfd847c013e258ed18b8962e4e3625843d8579a4c4b0bb31d12c548c13452a2596608c8967ec216169112cc624784b22091612c259c684b17bb0fe349096164615a29c12c5c2c504b154b06384c0963d860b729012c2e247f8b09250b194bf162f921f4e9be2c5f24399d27c58f388ef162f122bc5842487792678b169d11e2cdb8412553dc584ce8b7163ba635c585f1897162bc62e809ce2c5c2c3e5529c58f7185ee2638b1dd310e2c274c7d8b1ed31762c81846d8b15e31362c27cc758b1d671562c2ecc658b0a7b0b8b48b162a823cc585388b31651321d8a9a62c79c4498b0a4d1c62caca4109928c584e98c31640c220c58bf18fd1617c62f4584b38dd162f76274585838ed16150e2b4584d487462668b161711a2c545c7a8b17bb16a2c79ec6a8b0bbb12a2c259c688939458b388a5162ba6314586458851615163e4585658b9162e7636458e78899162c663a458ba28a916144a3d849922c79c4448b1dd31e22c7ab4588b15ad04264d116130e3c089222c2004708b17011422ccc04608b1f0b1022c73b47f0b272917c2c222c105537858b3889e1611963b858fe58ae164ed21cf099c2c570c470b09bd0e8c4f61616162d8586458d6162e16258585458e61616d629858b9d8b7e2630b09bd04d448616138608589f42c7aa410b12e859cb88779a6d0b1fa90bf449a16168a3a858be48aa162fd232858b1588a163c563c858b858b216111634858ed58921618d63885859c85ee2510b170b05b54c2162e160b0a9042c7d143cc93f0585b982eca5e0b0a731b82c596c4e0b088b055d4ec16133a2b058bb48c422660b1d171182c5c5c7a0b17bb1682c29ec6a0b16171282c759c5951390584358a4162fb631058f71831e2420b1d231f02c588c3dd12e058b198d8167bc20a5a9302c31e4740b086b1502c31ac640b170b1102c222c780b1d3b1602c5dac5bf134058ed489016104a3ff89c02c2674500b1f991802c2964400b09bd0f544ffe6168a2ff98be48dfe62fd227f98b158efe612562bf98b858cfe6151623f98e9d8f7e63ed62df99ad8879926bf31fff12fccc7e473f314cf14fcc5a0c3c9d31f98fff887e63d063ef98ac18777a5df30b691b7cc5da47b6126f9853d8759a75f30af7157cc314c3c1d32f993d48245a45f30ba10ec04f3e62f7617a6967cc7ca43fb934f98400893e62ce238f98f4e8a3e62ba630f98585883e617163f7984a58bde6119637798fe589de614563b798f558ade6143633798aad88de629b63d79841d8b5e63a7635798add895e6527239798b2d8a5e612b631798445885e62b163e798ae58b9e6115636798ff5899e615763a798a758a9e66172327992dc889e639e23c7984628b1e6121234799adc891e62c66387985768a1e63c4a30798411881e62de63fb98f328bee612ea37b98fac89ee62afa3bb985108aee63af233b98eae88ee62cd23db98b808b6e63a8632589adcc2d0c67d125b984008e6e63d3a29b98ae98c6e62dda21b98b128fae64ed22eb9925c8dae62c6626b986628eae616862ab98acc8cae63a6a22b984a08f2e62e7a2cb98b808d2e6184233a8925cc7a7471730823145ccd4e42de530b98b38882e63d3a3f398ae98bce618da3739853689ce67f923b3996e88ace62c6633398e7888ce610463d398b798b4e64ed2353984ba894e63eb239398ba68c3a252731671189cc574c4273) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15e7198ece82410b1231d84b38f4762ece2d1d8bdd8d4762af6251d85438e47612f6291d9fba87462623b0bb3108ec2b0c4cc93e1d84e18768a5c3b1e9d1b0ec7ffc4c3b0a031d0ec7cf43ab92a1d8f4e8c8762ba6221d843182032783b3a090af34b0762d3a341d900e82a72483b1e9d1c0ec574c503b17a3180ec7e8c16a5201d84368ffb63f5a327497f6cefb43fb937ed8bc889fb639d215d89df6c259c57db1d6719f6c5eec47db0a7b1ef6c279c5bdb17171af6cf804134525ed86548e7b61222165894f6c78c439e131ed8f4e887b614be3eed85af875725ddb0c210b804dbb6161626ed86458ebb62e162aed85458cbb61596226c9176c579479db37ad1676c7fec69db0c071276c5eec71db0a7b1476c279c61db1d671076cddb47edb09c317b6c2c8c1345376d84ce89db63c7e3b6d84cf8adb63a7e336d8fee88db616463d6d85618268a5adb1e111ab6c270c2cb1256d86008e5b6133a296d8e7d8c5b613ce216d8b288f9b62b462e6d84d18d9b6735a266d845e8e9b62a422a6d8fee8c9b65b6a20749136c552c78db0a5b1636cffd42d39346d8591891b61722386d85288a1b639f6306d8bdd881b63b0e3fad8b238beb63e3209d89bd6c79c44f5b17491dd6c7d242fe12bad8ffd8ceb6140e23ad8bdd8f6b63cf62dad84238d6b63f0e25ad844c82962735b0c0114d6c7604635b3fd10f30486b62ea21cf09f56c76442fe12ead8e7d8dab63df626ad8bdd8eab63cf62aad8e8b8cab62b8e2c8c9156c2944795b1cfb1656c27ec695b17bb1256c55ec715b09671456c745c615b17e71660482b63cca3f2d8604829c25e5b0b410fcc4dcb61802272d84ce8ecb6194e2b2d84b38ccb63fba232d860a8f4b6142a1ef49696c26746a5b1d831296c7f74725b29250e734a4b62ea2312d849885c02425b170b1f16c552c14e12e2d85c88d8b61646262d84d18e8b6686a15d89516c761c645b16471f52488b66b9a3c2d8fec8b0b62f922ea49a16c3004485b1e711c16c7504505b0a111816c7984405b17f11fe6c54845f9b1f251be6c98043bc927cd8ad48ef362f522bcd84348cf36115e23cd85378f7364c022dcd8e92877926b9b162b12e6c54ac739b170b14e6c7a2c639b0b0b10e6c232c7d9b174b18064bb3611320c589b66c30044d9b1e711d66c774c559b1d411966c2144459b0a111e66c7984599b09951a66c5fc4499b17d11c66c2484519b33611866c2ecc419b1dc51fa6c91845e9b1de51ba6c21644e9b1f25044c4ed362e8a2b4d85368cd363dc2090891a6c30047a9b1e7116a6c774c6a9b17e312a6c2b4c729b0b9314a6c314c629b0bb310a6c7ce47c9b09c51726c25e46c9b1de51326c79e4749b0bd11526c7744649b16a91126c7984789b17f11626c7b0c689b09211226c7884709b1d211426c79246ec1304d8bf88813617663f8d85c98be3617da17f29bc6c79c44f1b0a511dc6c5644571b17f119c6c5714471b1de51ec6c23643f312d8d8ea98d6361416258d85428e6365e6a298d85a48c6362dde218d856b8fa362dbe2e8d843b8da36761a268d8ba98ea363ea62a8d8a898ca362ec6228d950688cc2791b17f5054e4b2367c021de49a46c2ed42fe9248d86008e2362ef6288d84238c2363cc2208d85a0859627e1b17bb0e7d4bc3610f60afa9b86c5c2c2ab5270d859c82ee2761b0a3b1586c54ec661b170b1186c562c7a1b0b0b1686c232c6a1b1f4b1806494363ba6390d8e8b8a4362d2e310d9f008843617663e0d8a918b8362bda360d8b9285fca4c1b1dd31d06cf8044c492a0d8e9d8c8362e76220d845d8f0362e162c0d85458d0362b16240d8aa58e0361916280d8f658c03614e2200d944a831c27feb3bd1054e4bfd6147637f59cba878ea4feb15d31dfac5eb457eb169d19fac296c47eb1e5b1efac5c2c5beb0a8b1afac74ec4beb1e3b1cfac5d4c53eb1f5318fac544c43eb0b630b194fbd618022ef584b38dbd62ece26f58bdd8ebd62af62af58e7d8cbd6150e22f584bd8f3d63ca22cf58b288d3d62a3224f591388746271eb099d147ac774c61eb0c43107ac290c3d453f7586008bdd610c222f89bbac2eec4eeb0c7b1dbac25ec56eb17bb19bac29ec46eb157b1ebac279c5aeb17171abac5d9c4b012575863688f8272eb170b14bac2a2c62eb1e5b10bac5a747ceb0a9d173ac29b46ceb0c6d193a499d62ba63a758fff8a9d63ee60a22993ac59c444eb15d31e3ac232c58eb1d3b18084d1d618da2dc0923ac5a7470eb3051054e4a1d6161630758b85828ea40eb15671fdac759c5f6b087b1bdac29ec4f6b1e471ddac5e1c4ea92bb584ce8ced63ba623b58b5e8f6d62ce60c1296dac26746b6b0b1712dac5c5c736b1f1714dac21ec636b0a7b10dac79ec7d6b1e47175ac759c6d6b1f87135acc7043db13ab58b388aad62ba632b58aad88ad616b63cb58b858b2d6151634b5852d892d6159638b58b9d8a2d62d3a30b5854e882d614da3f3586368c0425e6b1d2d0fef4dcd644aa1f46939ac7ffc766b162b159ac736c666b17e9119ac20647a6b0a2904014b4d6133a35358ee9894d62d7a393584618a4d66a4214d2989ac32242fe121358af685fca7c6b1e71171ac774c6c6b1ec3131ac2ecc746b08a5151ac7794646b15c5111ac7664786b17f1161ac7e4413b134359e328279a486b099d1c1ac745c506b1717181ac5eec406b0a7b1feac279c5fab1d671beac81042b4527d5863d8ef56658a3e0095eac769467ab1fa511eac29947bab35b116eacf6146bab1d3b12eac22ec73ab170b14eac562c63ab154b10eac7b2c79a93ed5852d8bb564daa1e5a9b6ac54b42a9d26d58b858eb5615162ad585858cb56119622d585a58f35610022cd58b388d35614e224d586388e35611a228d58e688bc5261ab16bd0fee4835672aa3f5584f38bd562f76375585dd886224eab0c011daac774c56ab152119aac788446ab37251eaac7b645aab08a51aaacd9943e3125559b4a87a7272ab218914aac31ec62ab097b10aac29ec7cab157b172ac5c5c6cab1767132acf8044581) (ReplayFast.packedGroup 6 0x1e9d1c71c296c51c7277d0f2d4c38e29e617529071c234439e13f63851d8bd8e3c7637638b8589d8e15163b63993a8ad8e3ed637c899b1c2a242eb123638b388f58e2ba62d638ec48d58e124a256397028227272c7212d0e9d4a58e2d860b7298b1c574c42c716331f31c54945cc70cc50f324d98e6986266399318e98e3a6e2a638ebb8c30a64c708011131c59c478c71e9d1631ce68c68c70b011231c254470c70b511431c780460c729831031c58ec7f47093b17d1c222c6f471e8b13d1c2bac77470c9b15d1c54ac67470c1911d1c538c7b47098d16d1c7a346b47173d12d1c5eb43a2939a384008a68e2ce231a38f4e8868e2ba63ea398618ba8e3a0236a38eb089a8e2ec23aa38b008aa8e3ae232a394c188a8e14763ca38b1d8b28e3c7634a3849d8928e2a7638a38b858a28e111630a385458828e3d163f238ac58bc8e2ad63723850d89c8e3a363b238aad8ac8e3a763323857588c8e19363d238fb58b48e123635238f2d8948e2a5639238fa58a48e18323123840c8848e29c63e239de18b88e3f5a36238bd68988e2c663a239be18a88e2b3a322385be8888e12fa3c2390118b08e15e634238a768908e3cca382399f88a08e3a2a30238f5c8263240471fff1fe1c2a745f8715750bfa4df0e3d3a27c385148757277871e9d15e1c2274678739c311e1c75747b87173d16e1c2a346b87080d12e1c2d3418e139c38ae98a70e10d231c38bd48870e55863ec385798bb0e29da36c38f3289b0e67e23ac38f5c87a32558715d31961c58cc4587152510424f30e18522cc39c7e87572698739151261c54ac71871e8b1461c24ec530530c399a18e60a418716711fa1c21b45e871fad1ba1c80744e871cf11da1c8cc4568709251c9e4cd0e100223438b388f50e3d3a2d438ae98d50e2fca25438ff28e50e2abe294394c18c50e147621438b1d8f90e3c762e43849d8d90e2e16264384458e90e15162a438f458c90e119622438e9d8f10e19362c438fb58d10e2a562443860c8e10e29c6284384c68c10e151a204385048fe0e3d722f838fd68c60a6f071e1113c1c794477071cfb15c1c27ec670717bb11c1c55ec7b07096716c1c745c6b0717e712c1cf804640539839cbe8a60e29c61f5298c1c73c4430721950b194fa0e3d3a2e838ae98da0e2ea626838fa98ea0e3ec62a8385b18ca0e3aba22838aad8f20e16b62c838b858d20e15162483852d8e20e2e7628839d4882272610715d31041c58ac7e07152b1781c5c2c6e071e8b1381c74ec7607093b1581c58cc660715130ba948c0e18223d038b48876025a071ffb1a81c94444a070c071c81c581c52070a7b1881c55ec42071d671f01c225c64052e03844b8a5c26c0717bb128a4980e7e1a16509d01c7794540717bb0f634c80e7b0229709101c9b843acd3c038ec38b00e2c8e2f649a01c2eec4807097b1c01c5eec5007157b1801c279c400717671ffecf6043b452ffd8f4e8dff62c5627fd8a958eff62e162bfd8f458cff62ab623fd849d8f7f6483a1d5c96fec7d8c6bfb082912fec7d4c73fb259d060c4a7f6198a163298fecb3f4100121fd8fad8fbf62e022efd8ac58262a6dfb162b137ec54ac75fb170b157ec7a2c65fb0b0b117ec232c79fb174b1e6a4b3f6183234fd840c893f63f9238fd863485c0251fb1e9d187ec287c41fb0b1f1fbecaf245efb0b6b1bbec7dac4efb170b1dbec2a2c56fb155b19bec24ac46fb1e3b1ebec75745afb367d040c4d5f63ec6257d8fa98e5f61476297d8a9d8c5f62e16217d8ac58f9f616162e7d84658b4f26cfb1d7d0ba9499f6113a3a7d8eae8a9f66e1a0a5a993ec7a7444fb33bd1e3ec5c2c58fb154b1a3ec28ec48fb241d1c3ec757450fb0b5b183ec7d6c40fb0a8b1fdec562c77792fbd8f4e8def63ffe379493dec58943eb13bbd85658aef613163cd499dec7a74477b0b0b1edec232c5b7b155b1adecf3544b7b1d5d1cdec7d2c537b241d18dec562c2a7521bd8fcd8faf610b62ebd8b858daf6111626bd8aa58eaf63e162abd86658f352657b1cd1116248af63d3a3cbd9a1e8b2f62e1634bd8585892f6119638bd8aad8a2f679aa30bd8eae882f62e963f3d984e8ba925e7b152305514dcf65fda099c939ecc9d411393b3d8b808acf650ea1f52999ecd4f42ce1233d8b858f4f614760b52969ec7d2c79a9353d8465894f64742393d8ae98a4f63a76313d8add884f62de616329f1ec30c418e12e3d8b9d8d8f62e02263d85458322a747b088b0ae54a8f63c4a1632991ec59c4447b15d31e1ec2914587b1e990f674d0f63ffe2454921ec2c8c3db1383d84428a0f6150a16ce981ec2a2c1635203d9bd6859427fbb0b2304ec4bf76180237dd840e89f763a423bdd8f2a8af76155a1dd499eec75d447bb08551eeec7ac412912ddd8eea8d77610aa0aac92eec78443b6939dd84ce8a7763ba631dd85318877612c609789f6ec30045dbb09e71b6ec579c4dbb17bb1d6ec21ec55bb0bbb196ec311c45bb25ed0ec04f37614b22cdd844c8d37617220a50926ecd0943ff538dd9e7c87f1a51bb154b186ec5d2c41bb170b1faec7a2c5ebb155b1baec54ac4e29275d93588f02276bb170b1c544ad7610aa09d499aeca40416b5235d84ce8f5763ba62d5d8a918d5763c46341492aec296472bb3c1d0ed14a5762ab6315d9d7682d6a42bb0c011f2ec26745cbb08151b2ec28544cbb099f1d2ec270c76392a5d8f388c9763ba6225d8f088f1763b462c5d84f38d1762bce245d8bdd8e17610f6285d8ffd8c1762e4e205d9bd68fe763d5a2f9d8ed6856d26f3b0c0113cec79c4773b1d9115cec7924673b0a5111cec59447b3b1ef516cec20446b3b1d211cd6496765bc2152a9ccec2944533b17e718cec55ec13f5219d844c87e627d3b0b91044c4ba761802369d8f3889a7614223a9d84088aa762fe2329d8ec088a763b223c9d8eaa827d2593b0c011a4ec2674493b08151c4ec28541369289d857d87942613b1e8b0a95482763c2215b49f8ec784414b12f1d9fb08211a6e3b0859138ec53643bc93b1d8f088cf92563b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc91fd5c56a412312fab84ce8deae66d227ab8b678eeae51562bab99558ceae2f7623ab84b38f6ae3a2e2dab99e98d6ae4b0225ab84138e6ae2c4e29ab843d8c6ae2af621ab8b838faae2b0e2eab8e8c8daae2a3226ab94c88eaae137a2aab9869826a265570c011155c2a1c79571fc71655c546469571dd51255c575471570aa11db84a2ae177630ab84bd882ae2f763f2b8abd8bcae2ece34909b95c774c4e5708ad1d95cf0ac565717d71995c20dc4657090f1e95c75fc5a571d331a95cba2c4a573d851c95c568c52571da31895cc8ac4257362b1f15c5eec5c572ccb11154d8ae1776262b84b38e8ae40c22a2b94c48cf4a64571d851115ccda42e9d3c2b84008b0ae2ce2342b9ee5890ae12c2382b8eb08a0ae16c2302b8eab880ae3a6e3fcb97458bf2e6b6237cb8e9d89f2e16763bcb8b858af2e111633cb8f9588f2e135631329ee5c774c5b97334b1ae5c5d5c4b971ef71ce5c7c7c53970b3318e5cf61443972e8b1f65cdb2c5d971d8513654db2e759626cb99b48313a759715a31565c768c65972ccb1165c5eec79970bbb10d94b32e180234cb84ce8932e150e38cb8fe38a32e2dce30cb8e8c8832e2a323f4b92388bd2e2baa374b84de89d2e2dfa3b4b85508ad2e5e0215c299a5ceb4c46971e9d1ea5c574c5a9716e51aa5c7a144a971d851ca5ce12c5297095d18a5c5e8c42971fa31f25c318c5c971ccf1b25c2dbc4c9733691d25c2c2c54971f0b1925c5c2c4497088b1e25c21ac5897096b1a25c5ee4489715e90b7c4e12e1002284b8f4e8c12e6b62204b9ec28fe2e3a762f8b859d8de2e1176278b8b858ee2e11162b8b8ac58ce2e2a96238b84e58f62e3e562d8b84358d62e2fb6258b84158e62e3d96298b92458c62e1992218b8b648fa2e3f3a29c49745c279c6d1723e5121949a2e18023a8b8e7d8aa2e3f8e328b8b2888a2e3baa3c8b8aea8b22e152a348b8f9087602491708011c45c59c451171e9d1845ccda441171f8f1f85c842c5e1708711b85c24c44e1716311d85c5c0456171cf11985c5e04461708411e85ced345a1726051a85ce4144a17094f1c85c24f4521737831885c56642f1d210b84008f82e2ce22e0b84d88d82e29a2260b8fa88e82e2e022a0b8e788c82e2b82220b85c48f02e39da2c0b91128753a681735b11205cf61470171d3b1405c22ec6017170b1005c562c7fe7154b14064bfce3d3a37f38ae989fce7d663bf384ae8afce2f4633f38fd188fce18c63df38e9b8b7ce2e6e35f38f8f897ce3afe39f385ce8a7ce18ba31f385ff887ce115a3ef39fb98bbce2a9636f38ea589bce2e163af384458abce161632f3846588bce3cd63cf386358b3ce49e634f39c798c6ca49e723731c79c7a1451e70b6f1879c7be441e728950fdc4fdce64e62f7386388ddce14e2277391b98edce3b0a2b738e678cdce5f663e7291b9c8d4c7ae715a316b9cc7146ae7161712b9c545c72e717bb14b9c79ec62e7096710b9c289c54913e738b388b9ce3d0a367385b7899ce18e23a738fa88a9ce2c621cf09939c8ac444e722951e39c31c458e70a711a39cbecc48e7300d1c39c2c2c50e7170b1839cd0f440e73da51fd9cddd443112fb384008dece3ffe27b384658eece15962bb38b858cece151623b38b158f6ce39b62db39a1e8d6ce191625b384018e6ce2c8229b3902a85c02636732b110c4486ce12ce3dd29f59cd6c45d6727f91b59cf6144d671d3b1d59c2cec556708bb1959c5c2c4567088b1e59c562c5967154b1a59c7cac496709ab1c59c7b2c51673f331859c258441670b9718064fcce10022f338b388dcce5fa627338eb08ecce16c22b338eab8ccce2fae2333845b8f4ce115a2d3398998d4ce13ce25338bdd8e4ce1776293390c4890ca62671dd31099c568c7c671da31719c770c6c6709431319c5d64746726531519c595c64670c571119c748c78671ec31619c2b0c6867243505d9490ce13ce38338ef38a0ce2f763033853d880ce12ce3fd386138cf4a5fa739d31be9cef4c51a527d390d685c0277a71d851ba94af4e3c620c7099e9cddc4180123d38e76833327ba715a316e9c81846ba7151712e9c79ec63a539d39f698a74e121e300c98e9c289c43a7218915244fb4e51a62ed384568db4e75a626d38f7b8c03275a723531569c568c65a731c51169cb4542c2d3cd38f618b34e1586235c9a69c9ac4692124d38b618e34e1986235c9469c763c601930d386008834e133a3f538b948bd4e3e522eb09ba9ce454601927538bdd8ed4e3ff637ac95a9c95543a6933538ed48756246a737211ea9ccca45aa739111df64d54e18fa1d5c92a9c267472a71d1714a9c5c5c62a717bb10a9c29ec7ca709e71729c759c6ca729210ed14994e10023a538b388a94e2ac2325385b08266244a715d31e29c5dac58a7163b1a29cc38c3cc924538f4e8e14e3a7628538b9d8c14e2e16205385458fe4e2c562f9385ad8de4e64262793840c8ee4e18322b938b2b8ce4e2f5235c891c9c20a418313d9399098b64e5226359385458964e3ad639938fb58a64e2e76316298c9c7a74432715d31f49c21cc5d271d63133e4da4e100226938b388ea4e14762a938a9d8ca4e2e1622938ac58f24e16162c9384658d24e3e9624938e788e24e14e2289386388c24e2ea225709049c7a747e2715d31789c58ac6e27152b1389c5c2c76271e8b1589c556c66271d3b1189c24ec7a2716331689c7d4c6a2717531289c758c722717130eae4a44e1832311384148844e10023e138f4e8b84e18323613840c8984e3f923a138bd48a84e17523be29909c322c4427092b1e09c2d6c58270c191a09c20a473c5241384f08de92702708011409c7a7460270c191009c20647fc71fc917f1c20a46fc7086913f1c7ea477c721fd0eae4af8e3a4616d899f1c2d1447c71e651ef1c7dac5bc70a8b1af1c24ac4bc717c9060c4e78e3d3a29e398fe8757263c7097b10c44878e18023ee384ce8bb8e177636e38f1389b8e194e3ae384b38ab8e3b0232e38fea88b8e3fba3ce384c88b38e3aaa34e38f11827d249c7) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b71653c5ddc694f1d8f1253c2ffc714f16ff1eea4a29e2b4630a79ba08768a414f3fc71f93ce89c5e4f3b2710c44dc9e598e1dd29393c5b0c7c413b2784b08ac9e2b2e332785cb88c9e16ae3d278b1b8b49e2e6e35279eea8775a4a4f0b0f1c93c5a3c524f27f91c8a4c49e732a1fb89093c2dbc7c4f166f1713c2b446c4f39631ad84989e438e099c9d13c2674544f0bbb1913c25ec444f34031e13c5eec584f157b1a13c279c484f16171c13c5d9c504f15a31813c274c404f2ec70f694ff1e458e2fc78bc28df1e3aae27c785db8ef1e3dee2bc78f0f8cf1e3e3e23c79eea82fba7b8f099d16e3c274c6b8f1ed312e3ca11c738f0c2714e3c29ec638f1de710e3c568c7d8f1da31763c73f461a936c7860089b1e4e223ac78e8c8ab1e2e5232c7855087602458f1dd31e63cad1c598f09671a63c759c498f17bb1c63c29ec518f09e71863c585c418f17171fa3c568c5e8f1da31ba3c274c4e8f1ed31da3c59cc7c412b4784ce8cd1e7f0e23478bdd8f51e3a2e2d479f238d51e122e25478a8b8e51e14f629478f3d8c51e3bce214785138ac427c8f09d31723c7b4c6c8f39a11323ca11c748f2e850ad14a91e3ffe324784ff8891e126e3c478abb8b11e191e34478a8f8911e11fe38479eea82afa508f099d1823c7754408f23870aea4fe1e133a2f878fe38de1e2c2e27878eea8ee1e2baa2b8784e98ce1e3da623878ade8f61e3dfa1fdc96c3c7a746b0f17c912c3cd014730f343d14c3c5c64630f0c3d18ca4861e3ffe3e878b068ba1e640e368784ff89a1e126e3a878a9b8aa1e2aee3287864788a1e2a3e3c878e8f8b21e3cbe348784bf8921e11fe38878eff8a21e6b6230879ec28821e115a3f078e9d8bc1e117637078b8589c1e2b163b078aa58ac1e3d96330792838c032460f22951e83ccaac5a0f17bb1a83c259c6c0d25078fff8e41e3d42290793038c41e6562210799b48f81e299e2e0790f58d81e689233d29303c7ffc740f1d851503ccda4299d32078f4e8881e3ffe3c079d3d8b01e2aba34078fab8901e29ae38078bdb8a01e11de30078e778801e173e3ffb842f8bfee2abe37fb8bce89fee14ba3bfb8faf8afee6b6233fb93fc88fee115a3dfb8e9d8b7ee167635fb8f9d897ee117639fb8b858a7ee111631fb8f45887ee2b163efb8aa58bbee3e5636fb8e6d89bee13563afb8b958abee3d9632fb840188bee6cf63cfb85278b3ee62f634fb8f50893ee46e638fb97458a3ee2dca30fb8f42883ee2b463f7b8ed18bdee10de377b8ee189dee12863b7b9abd8adee2b9e337b96d288dee3d323d7b8ff48b5ee3b5217189abdc32644af731411cbdc2c6452f733530b974c5ee2ce2217b91dd8f9ee3d0a2e7b902d821ba6cf72295133dc761446e53a7b8b388a9ee2ba6327b9eed889ee2f0a3c7b86228b1ee148a347b8aab891ee16ae387b8edb8a1ee2dee307b840f881ee143e3fbb858f8beee193e37bb845689eee7c763bbb91dd8aeee3b0a33bb9edd8213a477731b311b94f6ee3d3a2dbb8f428d6ee2f5e25bb9f9d8e6ee717629bb8aa58c6ee3a9621bb8ba58faee2e162ebb84458daee3d1626bb8f358eaee2ab62abb86358caee2a5622bb964a8f2ee47362cbb8eae8d2ee18fa24bb8b3e85be271770801145dc29c461770c71105dc534462593f3b8f4e8bcee1616373b8f8589cee13163b3b8b858acee1116333b8ac588cee2c563d3b84358b4ee12d6353b8fad894ee592a393b8eae8a4ee10d2313b840c884ee18fa16f89f1dc7a845c7723731b1dcba2c4c7716e51d1dc7a1454771d85191dc568c44771da31e1dc5ebc5877084f1a1dc770c487709431c1dccda450770b0b181dc7c2c4077170b1fedc222c5fb71f2b1bedc26ac4fb733531dedc74bc57b7314119edc7b3c47b717c9191e4f76e3d3a2ddb8ae98d76e493625db8b2e8e76e2f0629db8fc18c76e108621db861b8fb6e2c6e2edb8f3b8db6e3c3e26db853f8eb6e3b3a2adb842e8cb6e2dfe22db84568f36e7cb62cdb91b98d36e5d1624db8b728e36e3d0a28db8ec28c36e2ade20db8fa78fd6e52b62f5b99b48dd6e1616275b8f858ed6e2e162b5b84458cd6e3e56235b84d58f56e66a62d5b8f578d56e6282255b86178e56e5f8a1e9894adcd73462b72a9b10adc9a6c185d3e5b8b388b96e3d42365b914a8996e3e9e3a5b9d698a96e3d0a325b8ab78896e6b9a3c5b9fcd8b16e1616345b86458916e2e16385b85458a16e2a96305b85658816e4ce60a709fcdc7ffc5f37239b1bcdc200c4f371cdb1dcdc7b6c5737170b19cdc7a2c4399239b84008f66e10322d9b860c8d66e3f52259b861485c0273371f2b14cdc22ac6337170b10cdc222c7d370b0b174dc232c6d371d4b180649a6e2b463a9b9e698768a55371fff194dcbf1445370c191e4dc7a64593708031a4dc94641155249b84008e26e2ce2289b958d8c26e12a2209b8aa88fc6e3aee2f1b9ad88dc6e3a76271b8b858ec6e2a960870958dc300466372ff3118dc7a847a37372b168dc32dc6a3708b7128dc2a7c72371f7f148dc763c62370bff108dcd6c47c373d85170dc74ec6c370b3b130dc22ec7437170b150dc222c6437158b110dc552c78371f2b160dc20ac683709ab120dc7b2c703720eb140dc2cb46037087f100dccda47fd716cf17f5c9bac6fd728ab13f5c87ac77d7349115f5c5eec67d71ffb11f5cdeb47bd7351516f5c779c6bd717e712f5c29ec73d7157b14f5c7a1c63d709fb1e7a487ae3ace3eeb9f7a8bbae14f636eb86038deb24dd708011d75c59c455d716851975c7dbc45d71d311e75c21c459d714d11a75c7d4449d717011c75c73c451d715c11875c73b4171120eb97458fdae2b462f6b8ed18ddae3b86276b84a18edae5f562b6b8b728cdae7ad6236b99b485b3a7ad7226b16b5c2eec6ad70c7b12b5c25ec72d7377514b5c5eec62d70a7b10b5c55ec7cd7152f1735c73ec6cd70a871335c5c5c74d717671535cb1ac64d7334105d7489ae6a2a3c6b8bdd89a2a58d71e511a35c594448d70ae11c35c2c4450d715991835c7d6440d7) (ReplayFast.packedGroup 6 0x1def1a17c829c485f1f2d1c17ce15c2fdd282f85058c0be3cca202f85b58ff3e3ed62fcf8b858df3e151627cf8aad8ef3e12562bcf8f1d8cf3e671e271491e7c2b4414e13dcf84008b73e3ab235cf8bac8973e10420a909ce7c31c4539f0a7118e7c2084439f16410b804fb3e145a2ecf8e9c8db3e3a5a26cf84968eb3e2a5a2acf864f8cb3e2dde22cf8ef78f33e3a162ccf91dd8d33e3d3a24cf8f428e33e2f5e28cf9f9d8c33e473620cf8b158fd3e3c562f4f8b858dd3e1116274f8f358ed3e2ab62b4f841d8cd3e18d6234f8fed8f53e629e2d4f8ace8d53e1452254f8b498e53e1772294f8ad887be2629f1e9d10a7c75747c9f1ee31727c21a46c9f24f70fdc4993e13de3a4f8e9c8a93e5b1e324f8ff98893e3a163c4f864f8b13e190a344f8f328913e16d6384f8fb58a13e2e16304f85458813e2ab63f8f84958be3e3c76378f938a89e3e571e3b8f8e968ce3a571f34690f4e4ce3e3d3a238f947e8f63e167a1f5296c7cc63c2ddd358f8b968963e60c2398f90b48a63e544a2d6098c7c7ffc431f39771f47c24145d1f38f71b47c74b44d1f0c9f1d47c7a14551f17af1947c24b4451f152d1e47cfcec591f25f71a47c7994491f151d1c47c2c74511f1e1d1847c843c411f170b1f87c312c5e1f162b1b87c21ac4e1f1ceb1d87c5fac561f1cdb1987c276c461f239b1e87cb2545a1f08031a87cd0f44a1f3c2d1c87c30a4521f15e11887c7d0c56a5210f8f4e8f83e2c962e0f8f558d83e3cd6260f8f758e83e14362a0f8eed8c83e1076220f9d9b8f03e5fee2c0f84348d03e15f2240f8b7c8e03e1262280f8f3e8c03e2afa200f8eac8ffde1922097497fbc20046fef1fff13fbc5a4c77ef16f915fbc7be467ef082111fbc76a47bef1f9516fbc324474c935f79a5d87a724bef0b6b1cfbc5dac53ef1f6b18fbc5c2c43ef088b1f7bc2a2c5def1e6b1b7bc31ac4def1fdb1d7bc24ac55ef2c95197bc7b8c45ef239b1e7bc7ee459ef17b91a7bc77a449ef15b1057c4e3de7b7628f7864f8c3de141620f78f328fdde16d62f778bb58ddde3ed627778b858edde11162b7785458cdde161623778aad8f5de18d62d7785a58d5de125625779c5b89c5272ef35b714bbc28b462ef3c7710bbc327c7cef1f2d173bc22b46cef17ef133bc77bc74ef0885153bca344746d3277852d889de7c6e1e5a9e3bc282c58ef0c851a3bc799448ef0b6b1c3bc53ac50ef170b183bc562c40ef164b1fdbc7aac5f6f095b1bdbcecdc4f6f0bf51ddbc5a74576f0a9d19dbc5eb4476f08ed1edbc77bc5b6f0b2d0bf74d6de5a6e25b7864f8e6de141629b786428c6de3cca21b785b58fade2ed62eb78fb58dade2e1626b784458eade15162ab785858cade2ab622b786358f2de16962cb784958d2de4e2a24b78e968e2de100228b78f4e8c2de18e220b785388fcde2c822f378b808dcde10422737964a891a2766f38d7159bc279c666f17bb119bc2eec7a6f2189156b4b4de458e35379d13886224a6f37271c9bc8d4c526f15a3189bc9604426f322518e24f8de2e162e3785458d8de1616263785a58e15a746f3fd7151bc2c2c646f1f0b111bc5c2c786f088b161bc296c686f1e4b121bc26ac7bad38378f4e8a0de10523037860c880de187a1e989febce15c5faf154b1bebc2d2c4faf170b1debc2a2c57af164b19ebc7aac47af1e5b1eebc86245baf2ad71aebcad5c4baf09ef1cebcb40c53af2e1718ebc73ec43af09fb1f6bc5eec5daf157b1b6bc259c4daf1d171d6bc5f9c52e12ad79c6b8cb5e13ce22d78bf38f35e2f762cd78abd8d35e3ff624d784fd8c65a71af15a3146bc909461af1dc3106bc74bc7eaf1d5917abc5d646eaf0ba9054849d5e175217009dabcd80c69212b578bd68b79a66af355711abc26fc7aaf1d8f16abc2ffc7ba935578f4e8955e2ba639578f968a55e5d2e315784ae8855e2f463e5786318b95e2d7e36578bdf8995e48ae3a578b388a95e1616325786458895e2e163c5785458b15e2a96345785658a25a48af3f971c2bc200450af0a71182bc31c440af1cd112b84fe5e3a962f9784458de5e18d62797856887ee2772f09e715cbc779c672f17bb11cbc29ec7b2f096716cbc7a1c7d2d35978e6d8965e3db639978b858a65e3d1622fc98cbc3004432f3d170f384fa5e4d623016974bc59c46d2f3d85134bcd6c4752f1d3b154bc22ec652f170b114bc562c792f154b164bc7b2c692f3f17124bc303c712f160f144bc29c4612f0c71104bc78c441c53f1784008bc5e2ce23717853889c5e18e23b179e6a8ac5e167e33178a9888c5e3c6227d29e8bcdeb45a2f1e511a8bc59444a2f09911c8bc7644522f3d910ec04c45e2ca221178e7a827527c2f15090fe84b85e180236178f388985e6f5a3a179e388a85e3ca232178b288885e460617f09e0bc2eec582f0c7b1a0bc5eec482f0a7b1c0bc279c502f171714b84c05e4e2220179869874627fcf096717f3c5eec6fcf09e713d349f9e18023be78f8a8af9e115233e799638275247cf0c011ef3cbbe413392de785fa8d79e11da1f1c92f3c200473cf167114f3caa9c63cf3ae710f3cb39c7dcf09511773c5dc46dcf1e771373c75dc6c4d3ae78b388ab9e3ee232e7861b88b9e3a6e3ce797138575a59cf16711a73c574c49cf2f671c73c311451cf16f71873c287c41cf0b1f1fb3caeec193d2f679db38dd9e3b1e27678ec28949a76cf1e9d15b3cc59c66cf1d9d11b3c21747acf16ff16b3c22fc6acf1e8512b3c761472cf156f14b3cf19c3e9d31678f4e8859e734e3e678f428b99e3b0a366790938999e50ce3a6785ce8a99e18ba32678b5f8899e399e3c6785688b19e6b9a346785388919e7f36386798428552a50cf3d851833cd6c440cf1d3b1fd3c5c2c5f4f154b1c5d4de9e4312314093d3c568c774f24d30ed14ae9e180233a784ce88e9e13ce3da78ef38b69e2f7635a7853d8969e177629a69cd3c2ffc681529a784b38c69e184e21a78eea8fa9e2baa2ea78f8a8da9e112a26a78fee8ea9e12aa1d809553c829c654f09bf1153c327c794f))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a2a340c211cf5030c472d40c5eecd503087b2540c259ce50315e72940caefcc5031e2304d150a062ba67c81bb00972063dda6c8194fe87992990309c33a40c7844a90309b53240c2c9c890317273c40c7c9cb10308a73440c5eec9103087b3840c29eca103157b3040c745c810315e73f80c7c1cbe030a473780c98349e031ea93b80c77142cb157018f3899c063ff647019f568dcb2f60309c32d80c7844d60309b52580c2c9ce60317272980c229cc60317bb2180c21ecfa03157b2e80c7fecda031d872680c2becea030a472a80cdeb4fc0165018436914062fc2790186149640613a21540b480c2d143cc949018ab182b4ae203154b2880c58acd00161018485904062c160bb2bf00c7844bc0316c51e6e5b8063ca24e0186088c3faec0316712b00c5a24cc0309892300c7624f40336bf044e5680610026a018b38928062ba672018b449480639e262018504908062ea27c01844e970062e026c018579930062a6209ecba00c3064a8031db90fa959006617e2392a200c2674f0031fdd2c00cb4b47fcd6801840c920064bbe0c18b800c58aca0031f2b3000c2dac800317e91fffca67c5fff09590f324dffe2ce227ff8aad8effe16b62bff8b858cffe151623ff852d8f7fe15962dff9b8f822726bff167112ffc556c73ff0b5b14ffc5c2c63ff0a8b10ffc2dac7dff0acb19d04bbfe3ba636ff848389bfe3a2e3aff84a48abfe2fda0bb2997fcd7344bc522ff84fd8f3fe74fe2cff8abd8d3fe3c0624ff8bf389e9a71ff08c5147fc21b4121130ff8600883fe3ce23f7f9e388bdfe2ca2377f84c889dfe3b223da09dbfc594456ff1e5119bfc264446ff0c110ec04f5fe12ce2d7f8eb38d5fe2f76257f853d8e5fe39f6297f86038c65a62ff2cc110bfc568c7cff0967173fcc0846cff17bb133fc73ec632d3a7f8e7d8a9fe13f6327f8bdd889fe2af63c7f84b38b1fe2fce2bbe9a3fc7fec48ff0c071c3fc5eec50ff0a7b183fc279c40ff1d6715df4fefe133a2fbf84bd8defe51a227bf8abd8eefe2e063d5095dfc2674677f27a711dfc5c0c3fb93dbf8fa8873c25b7f155b1adfc2d6c4b7f1f5b1cdfc5c2c537f0a8b18dfc562c437f154b1f5fc2b2c5d7f098b18064dafe2ce226bf8ae98eafe183a2abf84368cafe3f5a22bf9012873c2797f1671165fc574c697f1633125fc79b4717f14f3145fc78243cc930bf8b38882fe2ba63f3f8b158bcfe3c56373f849589cfe2a563b3f8b858acfe1116333f854588cfe3d163d3f8e9d8b4fe1736353f8fb5894fe3cb6393f849d8a4fe3ea6313f8ba9884fe3ac63e3f8b198b8fe11e6363f8a79898fe113a3a3f8f328a8fe3c121e6c991fc59c4447f15d31e1fc58ac587f092b1a1fc54ac487f2ffd1c1fc5c2c507f0a8b181fc7a2c407f30831fefc7e6c5fbf1f6b1befc24ec4fbf0bd31defc7d4c57bf209319efc31cc47bf08731eefc79945bbf089d1aefc762413d925df9ce78200273bf088b14efc31ac177131df91e282a7243bf32df0b384fb7e14b62edf8f2d8db7e2e1626df85458eb7e11962adf85a58c03265bf08cb116fc7a6c79bf30df0e784b37e3ea20a709a6fc7644129124df853d8245a71bf0a090f364a37e624e0a70986fc78c447a520df8e688fd7e14e22f5f84c68dd7e5dc21d4a93afc21b476bf08d10f464ad7e2e221f5899afc274c46bf26270f694f57e3bc2159896afc2c2c6abf0c8b12afc5c2c72bf0a8b14afc296c62bf173b10afc5a747cbf3f1f054e4b97e3a76365f8f2d8b17a4cbf155b1d2fc2d6c54bf170b192fc2a2c44bf0a5b1e2fc5cec58bf169d1a2fc2a7448bf16711c2fc574c50bf14ed182fc73b453a1205f84e18fe7e3b462f9f9712882726f3f167113cfc5824773f1e090acc4ae7e2ce2339f8ac482a42473f08011ecfc59c45b3f1cf11acfcc67c4b3f08cb1ccfc7f047049299f8be48c652633f167110cfc2a447d3f1cf1174fc792c6d3f088b066549a7e13863a9f8f088aa7e54ba329f9cce8768a453f16c31e4fc2db43b692c9f8ec38d27e188e2ecc924fc209466a5389f8b388a27e2ba6309f9ad88a2d2413f0a8b19524fc7e2ce22f1f9c088574a6e3f1eed0e7849c7e6b623b1f8b4e8ac7e6b62331f96e882a72463f16711e8fc2c2c5a3f0c8b1a8fc5c2c4a3f0a8b1c8fc296c523f0acb188fc5a74423f0a9d1f0fc29b452912e1f8484873c26c3f1671130fc574c743f14f1150fc5e14643f1f85110fc2114783f0c45160fc2914683f0b57120fc76dc703f16f7140fc23bc603f081f100fc287c7fdf161f17f7c2c7c6fdf171f13f7c55c477df0b7115f7c5f4c67df1fd311f7c993c7bdf088516f7cf9bc6bdf236f12f7c327c73df1d0b14f7c74e46ddd31ef8638887be14e23eef8a988bbbe29a217009b77c5bbc4ddf39af1d77c95bc55df24ef1977c28b445df152d1e77c24b459df1def1a77cf4942fdd24ef9edd8e3be66de28ef8ef78c3be7ede20ef9d1b85fba7edf1f2d17b7ce5bc6edf1d1713b7c954c76df17bb15b7c7e4c70a1336f845688eea46df0a0b1eb7cae3c5adf1e651ab7ca2142ab5256f907287f1a72df1f2d14b7cdc9c62df30e110b7ccbe464053e6f8f4e8b9be7d9e366f9417899be193e3a6f8e858a9be7b76326f8b77889be695e3c6f98d78b1be1616346f84c5891be2e16386f8ac58a1be2c56306f85b5881be3eb63faf840c8bebe3cca37af8eae89ebe2f523baf8e978aebe147233af90c388ebe414e3daf8ef78b6be3e5a35af8bf7896be746e39af84bd8a6be56023c1698d7c74e4435f2e2f1f57c30645d5f08191b57c8abc4d5f155b1d57c5c2c555f154b1957c2dac445d22af84008f2be79861e9c9657c259c3fb934af8e9c892be425e38af85858a2be3e1630af8b85882be11163f2f8b158bcbe3e56372f85b589cbe14b63b2f8f258acbe1356332f9c1b88cbe3cca3d2f8f678b4be430e352f9bba894be3bde392f90538a4be3e5a312f9eeb85fba425f0a291f17c30645c5f092b1b17c54ac4c5f0a8b1d17c7a2c545f1f6b1917c5d2c445f1e651e17c861c585f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f52688c2a9cea231ea72a88c21ecca23157b2288c2e1cf22309473450564463c96691184d590b0292234fe13888d3844a22309e73088c2f9c822317bb3f08c79ecbc231ffb3708c571cb7c14e1194538774aec231cfb2b08c27eccc2317bb2308c55ecf42309672d08c745cd42317e72508d058452e172119e0b948467eea6211ba08908462f767c118e7d9704613ce6c11970b9304672ca2970ba08c7feca8231d173208cb85c8823299d14b85e0463b4a58118fd29a04614ca340aa408c7994e0233d852808c2dacc02336df0fb5500463ce27fe185c897f863e4a63c0b7f0c2f64bbc14fe18e8b9df86112e57e18bdd99f862af647e18f639ef862c0e5be19bd687792d7c30cc525f0c2314e7c31e6d139e54f862ec662e0b1f0c5eec87c31cfb37005f7862cda089caef0c2094f2c16de184e2937863bc60978baf0c574cabc30cc532f0c23148bc316333cf0c79b46ffd59e18eae9a78611c61f52a4f0c54ece3c361e128f0c562c3e9561e195e98da4a83c35a613f70d4184bdc341613770ce3449dc31d173b70cfc34d8c156e18e8599b863d061cd2a370c585cf5c309172d70c5eecd5c30a7b2570c2eece5c31ffb2970c5bec9b4162e1847190b862c667ce18a8987572b9c31ff13670c222499c357613a70c55b4a9c31f533270c538c3d7d44e185dd9e38618f658e18bdd9a38614f648e18e7d9c386180e50e19bd69b802c1c308b11eb0503863c767f61abb097d8615166f618ea48da229ec30b233bb0c2e4440d957618b3899d86147647618f1d9ed862e165b6185459ad8611964b618fb59cd867fc233a0a9b0c2a1cc6c31e8721b0c5eecfac30a7b2eb0c2eecdac31ffb26b0c5bec632d7561846087942aac316c104d459586164e4561af3085c9af2c31e652cb0cf614d2c31f6b24b0c8524717571618600945862e4261618f108246282c3099d3f30c540cb7415e618bdd9b98610f64e618af39e182ecc31cfb2b30c27ecccc317bb2330c55ecf4c317e73c305698612ce6a618eb3929862ece72618bdd9498614f662618abd9098639f67c6186039718612f677a0b630c5c5c98c308973a30c29eca8c3157b3230c31ec88c316073bd05e18612ce58618e8b9a1867c0257a0a430c5394e0c32bad1bd65418613ce60618bf3901862f767fa18abd97e8617766fa18ffd93e8613f677a19fba8c65aaf43099d33d0c268c8f431da33dd0c7df4b74308830fee5ae8612ce4ba18eb39ce862ece53a18bdd98e8614f643a18abd9f68639f65da186039b68612f64da19fba8b85aeb430c012ad0c2674cb431fff22d0c7b24f34309c92cd0c5724d3430a8f24d0c203ce34314f728d0c73dcc3431e1120d0c2e44fd4309c32f50c2c8cdd430c592750c7b64ed433c65042355a86180266a18f3891a86133a7aa18ee996a863f226aa18bc892a862fe272a18ec094a867dba62a18a8890a862cb27ca18554972862d826ca18fee93286136a74a1914f952863eea64a185d9912862fe678a18b29962863b260b84b450c7c6491430b911fee5c2863c2250a184e198286593a7740a050c574cfe43162b2f90c54acde43170b2790c7a2cee431d3b2b90c24ecce431f532390c5d4cf6430b132d90c7c4cd64316332590c758c5ff97321b0808774aa6431e713190c774c86431f253e90c2294ba4317f13690c7fec9a4316073a90c5eecaa43157b3290c279c8a4308973c90cd9941345592186009a48614a249218b289c4863a8251219cd6984862a42412196f29f8865c5a5e218f239b8863d864e21843d9d886a6825621849387f52cc430c012310dc084f4430a512d10c5944d4431d412510ce6b4e44315212910d60845bc96221860090886d782099cbe10c7fec2fe15c218550827d2d84370212610c2944e84316512a10c2044c84339ad2210c23a4f04337252c10cb8b4d04316472410c5e64740570218e7d940863df6602184fd900865d5a7fc18bdd97f063cf66fc18abd93f063b8a77c18ffd95f062c8e67c18e8b91f062b8e7bc18bf396f067c6a260cb5e0df7049783764139e0c2054a7830a153d8058f062fe243c18b0882942fb830c012ee0c2674db83764126e0c2054eb830a152ae0c2a04cb8308dd2640517062eca79c18e72967063dca69c18af2927065d5a0a50b8e0c5ea43ab951c18ebe87572c3831fad20e0cbc1411397ec1840097b062ba66ec1b96093b06cd8276c18b1995b062da22e3cb360c20048d8315d33d60df304b58314ed3560c5b8495832e3d0b195cb062ce252c1b0608574ac58348c10b3850b0615221f58be60c59c4b98315d33660c53b499831ced3a60c58cca9831d3b3260c22ec8983170b3c60c562cb18309cb3460c7b2c5c3d48c184659c3063f9650c185c4873c2c18314ed2060c73b477217f418ffd97d0668fe6f418bdd93d063c0637e6bba0c7844ae83764133a0c53948e8337ad3da0c7fecb6832bad35a0c5eec96830b2339a0c279c13455341860098d063ce243418ee99f5063a425d4184909b50613ea4d4185539d5062d4e5541843d995063cf6454184039e506162e59418e839a5062fe2494185d99c5062fda5141865282522c2831e8904f65050610027e418585979063d566e418b809390617520b58bb20c2674ac8309c33320c78448c835d813d20dd104b48376813520c29449483269f3920c788ca4830b233120c73ec84830afb3e20d1004b88317bb3620c21ec98830abd164f5d106133a544185c8991063b224441b3c09e1064f4e584184d19a1063c464841847a9c10688025041865e98106157a404184da9fe06164e5f8184539be062f764f818abd9de063b0e578185238bb32cf031e7123c0c279cf70315e72dc0c5eecd703087b25c0c7fece7031d8729c0c311cc70317f121c0c2264fb0315c5052c5760618026d818f389360645fe7581a3409560614a265818f28916061722798184c8966063b2269819cd6926061682718196b69460618b261818ae29060611327e818bf897a063f0e6e818f3d8281a9d0324e3191f5da06138656818f0899a06733a) (ReplayFast.packedGroup 6 0x2b8f2104c7d6cf813158b2e04c262c66d16c09ae789302666d27409b3f895026161664098b85910262ba678098fff960263e5668098f0d920263b367009852d9402613b66009851d900262fea7ff18fa997fc62d3a6ff1843993fc63cda77f18ba195fc62f92379eb3f8c59c48fe31e9d3df8c574cb7e31fff35f8d1bc497e31f5339f8c5d4ca7e30b6331f8d3bc487e3170b3ef8c786cbbe30a5b36f8d64c49be317f53af8c23ccabe3169d32f8c58cc8be32e093cf8c2cecb3e3173b34f8c589493e3158938f8c222ca3e30a8b30f8c26ac83e30b5b3f78c7574bde317a93778c79f43eb14ef18f4e9dbc62ba656f18aad99bc63a7642e0a378c7ffcf5e30a3b2d78c78ecd5e3170b2578c2a2ce5e308cb2978c74ecc5e3091b2178c796cf9e317f510af573c666d26cf18ae9933c6161674f18645953c62e1664f18545913c616d678f18ecd963c614b668f1851d923c62e7670f18fa9943c62ea660f18eb1903c63ec67f718b1997dc6797e6f718479822729ee31d392bb85ddc64eae17e8abb8d41c4cee309c323b8d99c4f6e31cf72db8c5f64d6e3437125b8c2d24e6e3657129b8c2ff4c6e36d710ed150dc639ca7d719f00975c65e3a0858b6b8c579c9ae3087b3ab8c311caae31e11062c595c6100245718f4e9e5c664c65971bb389a5c649c64971991f9c5c618325171840c985c62f52417185d49f9c63aba5e718fad9b9c62b164e7184c58966aece308012b38d71c43d3966718591919c6cf627a7184d1969c613ce6a718af3929c62f767271843d949c62c8e62718623909c62db27c7184b282162b8e330bf3638c306498e308193a38c2cf4a8e316293238c2ea4767944718f4e9e1c649c65871991f9a1c6103248718bd49c1c65b7e1d5ca838c53dcc0e31fd92038d3ec4ff630a8b2fd8c2b2cdf633fe12bd853ec616b677b195c78c84aaf6342b12dd859ec62eca47b19f009eec6782a16d8add8dcec4d76324e325d8cc8fc4bc573b195c794ec62ffa63b18aad90ec63ab67db185ad976c63eb66db1993e936c62e1675b18445956c6151665b18ac5916c62a9679b18ecd966c614b669b1842d926c6159671b18b9d946c6131661b18538906c618e27eb1baf097ac6b402236eb758d3a449d636ab13b58cf8049c2156b1990999ac6151646b185659eac67fc25ab1a15898ac2d56317e72558d1a44e563157b2958c7644558162b1a7408a44a85631ffd3e58cb7f4c8015cb190c48577ad9630c012658c2674e9631dd32a58d3a44c9636e012258d1384f1633e012c58c73ecd1630afb2458c5bece16309fb2858c310cc1630a432058c590cfe631e432f98c5d74de631cdd2798c7bfcee6317bb2b98c21ecce630a7b2398c55ecf6631ffb2d98c591cd6630ca72598c311ce66317272998c2b9cc66317e72198d2284fa6338f52e98c26bcda630bfd2698c760cea6364512a98c27d4ca631f552298c2954f263237f04da564c63ffe69318f0d924c614b63c8cb898c21cc797d51318600984c6180a413185029f8c6114216e8af18c3004dc631e712718c2674ec631dd32b18dee44cc630bdd2318c298cf46316632d18c798cd46309632518c2acce4631cff2918c7d74c4630add2118c5ffcf86350612e18dd144d8636e012618d1384e86353612a18c73ecc8630afb2218c5becf06317bb2c18c21ecd0630a7b2418c7fece06308872818c761cc0631f472018c329cffa317a72fe8c799cdfa31dfb27e8c781cefa317072be8c311ccfa3174723e8c5c9cf7a30ba72de8c309cd7a30c6725e8d5544e7a317df29e8c260cc7a3151921e8c7464fba31f052ee8c56a4dba30bc926e8d0744eba322152ae8cb7c4cba3089922e8c5b04f3a317152ce8cfc74d3a309a924e8ce774e3a31fd128e8c5844c3a30b090ada5074618027ed18f3897b463d3a6ed1840e93b46128676d18f9195b46138666d1849791b469ec27ad18ed796b4617b26ad1a6a892b463b0272d18f7494b46170262d1860890b4615827cd18b6097346140a6cd18f5a9334613aa74d185a29534610aa64d18fdf91346faa278d18bf8963463fda68d18ff892346b9c270d18ab6943462bea60d1abb0903463d7e7f51858897d4629c66f5185a993d4618fa77518e8995d46b6a267518b8591d4618967b518f958f57ab6a3167135a8c7ffc96a308cb39a8c7aaca6a31ddb31a8c73c486a30c2313de5f5463ce25d518ec89b546189215f4a6a8c3004eaa309912e1055546aca265518bef9154618027951840e96546130669518a8c925462baa715184ea94546112a61518b8a905462e6a7e518ec097946155a6e518f5193946114276518bba830b2aca30c013328c20748ca30b753d28c5f7cb4a30a553528c215494a309833928c7604a4a31d193128c7a8c84a30ac13e28c5b04b8a308b53628c775498a3164d05565d1462cc217deaa28cc6f43e9564518600911463ce278518ec896146132268518bf8921463b0270518ff8941462c226051852c90146136a7f91851797e463d2a6f9185ec93e46197e779185a295e463e0a67918a7191e46aec21f52bdc8c774cb723639135c8d078497230bb339c8d3a44a72316610ffb58e46133a43918ee99f6462bba5d9186219b64614864d91a8309d6463d46559184c18577acb231ded0f7a516462ca279919e388fab2b3230b2334c8c2e44932309f538c8c329ca3230aa730c8c5eec8323087b3f48c73ecbd23080720085ba462e4e16b4a748c745ced2358912b48c5eeccd231cfb1e3851a463ce27a9184f396a462fce6a918bdd92a462af672918ffd94a4613f662919e3885fc285231e513e48cbc342e4d5c918b389b24614e24c919e6a8e37ae92316712a48c574cc92316332248c21ccf1236141044e562463ce268918e8b92246112e70918bdd942462af660918e7d902462c0e7f119f5685942be2315d33788c28ec9e231e3b3b88d0384ae2357613388c5c2c8e230a8b3d88c7894b62316253588c7e6c96231d3b3988c796ca62309ed3188df7842c6543118a91884d2fa230b232e88c2e44da23))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6be9856f92fa613da73e99ac794fa639e663e98f4290fa676820a6ebef4c2004bbd3167136f4c574c9bd317ad3af4cfb54abd321bd32f4c5a748bd3089d3cf4d8ba4b3d308cb34f4c332c93d30acb38f4c5c2ca3d3088b30f4c2a2c83d3154b3f74c26acbdd30c8b3774c29c49dd30c713b74ce15cadd31cd13374c23448dd31e893d74c5c04b5d309ed3574c8e7c95d30ba93974c7894a5d31cf30fac58ba69ed242e98aa59f3a63a965ce98b859b3a611164ce98e8d9d3a63a7654e9864d993a6157644e9b4749e3a6543a58e9856887a32d1d316712474c574ce1d314ed2874c73b4c1d316332074c73c4fed32bf12fb4c2344ded30c350ac653da62ce27769853895da618e2676984688f7428ed316713db4c574cb6d33ed535b4c5a7496d3089d39b4c7db4a6d36e6931b4c7cb486d31d9f3eb4ce95cbad314ed36b4c73b49ad338573ab4c552caad31d4b32b4c5c2c8ad3088b3cb4c232cb2d31d3b34b4c572c92d30abb38b4c73c4a2d3163330b4c234482d30ac53f34cafc4bcd3163504845b9a63ce24e698ee99d9a62daa56698fe3999a6184e466985139e9a62f765a69853d9a9a63cf64a6985fd9c9a6194e52698bd3989a63a2e4269ab809f1a63bce5c698a8b9b1a62dea4c6985789d1a63fe254698ed1991a62a46446985d99e1a62f6658698b399a1a6e582486984e99c1a63b3e50698f42981a6156217cca034c22b4ff531dd32fd4c5b54df531fc727d4c209cef530c272bd4c289ccf5317bb23d4c21ecf7530a7b2dd4c79ecd7531d1725d4c2e9ce7531ee729d4c779cc753151721d4d96a4fb530ae52ed4c78e4db5309d326d4c578ceb530bb32ad4c570c5e7965a98ee9916a63b4679a98ad1966a67c2a2f40b4d4d74a493530bf538d4d18a4a3536ca930d4c2a2c83530acb3f54c796cbd5352a93754cae3c9d53155b3b54c7d6cad53170b3354c562c8d53154b175f5eaa6165a5aa9842a9aaa644124aa99c6e82f32e553218918cb54aa63ea662a9ba2490aa6647e7ca9860c972a6fd120818b654c2d6c99531e3b26945d2a6dc5254a98eea992a63f8e44a98bdd9e2a6177658a98ffd8c65ad1530bbb2454c25ece15317bb2854c55ecc1531fc72054c5d9c54917f29b71487942be5326d13794ddca49e53722918cb5dca63ff65729860399ca62c0e47298bdd9eca614f65b298abd9aca613ce4b298eb39cca6112e38d0a994c2d94c65337ad2194c7814fa532c650403574a65fea6d299d5a934a6571e1f52ba94c79c4aa536e293294c9a2c8a531e513c94c5944b25317bb3494c2844925316913e105c4a618f651299dea8ddd2c2530c012094c5754fc5331292f14c7c8450016e298e7d938a62df676298bdd958a614f6662985dd880ca8c5315a13be45e8a63ab25a298fb9858cad4530c272514c29ec2df572298e7d948a613f662298bdd908a62af67c2985dd970a63a2e6c298bf3930a67c02317eba14c7944a85316513214c2844885309913c14c7644a051582986009a0a62baa482995249c0a614aa2800a814c3004c0533da10f38500a6165a2d24bfe4c3004bf93099d37e4c20549f930c1504ea5df26100257c98f4e99f262ba647c9b1649ef26571e5bc98fa99af2614764bc98b1d9cf263c7653c9849d98f265fea43c98b859f72611165dc985459b7263d164dc985859d726119655c98fe5997263a5645c98f559e7263b5659c98e8d9a7263d3649c98eed9c7263a7651c9863598726157641c98f2d9fb262a565ec98b809bb2617824ec98ee09db262b8256c98be099b263fd246c9aea49eb26ac925ac9844e9ab263aba4ac9bca49cb26b89252c9951e8fd8ac59308012164c574cf9931fff2e64c556cd9931d5b2664c2d6ce9931f5b2a64cead4c993170b2264c222cf1930a8b2c64c562cd1930a5b2464c28ece1930cbb2864c20acc19309ab2064c2f6cfe930acb2fa4c2cacde93173b27a4c262cee931f532ba4c2d4cce93170123a4c5ff4f6930be92da4c7704d69315c125a4d7524e693089d29a4d5524c69308f321a4c2c64fa930c2305ac575262ce26d49860e9352614da75499fe494302aa9315d332a4c22748a935c491d485e5263d3a5949858c9a52676d24949a0a09c526470251498b52985263cfa4149859c9f926aec25e498fdc9b926be224e498f689d9263fea0accab24c7a74cc931fff2324c5674f49308292d24c2c64d4933b692524d0504e4931e25061154926169262498ffb9092698927c4996df8ae3ab8930cc53624c2d0c14e54c49b0249ee22e89308012a24c28ecc893093b2224c5c2cf0931e8b2c24c2c2cd093152b2424c3064e09308192824c58a44ead6049b4f09012614767f89849d97e262a766f898b8593e263d1677898ac595e26161667898a9591e263e966800bdc4c938cb713323f35c4c30649713081939c4dfa24a7131cf731c4c28e487130b233ec4d9ec4bb13660936c4c2e449b13243d3ac4c591cab131e4732c4c251c8b1317bb3cc4c21ecb313157b34c4c279c9313092738c4c7a9ca313242530c4c7f54831314d504fa5fa2610025e89b0b887a72dd13080f2744d6a24ed131d392b44dea24aee16689a7b891a263d426508bd44c7a84e5115a898eec9aa263fb24a898bec9d682e51308012944c7a74c5131fff2144d9424f91315492e44c7524d91315a52644cff84e91308cb2a44c332cc9130acb2244c7b2cf1131d392c44d9824d113170b2444c222ce1130a8b2844c562cc11362092044c73dcfe131e1b2f84c766cde130a5b2784c28ecee1309ab2b84c2d6cce1308bb2384c5fd4f6131f532d84c5d4cd6137d092584c7574e6131d7d2984c79f4c6131f592184c5704b2217d098ae9974263ec66d098eb1934263cda75098b199542611e6171cb284c74e48a1362093c84dd824b21314f73484c270c92131e113884c3164a21308473084c311c821317bb3f04c21ecbc131ffb3704c2bec9c1337ad0f285d826d81256098e7b9982617224609921e9e8262c8e5a098f239a8262f764a09843d9c82639f652098403880f2c413) (ReplayFast.packedGroup 6 0x1dd5237cc5754f5f31ed32d7cc2a54d5f30afd257cc7604e5f31e55297cc2a84c5f30ca13e1c50be643121eeebe7cc270cb9f31e1112ae5b3e680f21dd2a67cc3004e9f3099d2a7cc574cc9f31dd3227cd11e4f1f369b92c7cc5e14d1f30bb7247cc7bdce1f30c1f287cc787cc1f31f1f207cc2cccfef30cb32fbcc313cdef309cf27bcc22e4eef30b452bbcd7ae4cef3096723bcc559cf6f378b92dbcc8c74d6f317bb25bcc21ece6f30b2f29bcc2f24c6f31cfb21bcc2a1cfaf30b272ebcc5b9cdaf309e726bcc585ceaf30c872abcc2f64caf3170522bcc5464f2f31da32cbcc568cd2f309d324bcca314e2f315a928bcc5bf4c2f3094320bcc26f4fcf31dc32f3cc558cdcf31f01273cc2304ecf316c12b3cc570cccf31ee9233cc3144f4f315792d3cc2c44d4f308f5253cc7ad4e4f30bad293cd51e4c4f30a8b213cc56acf8f3173b2e3cc5aecd8f31f59263ccd6c4e8f30a73151e551e61756647985358e21288f33f753c3cc313c75a55879a83c9a1e6431248798f6f9c1e63dde3ad2a83cc774cc0f35fb9203cc76ccd3717fb98f0f97ca2bf73099d37dcc774c9f736fd93bdcc2cccaf735db933dcdf6e48f731eef3ddcc768cb773096735dcc5eec97731fc739dcc5b9ca7731dd531dcc91c487731ebd0ae15f6e69b725db991a99b6e648661eeea6dcc568ceb7320612adcc585ccb7317bb22dcc745cf373362b2cdcc7bbc62fd69b98ee9926e6117271b9b7ec946e6106e61b98459906e63a727eb9b69c87b7abd733491375cc5eec9d730c173b5cdf2e4ad730a7b335cc779c8d731da33d5cc568cb5732061355cc785c95731517395cc21eca5731e7b315cc5c1c85730987381c5f2e6133a5cb98f439b2e6122e4cb98a8c9d2e63da654b996b0992e6595244b984fe8554af1730c012c5cc259cd173231d245cc5eece1731cfb285cc2a1cc17309e7205cc585cfe7315192f9cc568cde7328c5279cc7364ee7308c1062855ce639f6673984fd91ce62f767b398abd96ce612ce6b398bf38910296730bbb399cc25eca67317bb319cc55ec867309e73e9cc585cba7317671f945b4e618024d3984ce9d4e6744e553990c4994e65d1645398ad19e4e66c5659398bdd9a4e63f8e49398b0b9c4e64d1651399fc3984e62baa41398eea9f8e63da65e3985b29b8e62ace4e3985b39d8e615fa5639854a998e610f646398f3d9e8e63b025a3984639a8e6142e4a398ea39c8e63caa52398550988e6194242398b9c9f0e6100a1552ae1cc73ecd87316fb261cc5eece8730a7b2a1cc259cc873091716b0510e644820c00bc1cc3004b0731e71341cc7d84907308e106285c0e6133a50399fba980e63a32403994c88c612ffb329692fecc8c7c7dbd6fd98e9c8eb4a9fb335cd3becce66cafb373d933ecc2f3c8fb30b453decc5f24b7b3299f35ecd204497b309590bf45cf663b4a53d98fd28d02ac7b30c53060250f663a722d36beecc78e44a6d5dd9843d85c1adbb31e9d26ecc2d14ebb33ff92aecda764cbb327f922ecc5ea4f3b329132cecc28f43ab969d99a02927662f9271d985a294766167261d98f32907662f727ed994ca85daabdb30827376cc56549db3087b05e35db662ce256d9bef499b66141e46d984569eb66d0b25ad9bcac9ab6615ee4ad98f429cb669ab252d98aa598b663a9642d985a59f3662e965cd98b859b36611164cd985459d3663d1654d9858599366119644d98f559e3663b5658d98aad9a3663a7648d986359c3663ed650d98a959836639e240d9859c9fd662c4a5f598f329bd66fab27758a7accb0a43cf17759840095d663d3a67598ae991d663e8a7b59843c96d662c666b59851492d66185273598eae94d662e0263598bd490d662f862b5ebeacc2004bab314d136acc7ae4eee14d5985389d56618e2555986189956688b245598b859a562f2b31da92cacc2094933169598400925662ce271598f4e94566d8b261598e7890566473e7e5986659796615966e598b6593966111676598545959663d16665984d59196619167a598b9596966e2026a59bff49296629a272598b8094966175262599342909664e6a7c59858c9716610fa0b58b62cc58c498b32bd33a2cc2bdca8b33af9322cd61643da5445985859e16611962894ac2ccdcd42c0968598b389216612e2705985369416659be60598ae9901662a967f998ea597e6616966f998b8593e6611167799854595e662c9667998e9591e663d567b998e9d96e662b966b99855d92e663cb67399972494e662d3a6399844e90e663ea27d99858c9766682d26d998b19936663c4a75998e798fd5aab33080132ccc29c48b33292d06385e6662ce259998aa59a66616d620aca4ccd3a64e333170b28ccc552cc333162b20ccc2dacfd330a712f4cc5fa4dd331eb90f3253a662ce27699846595a663cd666998e7891a662c627a9996b496a666b9a6a99aef092a66197217e8b94cc8624be5152998b3898a66d632429984b89f26614da5c998b4e9b266113a4c99966f9d2662ba654998aa5992663a9644998b859e266111658998b259a2663a5648998f559c2663f3650998e9d982662b964099855d9fc665c925f198fa89bc6616324f19a0b49dc662c6657198f1299c6629da47198e799ec663ab25b199bab96fa2d6331671258cc7a74e6331cf1298cc5894c6336119218cc2b7cfa332bd32e8cc78c4da331ced268cc552cea33170b2a8cc7bacca331d1b228cc7a6cf23362c12c8cc7fd4d23308cd248cc5c44e23330df288cc55f42f2961198b9690466afd27e198537978662c626e198ed4938666b9a7619aef09586618e266198bf4918662a967a19865c968662e166a198f358b5a2943308cb390cc332ca4330acb310cc5b2c8433170b3e0cc222cb8330a8b360cc7a2c9833154b3a0cc26aca8330c8b320cc5cac883308013c0cc29c4b0330c71340cc7d4490337fe9380cc29bca0331e85300ccd63c80333eef056f5ffa62c625fe98ed49bfa6104a4fe99a029dfa6473e3b28abf4c7a14cfd3330523f4cdc9cf7d33329166056fa62ba6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x234d23b2c2e646d997b658f3896d963ba66b658bec92d963fb27365845794d96179e6365aa3290d966f5a7d65b3329759612ca6d658f9293596114a75658bf895596176665658508915963d867965b0b29659612ce69658bdd92596108e7165852c9459629b23becb0b2d3a1482cb38d13f32d5ce4bccb15e73732c29449ccb087b3b32c2364accb0c4712b45999684ca4665a7429e99671a25a6584f39a99617ce4a658bdd9c9963cf652658b4b989962b8e7a44a132c259cf8cb15672e32c5eecd8cb087b2632c7b1ce8cb1e973d22551963ff664658603911962f767865853d9619613ce68658eb3921969d0a2cc0b832dde94a0cb1ffb3032c301c80cb17bb3fd2c29ecbf4b09e737d2c759c9f4b4e851c685de96e14a57a585fe99e963c0647a5a7429ee9612ce5ba58ab39ae9616ce4ba58bb39ce962f7653a5843d98e963cf643a58abd9f69639f65da58f639b696190e4da584639d6963d2e55a58ea39969612f645a585a49e696bd4a59a58f508c65ad34b336924d2c54b4e34b0c8b28d2cf614c34b0a8b20d2c7694fd4b0acb16af57a968d4a6ea58e6f93a962e5a76a59bd695a963bca66a58ea290d128d4b152d3d52c2214b54b36fd3552cdeb4954b1e713952c774ca54b1de53152c7514854b45253e52da294b94b1ec53652c5b14994b09c53a52c5fc4a94b0bcf3252c2ecc894b0c893c52ce04cb14b17731ec95a296b88a4a44a452c2c8c2db170a5b1a29429639be60a585a490296dc4a7f25bc9297c9671a26f2584f393c9617ce77258bdd95c963cf667258b4b91c962b8e7b258ee996c966f5a6b25ac8292c963bca73258a918d702a64b15d33192d1494864b169d3e92c2a74ba4b1fad3692c80749a4b37093a92c5c2caa4b2e093292c2dac4ca145258ed28f752f24b09672c92c5eecd24b1ec72492c279ce24b1da32892c568cc24b1dd32092cdeb4fc4b1de52f12c75cc5e816e258ee993896160a7625bfa295896145a6625856891896818a7a2596df968966dfa6a25b9ec9289614e272258aa5948963a96622585a5908962e167c2584459709615166c258585930963a5674258f55950963b5664258635910963ed67825b6e296096179e6825b3e29209612ce70258bdd9409613ce60258ff3900962c2e7fc58ed197f163d866fc5856193f16176677c58f0995f1617261cd2b3e2dc7148f8b65c53de2c2f9cb78b1e7b37085af162ce24bc58f329cf164d2a53c5bb0098f16457a43c58e789f71618525dc5843689422db8b17c926e2c2d14eb8b22bd2ae2c5b8c18f165c58ed1917162b4679c592c096716128669c599a0927169fb208aeb8e2c2004a38b1e7130e2c7a74838b1dd33f62c7514bd8b14e53762c79949d8b26953b62c7574ad8b22bd3362cf0b48d8b0c293d62c2f3cb58b0b193562c5c04958b25813962c5714a58b1dc53162c31a4858b09e73e62c2f9cb98b17f13662c2ecc998b08193a62c5eeca98b1e7b3262c2e4c898b0bed3c62c21f4b18b08873462c551c918b1f473862c5a5ca18b15c73062d70142fe540c58f5097ca2fe8b1dd32fa2d2d14de8b096727a2c5eecee8b1ec72ba2c7f9cce8b161723a2ce694f68b09d32da2c784cd68b09732df052d1661c27345848b94d1614f63570b1a2c5cb4a009434585fe9f5163d065d459afc9b5163c064d45a7429d516110a554584b3995162ace45458eb39e51616ce59458bdd9a51610f64945853d9c5163cf651458f63985162c2e414586439f916118e5e458f4b9b916180e4e458b8b9d9163a8e5645b64299916b88a4645a5229e9162fb25a458fec9a916c30a08aea522dc214e48b27f92922c22bcc48b0c192122db414f88b17c905e757116134a6c458ed2931162ce274458ae9951162e726445bac2911163cb27845b68296116179e68458be49211664267045860c94116151660458b15901163c567f858a9597e1615966f85859593e16195677858fb595e162e7667858b8591e1611167b858f4596e162e326b858ed592e1618d673858ba594e16533e638599ca90e1639e27d85861297616124a6d859942936163f661632bac2c22bcab0b5c8532c2c209414dd458597de9e6162b525985841e9a61640823c02a4c2c3004e30b0b4128c2c75042cb16185b68282f3a830b27f93f42cf61447355e8585d99ba1617264310a742ccd44133976858ee995a162c2e66858f0b91a162f767a85843d96a163a2e6a85862392a164ad20bb2b942c774ca50b17253142c314c850b0bb33e42c578c15a55c858629944c2d90b1dd32642c5f8ce90b0ad32a42c2e4cc90b0bb32242c2714b7c1788584c59621610d268858ac5922163eb61d5cb842c2004a10b3d853042c9fe4810b0c193f82c2064be0b0c2913ab5bc1657c60bb2a782c2d14ee0b27f91c0955c163b520818b382c25b48e0b15e314b15ec163ce25b058ee99ac16da0a4b0584b29cc16114a53058f9298c16176643058bf89f4162bc65d058f618c522da0b1e712682c774cea0b1de52a82c5714ca0b1dc52282c5fc4f20b3f9505d9564163ce269058ee9924163bca71058f6294416138a304cb082c3004820b099d3f02c5464bc0b1d193702c75a49c0b15691ed85d81613a656058f699981613fa3e08a302dae84e4217a0584e19dd02b40b15d33502c5a74940b0a9d3902c7eb447c152059ad8988162ba642058b4e9f0164aea0a9cae02c774cd80b0b932602c588ce80b0bf32a02c748cc80b1de52202c22bcf00b16c52c02c5f64d00b249f2402c5ce4e00b5131053754016967243f8b002c3004800b1d4117965ffe6133a5ff98b5e9bfe63d7a3244a7fcc279ceff34c390ef355fe63baa67f9854a960a28ff31e713dfcc774cb7f31e4535fcc251497f30cb33cfc5cfe6133a53f9854398fe62dce3384a1fcc79c4fbf31dd32efcd61e4dbf36cf926fcdf764ebf31e452afcc2514cbf30cb322fcd0be4f3f30c012cfcc2674d3f31eef24fcd76e4e3f33dd328fcc568cc3f3096720fcc559cfdf317bb2f7cc21ecddf31fc7277cc585cedf308c72b7cc285ccdf3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdd3cbac5ecc6239597584009a5d62ce249758ffd9c5d6100e51758603985d62f764175843d9f9d614f65e758b0b9b9d63d2e4e758eb39d9d69d6a56758e78999d63ea24675ba3a9e9d63a765a758b9d9a9d62e164a7585459c9d62a9652758435989d616d6427586459f1d617565c758fd89b1d6672a4c7584988966ae8eb15d32a3ac774cc8eb1633223ac5eccbd097875a03a961d63ff668758603921d62f767075853d941d613ce60758eb38e34280eb16713fdac79c4bf6b7f3537dac5a949f6b0a253bdac3094af6b082533dac22bc8f6b24253ddac279cb76b15e735dac779c976b17e739dac5eeca76b087b31dac29ec876b157b3edac2eecbb6b1d8736dac591c9b6b09673adac5a5cab6b0c4732dac245c8b6b09fb3cdad3ad4b36b1cf134dac7fc4936b17f138dac3004a36b159130dac5944836b0a513f5ad3f54bd6b1d41375ac7c644bc94eb584ce9dad62ba656b58ee999ad6119646b585659ead63d965ab58b859aad615164ab58ac59cad62a9652b58b1598ad610d642b586459f2d617565cb5845d9b2d671764cb5bd2a9d2d64d2a54b58b19992d6145a44b58a969e2d65f7a58b58bd99a2d639be48b58fde9c2d6176650b58fee982d6172640b585f18534afe6b6f352f9ad88d4115d6f358b3893cd62ba677358ed495cd6680a6735a42a91cd6946a7b358b0e96cd6163a6b35ae9a92cd62fd273358b1594cd64ff263358b8590cd62e8a7d358fa299e52ba6b0801369ac7a749a6b0a293a9ac30a4aa6b2fbd329ac31f48a6b087d3c9ad58d4b26b1745349ac7d14926b1eb9389ac32e4a26b333d309acd7dc826b170b3f1ac25acbc6b154b371ac222c9c6b1fb13b1ac7c2c625956358400998d67b0a46358f329e8d62e025a3585b59a8d612623b5ca51adcf64e46b4999291ac5d149021623584ce908d6f7aa7c35bd2a970d6484a6c3584f3930d62bce74358bf3950d62f766435843d910d62af6783585dd960d62c8e683584b3920d62d2e70358623940d613f66035b7ea900d6179e7fd59ffc97f56785a4584b7ead10e49fab1dd33bead7a14afab0c0133eac7b0c8fab49851ef25ef562ce25bd58f389af562c564bd59ae69cf564ff253d58b8598f562c3a43d58ba29f756168a5dd584659b75639e24dd585e79d756191255d58b1899756ae7240d4a2eac59c4f3ab1e712ceac2ff4d3ab4e8524eac234ce3ab096728eac559cc3ab1d6720eac5eecfdab087b2f6ac29ecddab1cfb276ac325cedab15072b6ac301ccdab4855236ac22bcf5ab7a552d6ac58acd5ab092b256ac54ace5ab35cd296ac5c2cc5ab0a8b216ac7a2cf9ab08cb2e6ac74ecd9ab1e5b266ac5d2ce9ab35b12a6adb554c9ab161d226ad3d54f1ab4f052c6ad0614d1ab0bcf246ac5d14e1ab1cf1286ac3224c1ab1631206ac5fc4feab62c12faac2844deab0b11052853d562ce277558f3895d562ba667558ee991d56144a7b55861296d562c666b558e7892d562f6673558ff894d563ea2635585d990d562fe27d558fd89755617da5e54b6aac59c49aab1e713aaac574caaab4e5532aac28948aab0c253caac58ccb2ab1cf134aac59b492ab1ff138aac7d44a2ab0c9d30aac5fc482ab1fb13f2ac7db4bcab1591372ac30c412914e55a7829d956830a565585e7999562e8a46558fa294952f4ab1e9d2d2ac3064d4ab0819252ac8e6ce4ab0a293c42549562ba662558ee9909562c567c558495971562e166c558545931563a767455993a951563cb664558b1991156193a78558bb996156175a6855981282eca90ab1671382ac574ca0ab0825302ac76a480ab34053fcad0614bf2b081937cac5d149f2b1f453bcac58acaf2b170b33cac232c8f2b1d2b3dcac7aacb72b1e6b35cac74ec972b1cf139cac2c64a72b163331cac58c4872b1d593ecac7dcc2bf15d9584429b656f6ca4d95b8329d6563f8a559584b29965616ca4595a88a9e6569d0a5995a0ca9a6563ff649958bdd9c65613ce38d0a8cac2dccc32b3d650f0b50656133a7e959c6897a5613ce6e958af393a563bce769585f395a562fce66958bdd91a5610f67a95853d96a563cf66a958abd92a56177672958ec394a562c8e62958f1390a56194e7c95847397256188e6c958fbd93256122e74958ae39525613f66495987091256145a78958b969625639be68959b7e92256fa2a709585e794256fe2a6095845790256ee2a2912bf8ac2674be2b1d25378ac29bc9e2b38133b8adec54ae2b1fdd338ac20f48e2b17c9115e5ec563d3a5b158fde9ac563f264b158f119cc562aaa531597de98c563bfa43158f1e8f922fa2b55152e8ac2264da2b08d9268acc504ea2b342d052855456f9f265158fea91456632e7915a0f296456c00a691585e49245643c67115841e88af2a22b0967308ac559c822b1d673f0ac2d9cbc2b17bb370ac21ec9c2b0a7b3b0ac79ecac2b177b330ac73ec8c2b15fb3d0ac2c1cb42b0847350ac2d1c942b1ec7390ac771ca42b1da7310ac279c842b16173e0ac325cb82b1507360ac5b1c982b0aa73a0ac7e9ca82b1e97320ac301c882b17873c0ac549cb02b1d47340addf94902b0bfd380ac5c0ca02b55e5300ac737c802b172d3ff2dca14bfcb0a6f37f2d3c149fcb6ce505e75df963ce257e58ee999f966e4e47e58ed19ef962b465be585f99af9617664be58b619cf962ce653e58fea98f9639a643e586299f796139a5de58f669b7963dea4de585919d79614920aa4aaf2c2ff4cbcb170322f2c780cf3cb152d2cf2cdbf4d3cb0c1924f2ddb94e3cb0bc928f2c7f54c3cb46e520f2c79c4fdcb379d2f72c5fc4ddcb0a112772cde34433976e5860c95b96179266e5b97291b96179e7ae59c0996b9652266ae5853792b963a4a08aeb972c270ca5cb373d3172c216485cb371d044c5f3963cf25ce585e885aa2d9cb172d2672dec14e9cb72852a72c22bcc9cb0a6f2272c76a4f1cb08192c72c58acd1cb170b2472c74ace1cb1eab2872ceda4c1cb0b192072c7564fecb0b112fb2c770cdecb0a5127b2c5944eecb3bed2bb2dda04cecb) (ReplayFast.packedGroup 6 0x346515165b1b62fee4c6d85ef9d1b613be546d8a6f991b63fee446d8f4f9e1b62dae586d8f779a1b683c2486d8f279c1b6bf5a3368a836c2bb42de5606d9aca821c280db1dc104385feb683c2094eafd6c2c2cdf5b0c8b27d6c5c2cef5b0a8b2bd6c296ccf5b0acb23d6c5cec713d7bad9ce285662b75b154b35d6c2d2c975b170b39d6c2a2ca75b1d3b31d6c796ca40943ad8abd9f6b612f63f74aed6c7694db5b1fa526d6c3194eb5b0a652ad6cd6c4cb5b3d8522d6c74ecf35b08bb2cd6c5c2cd35b158b24d6c552ce35b1ecb28d6c31c4c35b6bcd0538506b610027ead840597ab63b4a6ead8fd293ab618ca76ad853295ab66b6266ad9ec291ab63a767aad859d96ab62e166aad844592ab62a9672ad852d94ab6105662ad96f390ab67f227cad8f18972b64ed26cad8438932b63e2274ad8fc085c02a95b1d053256c74c4895b0af93c56c21c4b15b0ab90f325a2b62f260a6ea456daf843cc970ad85a29bf82a15b1d053056c74c418e140ad92d085c5afe5b1ee1115257cb62a866f2d8e71829ca9e5b09e93b96c74e4ca59572d8b168ad5ace5b09590b8c51cb63d3a7b2d95c796cb64e2a6b2db65492cb62ea6732d840c94cb6167a51c0b196c2784865b08c504845f4b610025d2d95c79b4b681424d2d860c9d4b61032552d8b208d152ca5b15d32296d0f34f25b1fdf2c96cbcd4d25b0a0b2496cdbb4e25b73cd2896c5c2cc25b094b2096c232cfc5b155b2f16c74ecdc5b2b8f2716cd98cec5b4c2d2b16c752ccc5b0b4b2316c7d2cf45b088b2d16c2a2cd45b158b2516c2e6ce45b1f6b2916c796cc45b153b2116c5a74f85b389f2e16c5d4cd85b71310fa9530b61002742d8638950b614e2642db5e6910b6e05a782d8b80960b62c82682da7e6920b681422714b816c2004a05b16713016c28c4805b08213fe6c73c4bf9b081937e6c282467894fcd84009df362ce257cd850099f362c8247cd8f989ef364e2a5bcd8f448c77ad79b080125e6d57342ce173cdb88094f3644da63cd99ae8ae3a879b1d533ee6deb34bb9b0a6f36e6c7a149b9b46cd3ae6c24b4e39955cd95e99973661261cf0a2e6c552cf39b0b4b2ce6c5c2cd39b0a8b24e6c232c5cbd71cd840094736e7b261cd9b7690736dd9a7ecd8b8597b362a9631eeb766c232c9d9b1d3b3b66cc034ad9b0b4b3366c2a2c6cbd46cdb6ca82b7af59b54cd2d66c2b7cd59b092d2566c74c4e59b0c712966c552cc59b0b4b2166c5c2cf99b0a8b2e66c232cd99b1d3b2666c796ce99b35b1162f55336100264cd8b38913362ba678cd8ee996336bb2a68cd8ab2923363eca70cdbd8694336b31a60cd8fd2903362e8a7f4d8fa297d36168a6f4d85e793d36b49a774d8b8595d361616674d846591d363a767b4d8add96d3664ea6b4d8e7892d362c66734d8b1894d362ee6634d85d990d363d867d4daca6975363cb66d4d8545935361696754d8495955363f62654d8a68915363d72794d9b4285c02b29b0c9d34a6c2a74929b0bad38a6c28b4a29b152d30a6c737c829b15e33f26c2dccbc9b0a973726c21ec9c9b15e73b26c785cac9b16a33326c534c8c9b1dc33d26c244c2de55a4d84009a9363d3a4a4d8aa59c9362c56524d84359893614b6424dbd2a9f136b09a5c4d8fd89b13612624c4d8b189d136728a544d8b80991361852444d8bf49e1367d2a343cac26c2004d09b15d32426c774ce09b0ad12826c5344c09b1eb92026c2ae4ff1b1cdf2fc6c5fa4df1b172d27c6c7ea4ef1b17012bc6c7c2ccf1b0c8b23c6cdbb4f71b39452dc6c222cd71b0a8b25c6c56c4e71b096b29c6c5cecc71b1ef921c6c58ccfb1b09132ec6c5dccdb1b1eed26c6c2ecceb1b0c9d2ac6c578ccb1b1ec322c6c2eb4f31b51950a69566361002698da0c2926364ff2718d9ec294636c51a618d8b85906362a967e8d843597a3616d66e8daf8693a363cca768d8a6895a366b62668d8b8091a3616767a8d8fd496a3611166a8d8bf492a364e6a728d84b594a362d7235f6b146c2004851b1e6b3e46c74ecb91b35b13646d2044991b1e653a46c5daca91b1f6b3246c222c891b0a8b3c46c31acb11b0b4b3446d7c34911b14d13846c56c4a11b17013046c7ea4811b17e93f86c5ae415f15f0d84009bc363f624f0d84989dc362e02570d861499c362fd2470d8fbc82ee2f61b16712d86c574cd61b16a52586c7694e61b0a252986c3094c61b08252186c22bcfa1b59752e86df834da1b1cf12686c7d44ea1b510d2a86c29c4ca1b226d2286c2d2cf21b170b2c86c2a2cd21b1d3b2486c796ce21b32c10b1954436145a610d8a9690436b01a1cdebf06c2004bc1b1e9d3706c232c9c1b0ccb3b06c2b2cac1b170b3306c222c8c1b0a8b3d06c552cb41b162b3506c21ac941b096b3906c322ca41b0bab3106de954841b26953e06cbef4b81b343d3606c59f4981b0c7d3a06c30a4a81b17013206c24c4881b1fb13c06c5ae413f1580d84009a0363ce2480d8ee99c0363fe2500d8fa8980362fe2400dbefa9ffd6cdea5ff584b39bfd62ace4ff58bdd9dfd610f657f5864b99fd63d2e47f59fca9efd6e8ea5bf585d99afd63a764bf58bd99cfd6ce0a53f58b8598fd6728a43f5b77a8537afbeb08012efac574cdbeb1dd326fac279cebeb15e72afac5eeccbeb087b22fac5a5cf3eb0a972cfacfe54d3eb0bb324fac5ecce3eb670528fac58ccc3eb394520fac537cfdeb1d3b2f7ac5c2cddeb154b277ac272cedeb1fb12b7aced34625966f58f4e91bd6133a7af58ae996bd63ba66af5b3ba92bd62e1672f58aad94bd63a7662f58b1990bd62f667cf58b36973d617666cf585c9933d63a4674f585f6953d62d4664f58bf9913d6128678f58b4b963d62f7668f58b0b923d629a670f5969a943d62ac660f58fee903d614e67f758fde97dd62d766f758eae93dd615167775851495dd614d60c78b3bac26748eeb1dd33dbac552cb6eb162b35bac21ac96eb17db39bac7ec4a6eb14f931bac5de486eb17e93ebac9cd4baeb2c9536bac7ee49aeb17c93abac7ef4aaeb1ee332bac2f3c8aeb)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170130dec58a4837b14d10aa05faf662525ebdb0949baf63ace4ebd977585942ed7b1fd9052b55af63a7266bd9cd7886228d7b4cbd06005eaf610025abd8b389aaf612a24abd8aa89caf63aa252bd8f5b98af62d6e42bd8fd89f2f6168a5cbd8be49b2f673be1d4aa65ec5754e97b1dd52a5ec79546de164bdaf1e912f6827a78bd842a962f6e27a68bd844a922f63e2a70bd8e9c982f2a17b152d0eeb582f6180240bd8f389fcf6133a5f3d93d39bcf67ede4f3d96929dcf613ce573d8af399cf62aca473d8fb29ecf63b0a5b3d8f429acf62b0a4b3d8bdd9ccf610f6533d844398cf62c8e433d84b39f4f611ce5d3d8b839b4f6188e4d3d8fee9d4f63d52553d8f11994f64a42453d8a909e4f615d2593d96b69a4f69142493d8a7093d82e27b45dd289ec5b54c27b0ae512b7504f6a47a7e3d849682f5abc7b39c9371eccc949c7b39293b1ec7f1cac7b0827331ec309c8c7b256f3d1ec5eecb47b087b351ec29ec947b1d65391ec2394ebb9523d8e9c988f64f4e423d93689f0f643122ba6ae1ec555cd87b361f0427530f61776743d863d950f612f6643d9958910f62f76783d853d960f62af6683d960892772907b0c01381ec79c4a07b099d301ec2254807b1f153feec20c4bfbb1d8137eec7f749fbb1e233beec77f4afbb08a133eec5c848fbb09f53deec7cd4b7bb173535eec2cd497bb0b7339eec2224a7bb2eff0bf858f763f8e43dd84139f776184e5ddd8bdd9b77610f64ddd853d9d77612ce3cc8aaeec7f1ccbbb29251a245177610aa79dd8b6a967763f8e69dd94928db2293bb152d38eec24b4167d51dd90c39877666ae25e6a0eec315413e97edd864291cb2bdbb17bb376ec29ec9dbb09673b6ec779c6c5156dd844985dbacdbb0a87236ed7a743d0d7add84e196b7618b26add9e0e8f87295bb1fc7396ed7a74184d52dd845694012c5bb0b23216ec2764f9bb34350ad157376eeba6cdd92b7933764f4e74dd84f3953762bce64dd8ef391376772e78dd8bdd9637610f668dd853d9237612ce70dd8b83943763d0e60dd9388903763a327f5d93f397d7677626f5d84d493d76112a09d4bbaecf874aebb09e733aec779c8ebb17bb3daec29ecb6bb096735aec7a1c4eb94b5d92888568ae6bb1d1929aecc34c2a31635d846590d763a76271ebeaec774cbabb172d13505b5762d3a4d5d854e9d5763f5a555d84369cb02cabb0acb22aec796c78bd795d8b4e96576153a695d85769997292bb155b38aec2d6ca2bb170b30aec2a2c82bb0a5b3f2ec5cecb4095e5d86459b97652022d5ea72ec73445dd9765db5d090582acbb17690fee599762dda2e08a32ec28444ad17a5d8f4e969762cba6a5d8fa7929762ade725d8f57949766dfa625d8bec95c1284bb23cf3e2ec552cb8bb0b4b362ec5c2c98bb0a8b3a2ec74eca8bb1e5b322ecd6c45839445d84659e1763d96585d8b859a1762b16485d852d9c1761176505d9ad882a72c0bb1671202ec552cff3b1d4b2fcec5c2cdf3b088b27cec232cef3b1d1b2bcec326ccf3b1cf123cec20344ebd7b9d8f3896e762c926b9d8fc4830b2973b167139cec2b44a73b0a7131cec552c873b1d4b3ecec5c2cbb3b088b36cec232c9b3b1d1b3acec326cab3b1cf132cec20344b81459d8b4e9e6766dda3edeaccec57cc3bc9699d846087442933b176738ced0eb443d5519da51487a1ac33b0a8720cecc3c43d0d7e9d86329e042bd3b17bb374ec29ec9d3b1d173b4ec779c9c21569d8ee999a762f4e469d8e8b9ea764b4a0bb2ad4ec270c4bb96a9d8e8b92a762d2e729d854b94a76138e7b04b14ec5c2c853b0a8b3e4ec232cb93b1d3b364ec796c4e3d4c9d853e87572e93b08772a4ec5b7cc93b09df224ec2b5cf13b14df2c4ec5bbcd13b571d244ec7a84e13b1eef284ec7fdcc13b1e9f204ec5b5cfe3b5f292f8ec780cde3b4e85278ecfefc7afd771da0f08793aae3b17f72d8e59c763fb217e8a38ec58acf63b7e6d049556c762d3e6b1db98e82f3a963b0bf53fec5cc763fee531d8f4f98c762dae431d8f779f47683c25d1d8f279b4763fb24d1d997f9d47617fa551dbb94994766f5a451d8f4e9e476168a591d96df9a4767336491da4089c476445a511d8be4984763f8a411d8eae9f8763a865e1d8acc9b8769fb24e1d85709d87668da08aeab0ec29eccc3b1d672742518765e6a7a1dbc769687629be6a1d85fa928762fee721d8b4f948763fbe621d856b908762dde7c1d85ef9707613be6c1d8b6f9307610ee741d85e7950763fee641d8f4f910762dae781d8f77960761416681d85429207683c2701d8f27940763fb2601daaf6900769f627fed854597fb615966fed862d93fb63cb677edbef695fb62e1667ed858591fb62ab67bed95c796fb687da6bed841492fb651ba73ed853894fb618e263edad008cf8a87db323f1cf15f7b62a965ded8b159b7b614764ded85389d7b6f8927400aaf6c574ccbdb1ea122f6ccda4f3db5f292cf6c2c2cd3db1f0b24f6c322ce3db098b28f6c2ff4c3db170b20f6c222cfddb0a8b2f76c562cdddb0b6b2776c296ceddb0a3b2b76c32eccddb085b2376c5cecf5db1f5b2d76c5d4cd5db52ed2576c58cce5db0b45112954bb62ce262ed8f4e90bb62ba67ced85e9973b618da6ced8662933b65fe274ed844e953b63cca64ed8eae913b63b125a6cbc76da9b4b1db16ef3476c537c91db08773876c574ca1db536d3076c30cc81db1d373fb6c2ffcbedb0a0b37b6c2a149edb241d3bb6c28ecaedb1e3b33b6c54ec8edb170b3db6c2a2cb6db158b35b6c232c96db1e5b39b6c7d2c58d9536d8bfb98db62d3e436d8fef9f5b615ae5d6d84ef9b5b62dbe4d6d85e79d5b63fee556d8f4f995b62dae456d8f779e5b61416596d85429a5b66dda496da0f09c5b63c9e516d8fec985b6e79a416da7d89f9b62e165e6d85459b9b611964e6d8e9d9d9b63cb6389eab36c574cccdb16332336c2bb472797a6da0f085b3ab4db171304f65a9b62dde4a6d856b989b2e4db08e32936c5d8c9de1626d8b6f909b610ee7c6d8b4f9b1b2b8db) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b3451c562c9147154b3851c322ce35950a38b389828e3ce240a38fef9fc8e3a165f23bde19bc8e16164f2386459dc8e6dda57238b8599c8e151647238aa59ec8e3c365b23852d9ac8e15964b2385389cc8e18e25323861898c8ef446432384b39f48e2ace5d238eb39b48ee8464d238bdd9d48e10f65523853d9948e2fb245238fec9e48e2ef659238e7d9a48e3d8e49238f239c48e180e51238b8b9848e115e412385e79f88e6f5a5e23a3669b88e7f024e239a169d88e57a6562385289988e39e246238ac88b642f4474e852d11c7ffcd4470bb52511c5fd4e4476c232911c2b7cc447358f2111c737cf8474f692e11c5eb411396c238b389308e57a63dbeba11c59c4a8471e713211c559c88471d673c11c21ecb0470a7b3411c541c90470c073811c5c5ca04737ad3011d1b3480472bd33fe1c73c4bf871ff137e1c28249f8779993be1c5fc4af87089d33e1c7f148f871f6d1a6f5ef0ead865bc3a1e18537ad78709c3104e52f0e3d3a73c38f1e94f0e706e63c3b39685fa287871fff3ee1c2ed4bb877f4136e1cdeb49b8776413ae1c2f3cab871fd932e1ccbfc8b870bfd3ce1c9e9cb38709e734e1c5eec93871d1738e1d1b34a387652d30e1c5fd483871e1b3f61c246cbd87170b3761c2a2c9d8708cb3b61c2d2ca35956c3841a99b0e818646c3a7429eb0e12ce5ac38ab39ab0e3ace4ac38bb39cb0e2f7652c3843d98b0e14f642c38abd9f30e2ef65cc38e7d9b30e3d8e4cc38f239d30e180e54c38b8b9930e12f644c39bd69e30e632e58c3af819a30e2fb248c38fec9c30e115e50c385e79830e685a34dca061dcd0cfe8717d92fa1c7f64de8708af27a1c2f3cee8757392ba1ddca4ce870b2323a1c2e44f68737ad2da1c2944d687662125a1c2844a6417343ad0194d0e17ea6343af9490d0eee527d439bd69750ee0866d438b069350e2f5a75439f6a9550e113a65438fb69150eec867943934d9aff2b287167134a1ce15c92871ced38a1c552ca2871d4b30a1c5c2c8287088b3f21c232cbc8715cb3721c73c49c8708d131965d90e1802564384ce9990e103a464384f39e90e3bce5a438bdd9a90e14f64a438be39c90e3c4e524386539890e12ce42438e8b9f10e18ce5c43848b9b10e3faa4c43a3669d10e129a544386569910e734244438f699e10e2dea58438afa9a10e3dfa48438f9082d52e0871e9d2821c2674c0871dd32021c737cff0750052fc1dd274df07172d27c1c2b7cef07269b2bc1c279ccf0715e723c1c779cf7070be72dc1c5f9cd70717bb25c1c21ece7070a7b29c1c79ecc707157b21c1c591cfb0709672ec1c745cdb070c4726c1c245ceb0715c72ac1c27eccb07550322c1d120cf307170b2cc1c232cd3071d1b24c1c7a6ce30751ad28c1c7fd4c3070b4b20c1c2a2cfd071e5b2f41d8a0cdd071d5d2741c7ef4ed070c7d2b41c29f4cd071fdd2341caf04f5070acd2d41c2f8cd50717b32541c74c4e5071cd32941da2b417656283860090a0e3d3a7c83841e9720e147a6c8390f19320ea532748385a09520e3a8264839bc6822ba8907154b3c41d42b4b10751ad3441c29bc91074a193841c22bca1070b233041c2e4481071d2536105fc0e2e5a0adeaf81c2ff4de074e852781c259cee0715672b81c759cce0717bb2381c21ecf6070a7b2d81c7b1cd6071e472581c301ce60717172981cdeb4c60746cd2181d540cfa07155b2e81c7d6cda07170b2681c562cea07098b38805540ee206650385859140e2e1679038b159640ee93a6903860c9240e8c060818b881dc404a207170b3081c232c820751ad3f01c5d2cbc071e8b3701c54ac9c070c193b01c2064ac0746033301cd04c179d46038f4e9e80e4f9a27c2ad01d7eb4d407471d2501c7f7ce4071e4f2901c742cc40758032101c2ff4f8074e852e01c3064d80708192601c759ce80725df2a01c29ecc80745cd2201c5c5cf0075d95056f5600eca5a68038e8b9200e2e2e7003844b9400e2f766003853d9000e2af67ffd84f397ff63ace6ffd8b0393ff63b4677fd8ad195ff66f5a67fd84ce91ff63c467bfd8fee96ff615866bfda28e82f3a97fb1e9d39fec7d4ca7fb532d0ba958ff63d3a43fd848a9f7f6147a0a8caefec9fd47d056dfd8400937f62ce275fd8f4e957f62ba665fd8fff917f62c6679fd8e89967f616a669fd8fb1927f6180671fd85ca947f610fa61fd8b66907f612ea7efd9c9e97bf63f826efd854493bf63c4a0c90bb7ec2454adfb16e30ac659bf63ed22710a37ec74e4faf97afd8e9c9f9f2b5fb1d39357ed63f495fb169f397ecf604a5fb0967317ec759c85fb17673e7ec5eecb9fb0a7b367ec55ec99fb1cfb3a7ec301ca9fb097b3954593f63a261632a27ec2cb44d1178fd8bb182d4ab1fb7e7d0b4f5a3f63ea648fd8ba99c3f616267490a87ec78c4c1fb2bd3207ec73b4fefb154b2fbecb24411996f7d8b3893df62ba6777d84b895df611a2677d843691df614e27b7d844e96df616966b7d84f692df615e6737d854594df63ed6637d8ba28799286fb1515115e5f5f6c2fa5d7d8bb29b5f639ca4d7d8f729d5f62bca557d9f00995f65d5a457d8b8b9e5f6112e597d853d9a5f62af6497d863d9c5f62c0e517d90c48b85ac2fb39af20bed5af473ad7e7d93689ca62bcfb1e9d373ec574c9cfb0b0b3b3ec322cacfb098b333ec5c2c8cfb0a8b3d3ec562cb4fb0a3b353ec5cec94fb1f5b393ecae3ca4fb1f53313ec5d4c84fb1f633e3ec2d8c85c15c7d8fb187572d8fb08d11c7f531f62e2a747d842a951f6c7ba16d4b23ec574c88fb389f3c3eda6a4b0fb0bf5343edf7b490fb170b383ec2c2ca0fb155b303ecae3c80fb43ed3fdec758cbf7b163337dec789467c54fbd851692ef2ef7b1d2d054f55ef643127dbcb3dec74b43efd47bd86009eef6133a5bbd8ec09aef6630a7160a5dec74b4e77b0a9f29dec7dfcc77b1d3921dec87445a497dbd97b09faf2bb7b080136dec30049b7b1e9d3adec2674ab7b1e1532dec32548b7b0a953cdec7f74b37b1d8134dec7ef4937b09c138dec7574a37b) (ReplayFast.packedGroup 6 0x6d338623934ce14b27533842c954ce11821ea8b299c7fec8a670c073c99c581cb26717bb3499c29ec9267157b3899c279ca2671d671701584ce3d3e41338bef9f8ce3dbe5e33bb199b8ce2bca4e338b72918caec6772332b19c5594cc6717652319d28ccb5a57a338ee9968ce16466a3384529e48294671d5332e95c8ceeda652338fef988ce3a164233b7e99f0ce3b4a5c338fd29b0ce6b624c339ec29d0ce3a765433845d990ce2e1644338ac59e0ce2a9658338f659a0ceb9a64833856f9c0ceffa65033bc08980ce2a5a4033bd898737affa71e852fe9d663414dd6fd3b2e993f4e3eca77d3bc6995f4e3d0a67d3849691f4e14de7bd3856f96f4e97a66bd3a2ea9b34a97a70b1739e9c7c5ca7a76ad331e9c21ec87a71e7b3ee9c2f3cbba71e4736e9c7e1c9ba734053ae9c7c64aba748a104575974e9e2645d385169e74e2a5a59d384969a74e39be49d3856f9c74e8d9a51d38e8b9874e2e2e41d38bdd9fb4e14f65ed38b0b9bb4e3ace4ed3a7428b582eda71d532b69c282ccda75ad32369c7b94f5a72f353c6956b4e5e6a4f12b569c745c95a717173969c5eeca5a70a7b3169c279c85a71d673e69d3a144d355cd38496946b2d9a7787527965334e571e7a92ba69c7a74a9a70c193269c206489a70a2938e05e34e2dca58d38ab29a34e3eca48d396df9c34e872650d3abc99834ebd2640d3bb949fd4e4da25f5395c79bd4e3fbe4f538f429dd4e14de57539ae699d4ec8a6475393d39ed4e13ce5b538af39ad4e3bce4b538bdd9cd4e10f65353853d98d4e3b0e43538b239f54e12ce5d538e8b9b54e2d2e4d5386239d54e2e4e555386639954eca5a4553a1299e54e13865953afc99a54e1002495386009c54e3ce2515385919854ead4241538aec9f94e2b525e538bf49b94e17924e5386149d94e2cb256538a889994e122246538bf89e94e3b025a5386449a94e13824a5384509c94e2e025253977f9894e2f663944a129c2f3cf8a71f192e29c5f24d8a734052629d9c74e8a708af2a29c56a4914964538a6f9114ed7fa7853934d9614e13ce68538bf39214e2f7670538abd9414e3a2e605384fd9014eca5a7f93a7c997e4e115e6f9384129bcd29f270b233bc9c2e44a72557938bec99e4e3fb2479384579ee4e179e5b9385919ae4e17224b93bb209ce4eae725393ac9098e4e14220a50a1c9c2ff4fb275e932ec9c5f64db271fd926c9c22bceb270bcf2ac9c2c8ccb270b9122c9dea4cf3271fdf2cc9d3a14d3271e0324c9c259ce32717bb28c9c73ecc327256d20c9c204414a17e93b34997a4e9d266e93bd4987f7a9d271e853b49c29bcad2735cd3d2a59a4e3fb24693bb2082f3af5271e9d2d49c574cd5273b0d2549cb6fce52717532949c7d4cc52708e32149c5d8cf9271d5d2e49c544cd9272a0d0b195324e3d3a749384499524ea15a64938e989124e16a678938aa59624e11c668938b859224e3aba70938e8d9424e3d366093853e9024e3fea2850bf89c552c7c795f1384099bc4e3e5217bca789d0784ee271e4f2b89c2214ce2778112389cb6fcc6257b138fef96c4e3a166b13aeca92c4e2e5a7313a80294c4eac3a1716b189c3004862750a33e89c754cba272b8f3689d2a8c9a276de33a89c5d94aa271ce53289c57948a27150b3c89cf804b2272ead3489c745c92270b173889c5c5ca2271f173089c225c822717bb3f09c21ecbc270a7b3709c79ec9c27157b3b09c211cac271e473309c2a9c8c270c7b3d09c759cb4271f873509c749c942716073909c2ed4a42731973109dbf8c842753e33e09c7f54b82754133609c2e4498272de53a09cd1048b81541386009904e133a441384579e04e113258138bec9a04e88e24813b0029c04e107a50138ec09804e3fba401391ae9ff8e3c425fe3974e91702dfc70bcf27f1c7c64efc71fd92bf1cc84ccfc757b123f1d2284f7c70a8b2df1c22bcd7c7245325f1c2b2ce7c71e5b323e54f8e180263e384e190f8e3c227de392469778e3c4245c0b6f1da38c9bc70b0b3af1c7c2cabc70c8b32f1c5c2c8bc7088b3cf1c2a2cb3c7154b34f1c58ac93c70a5b38f1c28eca3c7085b30f1c2b2c83c7173b3f71c29c4bdc70c713771c7d4c9dc717533b71dd004adc70c313371c244c8dc717d93d71c7f64b5c708af3571c2f3c95c71e9d3971c2ed4a5c70b913171c2c8c85c768fd3e71dd244b9c751633671c29bc99c715133a71d9884a9c71d5d3271cdeb489c753293c71c20f4b1c777a33b945a38e176a48e3bcd19c38e29be50e3bb319838e2fb240e38fec9fd8e115e5f6385e79bd8e17224f6385919dd8eee865763bb5199d8e18e2476386189ed8e96c65b6396969ad8e107a6e62a5b1c2674e6c714fd29b1c23f4c6c7300d21b1c232cfac70ccb2eb1c7b2cdac7170b26b1c222ceac7158b2ab1c296ccac70a3b22b1c216cf2c708bb2cb1da3f4d2c70a6f24b1c7494e2c7532936105458e2ce261638e929058ea6427e6385379798e3fe22a72b731c7a749cc72d8d0eae5d98ee20256638b859998e8c3a46638b259e98e3a565a638f559a98e3a764a63864c9c98e16325263bed19898ee346426384ce9f18e14e25c6386389b18efa5a4c6385379d18eaf46546384579918e3a4a446385c89e18e16465863b3109a18e6f5a48638ffd9c18e100e50638bdd9818e10f6406384f39fe8e3c8e5fa384d19be8e2bb24fa3845e9de8e29d22d2cabd1c59c4cf4715d323d1d11c4f74769a92dd1c758cd747744925d1c58cce747175329d1c53ccc7471f7321d1ccd8c7b9d7da3934d9768e2fce6da38abd9368e13f675a3aba19568e115e65a3b4d49168e11c64470bcd1c20d4b34749a334d1de814179d49a38fec95ec2e347174b28d1c7d2cc34728dd20d1c7a2cfd47158b2f51c54acdd47153b2751d2ff4103176a38aa595a8e3e9666a38b8591a8e2b167aa38a9d96a8e3ea66aa3b93685d4a95471e9d3951c574ca54749e13151c7d4c854717533e51c5c4cb9471d133651c757499471d633a51c58cca9471d3b3251c5cec894708bb3c51c5c2cb147))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x542b84f3990ae2bce442b8bdd9e0ae10f6582b84b39a0ae2e0e482bbf259c0aef5ba502b852b980ae168a402b8be49ff2e445a5fcba4089bf2e2fd24fcb8eae9df2e3f8a57cb9c1b99f2ec5ba47cb84ac8795af7971fff1a4656f2e2e8a28feb5e5d992c2ba54bcb86009cf2e133a53cb8ae998f2e829643cb840a9f72e182a5dcb850a9b72e2c2a4dcb85409d72e2d0255cb846e9972e2dba45cba5659e72e133e59cb8f4f9a72ef59649cb95069c72e80d251cb8acf9872e7daa41cb8bd69fb2e8ed25ecb844e9bb2e15c64ecb8fb69db2edcd256cb8b1999b2e3e5a46cb8a768767af5970a2d2d65c54b4d5977fa90acf52b2e106a72cb8f4f94b2e42ba62cb8ee790b2e168a7ccb8be49732eee966ccb85169332e2a5a74cb84969532e2daa64cb8acf9132e3b3e78cb8fe39632e104e68cb86139232e2f7670cb843d9432e14f660cb8efd9032e174e7f4b8ef397d2e698a6f4b8ad193d2e2bc6569cbba5c7a74ae972dbf33a5cd7348e97399b3da5c88b4b697481135a5cc7b496970c1939a5c28f4a6974bc331a5c74ac86970b2b3ea5c5c2cba970a8b36a5c552c9a970c8b3aa5ce2eca8f1554b851e9952ea8f2454ba5e19e52e15160b2aaca5c2b44d2970a7124a5c2d2ce2977c5d28a5c2a2cc297091b0bfa5052efcfa6132bf25c3004bc971e9d3725c26749c970bc93b25cba94ac97584b0eae5992e15a2464b90de9e92e7daa5a4b8bd69a92e14e24a4b844e9c92e2a96524b8b859892e1196424bb1749f12e15c65c4b8b199b12e64ea4c4b8a769bdf2e897152d2a25cfb54f2b9644b85c79112e11be784b865b9012ab097083d3425c7f7490971ea93825c3154a09708953025c2d0413a9404bbf3e87f7aff171d2d355957e2e3ce26f8b8ee993e2e108e778b84f395e2e3f32678b8ad191e2e14227b8b8e918ac52b7171dd335c5c591c97171d1737825ce2e2bc6538b8f6198e2e46ca1da2a1c5cdeb4fb171e512ec5c5944db170c0126c5c79c4eb1708112ac5c2844cb173cc10ec05162e3ba6798b98309662e2b46698b8e919262e17e6718b8e7b9462e180a618b857b9062e104a598cbf45c3004bd17099d3745c20549d170c153b45c5854ad171e9f3345c5b548d171fc73d45c309cb51717bb3545c29ec9517569d3945c779c2b45528b9a9998a2e2b46428bb4459f22e89165c8b8e8b9b22e2e2e4c8b8bdd9d22e14f6548b8fe39922e18f65b0aa245c774cf1170bb32c45c2e4cbe15688b84b39222e2ece708b8bdd9422e2af6608b8e7d9022e3f8e7f0b84bd95ef2be173dc53785c534c9e1716173b85c545cae1717bb3385c79ec8e170bbb3d85c289cb617218918945ac2ecd664b0bafd68e2eae61717e32985c561413a5630b8aa1829ca86170ac504845f42e3ffe4d0aae85c2d4cda170a3d0ba95342e1446750b8fca879d2aa17157d0fca5942e6aa61f52a285c91d4f217655d2c85c296cd217165b2485c2a2ce217170b2885c222cc2171f8b2085c2c6cfc171d3b2f05c572cdc170abb2705c7fd4ec171e9d2b05c574ccc177a732305c877cf4171d132d05c5c4cd41716332505c7574e4170c6d2905c7d145fe1620b8b389082e3d3a7c0b8fff9702eade66c0bb3799302e16a6740b84719502e2ec6640bba799102e134a780baaf99602e2e16680b8bc59202e2a96700b84e59402e14b6600b8e6d9002ef4e67ff3860197fcee5826ff3843e93fce14fa77f3844e95fce97e667f38e7891fce7f227bf3866596fce2de66bf38445876ea97e7080139f9c78c4a7e716cd31f9c21c487e7159b3ef9c7e04bbe70a8b36f9c76849be70c2b3af9c5704171155f38f4e997ce2ab645f3a64e981caf3e71e9d2cf9c574cd3e774f324f9d5bcce3e71d1328f9c5c4cc3e7163320f9c74ecfde7173b2f79c5c2cdde70a8b2779c28ecede70b5b2cf055bce2ea666f3851d91bce2c767af3849d96bce2a766af38b8592bce111672f38f4594bce2b1662f38e8d90bce2b967cf38425973ce3e966cf38ffa933cef4e621deba79c2004a9e71e9d3279c574c89e753733c79c232cb1e70ccb3479c2b2c91e71ecb3879c5c2ca1e7088b3079c2a2c81e7158b3fb9c5e2cbee7154b37b9c272c9ee709eb3bb9c266caee70b1b33b9c22ec8ee77a733db9c7fd4b6e7163335b9dcb0496e71d1339b9d51cc3e995373840098dce2ce243738f4e9f5ce2ba65d73a9399b5ce2c664d738e9d9d5ce167655738b9d995ce2e16457384459e5ce151659738bc59a5ce2a96497384e59c5ce13d6517384cd985ce163641738ffa9f9cef4e65e738e789b9cee5824e738f189d9ce61be56738466999ce18fa46738be085e52f4e708012d39c7d44d4e708712539ced34e4e71dc10ed0549ce100262738f4e909ce3a267c738a76971cec8e66c738b85931ce3dd67473b039951ce2f8243b2b239c200488e716713c39c552cb0e709cb3439dfecc90e71f813839ced34a0e729ed0438581ce3a3640738ffa8af02ff6708012fd9c59c4df67178b27d9c552cef670b6b2bd9c296ccf670a3b23d9c7684f767089d2dd9c2d4cd7671dc125d9c29b4e767087129d9c73c4c76715b910ca50ece14fa1794bed9c7a74bb6715d336d9c744c9b6717133ad9c58ccab671d630eae596ce954645b38aad9e6ce16b659b38fad9a6ce2e1649b385459c6ce2b1651b38aa59dacac3677a9320d9cae3cfd670b5b2f59c7d6cdd670a8b2759c562ced670acb2b59c262cb9a566b38aa591acefcda0b4abd59c7a74b56753e10ae95aace5b7e4cd2a559d3ef4725172b385a59734aa56737650b6a58ace3ffe42b38542877faf967099d2e59c2c0cd9670a830fee532ce2e2a74b38f6a952ce3f8e64b38613912ce2f7678b3853d962ce3ff668b38b7d8b85a916715d33859c5a74a1672691054e582ce4d1640b3b7149fcce2f7658a8af99c7c0cde6708a32799c328cee6709031b9e55cce7c0267338e8b91cce2e2e7b338bdd96cce14f66b33854392cce3ace3016b999c7ffca6671d2d0eff58cce171a1fcca199c57b417997d338600974ce2e0e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e53dedc7a14b7b71faf35edc267497b7353339eddca6ca7b71da331edc568c87b724253eedc788cbbb70b2f36edc7f749bb734053aedc2b0c139d55db84ce9976e3ba645dbb16d9e76e13ba59db8aee9a76e188649db85219c76e136651db8f1b9876e3dfe41db8e859fb6e2bbe5edb8b419bb6e2d464edb84f39db6e2fce56db8bdd99b6e2af646db85dd9eb6e3ff65adb84fd9caa2d5b70c01256dc2154e5b744fd296dcf294441162db84ce90b6e3ba67cdbb72d9736e3bba6cdb85ee9336e14c674db8b319536e2d6664db8f9b9136e3eba78db84999636e2ffe68db8e859236e2fbe70db8b419436e86b660db85169036e115a7f5b8f9697d6e541a6f5b8f5f93d6e3f7e775b856895d6ee39a675b853891d6e16967b5b854596d6e12366b5ba9ad92d6e3a7e735ba58e93daaa6b71fff31adc20d46919435b8a699f56e2c2e5d5b8f0b9b56e122e4d5b8bdd9d56e10f6555b853d9956e1776455b8ffd9e56e3dce595b8b7d9a56e3bce495b8ed19c56e6f5a515b90c49856e5c2e415b8b289f96e3ca25e5bb6c58570adcb71e71272dc2674ecb71dd32b2dd7c6cccb71ead232dc26b4f4b715ad2d2dc76b4d4b70837252dc743ce4b71f9f292dc7dfcc4b71d0b212dc7b7cf8b716832e2dd6e6cd8b735cd262dce66ce8b72a0d2a2dd4bacc8b7082f222dc817cf0b70a3f2c2dd2c74d0b7779b242dd3dace0b71f3f282dda6e4c0b73533202dc5b94ff371da32fcdc568cdf37729b27cdc2b0c7d81779b845695e6e3e5a679b8f9f91e6e2b7e7b9bb5e59c732b7370a2d35cdc54b49737092d39cdc7cfca73715bf31cdd4014873716e522cd5f66e18025d9b85fd9b66e194e4d9b8bd39d66e3dea559b8be69966e16420ab0a2cdc2674f33735332ccdc768cd33715a324cddca6ce337469b28cdc7f1cc337082720cdc5eecfd37087b2f4dc5e9cdd370ba7274ddffe4ed371fdd2b4dc2bf4cd371f93151451a6ed9367a9bad8596a6efff26a9b85dd92a6e2f761da6b94dc259ca5371767314dc5eec8537157b3e4dc25ecb937218913455b26e133a4c9b8fee9d26eb616549b857e9926e3f26449b8fdd9e26e179a589b843d87e9ad1371d17244dc5c5ce13717bb284dc29ecc1371fc7204dc31ecfe371d672d8557c6ef6366f1b8e8593c6e171e771b846f95c6e196e671b8fef91c6ebe66404abd8dc2674b637421b358dd446c96371683398dc7c0ca6370903318dc2e3c863708df3e8dc32dcba371fdd368dc259c9a371d673a8dc5d9caa3717bb328dc29ec8a37157b3c8dc73ecb2370c07348dc25ec9237223118cb5c46e44622e16a88dc7a7cc23716d7208dc7fdcfc371fdf2f0dd3a14dc371d67270dc29ecec3717172b0dd886ccc37092d230dc2b7cf4376d952d0dc5b94d4371565250dc7d94e4371e85290dd175414dd621bbc6993c4a84370c013e0dc2674b837644b360dd22ac983715813a0dc7b24a83709c9320dc572488371dc93c0dc5e5cb0371ff7340dd5dac90372dbf380dcd734a037399b300dca834803752eb3ff5c53dcbfd70bb537f5d6fac9fd708ad3bf5c7cb4afd70a0f33f5c783c8fd771cd3df5daf2cc9d55beb8f4e9afae3ba64bebb4759cfae3c1e53ebb8e698faea9d643eb84079f7ae87125deb8e7b9b7aedf264debba699d7aeedb255eb857b997ae2ac645eb851e9e7ae3d0a59eb8eae9a7ae13a649eb97529c7ae2c2e51eb848b987ae137241eb8bdd9fbae14f65eeba4089bbae3ff64eeb8fa39dbae3a2e56eb84e399bae3bce46eb8fe29ebae6f5a5aeb86029abae3bca4aeb8ad19cbae13e635e4a975c7a74c5d70b452175c5f24f9d73c2d2e75d2044d9d74eab2675c3064e9d7554b17de553ae3c227adcb275c7ffc89d70ad13c75c29c4b1d7514b05a55a3ae3ffe48eb84a69c3aefed650eb841a983ae975640ebaca58283afed7080f2fb5d2dacded70a0f27b5c5eb4eed76bcb22ce55dae145a676b8a9691dae125a7b6b850796dae3c1e6b6ba5d592dae10aa736b925294daec4d6636b8ee990dae87127d6b8e7b975ae680a6d6b8412935ae29ee756bacc6955ae3a8a656bb4b5915ae1766796b8f61965ae563a1da2b4b5c79c492d71d1738b5c2c5ca2d71f1730b5c225c82d717bb3f35c21ecbcd71e7b3735c55ec9cd708473b35c7f1cacd70aa73335c749c8cd716073d35c7e64b4d722093535c7f5494d70a113935c2144a4d765910bf8589ae3ce2426b857b9f1ae75f25c6b8f429b1ae60c24c6b8f699d1ae3b46546b9212991ae2c2e446b84a19e1ae39ee586b8bdd9a1ae3ff6486b8fa39c1ae4a1a506b8b02981ae180a406b8f619feae19625fab8fe29beae29ee4fab8bf89deae168a57ab8be499eaee00247ab8ff89eeae2e165bab9aff9aeae3b566dd8a5d5d36ace75714f729d5cf874c75715e721d5cc184fb57087b2ed5c7d94db570c4710c2536ae3ba675ab85a2956ae2f9265aba755916ae15ee79ab9d7c966ae3d0a69ab9830926ae3da671ab8ed1946ae2c2e61ab8b61906ae2f767eab8fa397aae3a2e6eaba2c582eca9d5716713b55d6634ad577e0d3355c30948d571cf13d55c7d44b55744ab3555c5fa49557162b3955c78aca557092b3155c54ac8557170b3e55c222cb9570a8b3655c7a2c99571dab3a55c31aca9571f6b3255c5d2c672944ab85bc9e2ae29f258ab85dc9a2ae732a1fb0a455c3004e1571e712855d2f2cc15709812055c7d84fe5708e12f95c5384de57792b2795c28b4ee57092d2b95d42f4ce570bd72395cd63cf65757e92d95c5b94d65715652595c255ce6570a512995d8b74c6571cfb2195c27ecfa571e572e95c5eecda57157b2695cd014ea5709672a95c745cca5717e72295c960414ad792b96df964ae6b9a692b9ccd924ae541a712b8b6b944aeb856612ba58e904aeb4567e2bb5e5978ae3bae6e2b8456938aedfb2762babf4958ae2aca662b84ab918aec5ba7a2bb7c98795ab45771cd3515d167494576b0b3915c2f5ca45717ad3115c255c84571f2d3e15d5fa43bad5c2b84eb9b0ae6eca4c2b8f4e9d0ae4f4e) (ReplayFast.packedGroup 6 0x1e7124e3c5954e38f1f9328e3c5b54c38f14d320e3c2e34fd8f1fcd2f63c2f34dd8f0c49055853b1e133a76c78ee995b1e10aa66c7bc6391b1e17767ac78fdd96b1e12f66ac78bdd92b1e10f672c78abd94b1e3f8e62c78fd390b1e2ece7cc7a27e9731e192a6cc78fee9331e3f2674c78a699531e2bc664c785c69131e86660bb2bc63d5d1cb18f162b3463c78ac918f170b3863c222ca18f0b0b3063c556c818f1d8b3fa3c8624be8f729b37a3d7fec9e8f7f293ba3c2b84bb79574784ce99d1ef4aa4747b5a39ed1ee5365b47933097fead68f1dd325a3c7ef4e68f1f9329a3cbef4c68f14d321a3c28a4fa8f15e32ea3c5fa4da8f0bb326a3c56a4ea8f17232aa3c57b4ca8f252122a3c5fccf28f14e72ca3c29ec132d694786009251e133a71478e8b9451e162e61478b8b9051e2f767e47843d9791e14f66e478fe39391e3f4e7647863d9591e3ace664799e99191e10aa7a47a27e9691e2e826a47864a9291e3b0272478fee9491e124262478fc99091e3f9a7c4785c68534ab88f2d613623ce054fab94c4784ce9d11e3ffe544785fe9911e3a06444786419e11e3fba584784b39a11e2ace48478eb39c11e16ce50478bb39811e2f764047843d9fe1e14f65f878f3d9be1e2af64f878e7d9de1e2c2e5787846399e1e180e47878b8b9ee1e3a8e5b8784bd9ae1ee6424b878b9c9ce1eb30e5387aec398e1e2c5e43878b1c9f61e4312438aaec3c7ffcdb0f0b4526c3c5f24eb0f4eab2ac3c75bccb0f328522c3c7a14f30f0c5324805661e3ffe6987bd2a9261e103271878eb79461e2b5261878f429061ee50a63d8bf43c2004bd0f1e9d3743c26749d0f1fff3b43cb6fcad0f35cd3343ca8348d0f52bb3d43c58bcb50f67073543c2ff4950f1d033943c320ca50f74d33143c3064850f7a553e43c2064b90f1fdd3643c56bc990f0a293a43c30a4a90f1d6f3243c56a4890f15673c43c2d9cb10f1d5d3443c7a14910f1d253843c21eca10f1e7b3043c31a4810f08c73f83c751cbe0f17013783c5ce49e0f0b0b3b83c2014ae0f170b3f8959c1e3ffe4707a8839ec1e13ca5b07b9909ac1e3a2e4b078b8b9cc1e112e53078bdd98c1e14f643078abd9f41e39f65d078fe39b41e18f64d078eb39d41e2c0e5507a2839941ea2fa093ea283c7ffcf20f4b1d2c83d3dacd20f0abf2483c22b4e20f218919e95441e3ffe61078b1c9041e81f67e078b729781e2aca6e078fb29381e3d0a76078eb79581eeff66607841a9181e3c227a07a5039681e157e6a0784569d01a940f1fff3903c2b44a40f0a713103c2d2c840f7c5d3e03c2a2cb80f091b3603c5fd4980f567b23dd5d01efe52540790c49901e18c2440785dd9e01e18f658078bdd9a01e14f648078e7d9c01e160e500784239801e2f0e400785289ffee7d3a3804affdd13f4dff774a927fdcbd543f8d77fb8fff95fee127e67fba58e91feed6167bfba7b596feedf266bfb855f92fee2b5e73fb845694fee172263fbb57d90fee43127dfb8630977ee2f426dfb85dd937ee3f7675fb863d957ee2f7665fb843d917ee14f679fb8e7d967ee154e69fb8a93927ee14a271fb8fea947ee142261fba814907eeddf67efb85df97bee10aa6590b77dc25349df750ad3b7dc552cadf70b4b337dc5c2c8df70a8b3d7dc232cb5f71e5b257d5abeed15260b2a57dc59c4e5f72189297dc3184c5f717a1217dc2eecf9f71fbb2e7dc5eecd9f7087b267dc73ece9f717fb2a7dc541cc9f70a51227dc7ac4f1f70a112c7dd40a4d1f70c89247dc2524e1f71cf1287dc7db4c1f70a6d044e503ee3ffe7f7bb9bd97dee127e6f7ba58e93dee9ed6777b855f95dee115a677b9d2891deeabba7b7b90c496deedc526b7b98cb92dee44062a48b9bdc7ffca6f7083531bdda5ec86f708ad3ebdc7cb4baf70abf36bdc2efc9af70ad13abddc734aaf70a7132bdc2d2c8af70a8b3cbdc246cb2f7567b0bfa5a5ee3ffe497bb33d9c5ee157e517b8568985ee14e2417b85a59f9eef8ba5e7b85459b9ee12364e7b8bfa9d9ee80f6567b84769a9eaccf73a51233dd5774f4f717152d3dc86243ba96a7b8400929ee2ce2727b8ae9949ee15a2627b9f6a909ee74ae7c7b8538971ee113a6c7b8aa5931ee3a96747b8fd6951ee10da647b8b85911ee1116787b8b19961ee1196687b8ec5921ee1496707b8e78941ee124a607b9e2a99aea80f71fff3fddc2efcbf7759dd37ddd5eec9f770abf3bddd1eece89557bb9d2899eee43123470a3ddc2004f77716712dddc2b44d7773ed525ddc29c4e777154b29ddc752cc7770b4b21ddc5c2cfb77088b2eddc2a2cdb770b0b26ddc232ceb771fcb2addc76accb771d1b22ddc762cf3770a4b2cddc31acd3770aeb24ddc326ce3771f6b28ddccfc4c3776bc520ddc5a94fd7717452f5dc7d14dd771cf1275dcc9d4ed773c552b5dc2274cd771701235dc30a4f577437d328056aee3a7242bab55dc545c3da54abb86029caee6e6a1ed2a95dcd734c577399b297550aee3ce27cbb8ee9972eeabb66cbb8b22932ee2a8a74bb8bab952ee2bee64bb8577912ee123e78bb844f962ee196668bb854f922ee3a1670bb8f77942ee2d0660bba81d902ee2bde7f3baa9d97cee17de6f3b8a9693cee6dfa773b96df95cee7336673ba97591cee139e7b3b9f0e96cee13866b3b84f392cee2bce733b8ef394cee2f76633b843d90cee14f67d3b84b3974ee2e0e6d3b8623934ee184e753bbf2582162aa7708ad329dd40148a7717153c9dc7a14b2771faf349dc267492775a3b389dc2d74a2770cc3309dc2f8c82771da33f1dc279cbc771de7371dc5eec9c770a7b3b1dc305cac770c27331dc245c8c7744fd3d1dc554c29a55a3bb21d9a8ee3fde4a3b84969c8eee39a523b9ae6988ee7336423bb7c99f0eea5d65c3b85979b0ee139e4c3b92129d0ee1386543b9b129f4cac877099d221dd13f4f07728152c1dc7f1cd07715a3241dc5eece0771e231657540ee9fb6603b9506900ee963a7fdba7b597f6e17de6fdb845699f6a9fb70a2d3bedc54b4afb70bef33edd40148fb7)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e65346bcf15491af1fb5386bc5ed4a1af1701306bce4f481af08cd3fabc324cbeaf090d37abc78349eaf1d5d3babc54a4aeaf2e1d33abc2a646579475786009ed5e3ce25b578fb09ad5e11c24b57842b9cd5e2a7253578ec298d5eb2ae43578f969f55e115a5d5785eb9b55e3bae4d579d2b9d55e7daa5557b4b39955e13ae4557bb089e55e2cc20c50acabc5984458d695785169255e125a4896b8abc5d5ca2af0c4f30abc54e482af1d853f2bc59c4bcaf1fff372bc59849caf28ab3b2bd065cacaf7257332bc7cb48caf08ad3d2bc7fbcb4af0bef352bce95c94af3ed53a2b5c95e2ce252578fff9895e8ff2425785f79f15e437a5c579f6a9b15ecf2e4c579d2b9d15edaba5457b4b39915e70ae44578aa59e15e169658578b859a15e1516485784659c15e3f9650578e9d9815e3ed64057848d9fe5e2fea5f9784769be5e113a4f9784369de5e39e25797bb009a402cf2f080123cbc59c4f72f0b452dcbca834d72f0ad125cbd2044e72f532529cbc29c4c72f154b21cbc752cfb2f170b2ecbc222cdb2f08cb26cbc7f2ceb2f15cb2acbc2baccb2f760122cbd8174f32f1cf12ccbd2e74d32f16e324cbdbdf4e32f6c7d28cbc2904c32f0bf50e8a5065e145a7e978a9697a5e99f20beeb74bc774c9d2f1da53b4bc7e94ad2f35b1334bcf6148d2f1d3b3d4bc22ecb52f170b354bc562c952f154b394bc7b2ca52f5cd3314bd9c5c852f0a2d3e4bc54b4b92f4897364bc5d5c992f0b333a4bc313ca92f1fef324bc2fbc892f15393c4bc5984b12f1d85344bd3fe475954897bf8b9c25e10ae5097a3339825e2cc240978ec288b1afe2f43d92f8bc74e4de2f16e5278bc7614ee2f1d4f2b8bdff9c6da96717a9b391c5e98ce7b1795ea96c5e15ca6b178a9c92c5e2a9e7317862794c5e10ae63178ea790c5e74a27d17aaee9b39aba2f1fff368bc27a49a2f55173a8bdab9c3a3d55178fff9945eb82e451784f29e45ee2ce5917a50b9a45e2bfe49178a9b9c45e12be511784bf9845e29fe41178eff9f85ee6425e178eef9b85e3a2e4e178b8b9d85e112e56178bdd9985e14f646178abd9e85e39f65a17863d9a85e2c0e72a8a50bc742ce42f08df290bc7dfcc42f0cb7210bc7bfcf82f17ff338d5705e3ffe6c17a80b9305e171e7417846f9505e3efe6417865b9105e3bfe78178f7f9605e2ffe68178fef9205e3a727017b97e9f9f2a02f6be7300bc2414802f15853df35ff9e133a5fe7b94d9bf9e6a664fe7a9459df9ed13657e78ed199f9e2b4647e784619169af7cf0b452df3d0b9cb34d6be78fff92f9efbce73e7b573825faa7cf17a731f3df66c87cf0c5315145f79e3ffe5de7adb39b79ef9ce4de7b5739d79e2bfe55e78a9b9979e151e45e784af9e79e29fe59e784429a79e2a5a49e784969c79e3bbe51e7855f9879e177e41e7b3739fb9e17fa5ee799099bb9e15164ee78b9d9db9e6b625ae6ab73c5f8c95cd66e79d2891b9eabba7ae7a3139711ab5cf08b92cd35ab9e110a72e6a573d7d9c15a572e7845c94b9e168a62e7ad5d90b9e2f9257a6be73c2214b9cf73d9295d5b39e133a4ce7ae239d39e2c2e54e78bdd9939e3c4e44e786539e39e12ce58e7bfb39a39e3fba48e78b2a9c39e2daa50e78b8a9839e3faa40e78f119ab6afecf0c95227e57d9e3ba66f67862993d9e172677678f9c95d9e1766676784e291d9ef9ca6de0bdb3c7fdc9acd5b6785169ad9e11724b6784429cd9eb34e536795ea98d9ebb5a4367aeb39f59efe061cdeaeb3c7cb4dacf08ad059f5359e3d3e75678e9c93c4aaacf08ad32b3c567cf5f945678ef29e59e180a59679c3287b1ad2cf17ad24b3d650c113971678fff9459e151e61678e8582e3a82cf16713f33c574cbccf2c5f3733c9c7c9ccf0a9d3b33c2bcc6bbd56678fff9999e3a7214fea333c7ffcf4cf1d390a9b5699e3ffe6a678e9c857fa94cf1e713933c5fc4a4cf1ffb3133c5eec84cf08fb3e33c73ecb8cf1d110f285b19e196a1dd4a633c302ce8cf1da52a33c7e94a3b96467859882e2288cf099d3c33c740cb0cf0c830fee5a19e2d061ff6a433c245ce0cf15172833c29ecc0cf1e7b2033c5becff4f1de72fd3c289cdf4f165127d3c568cef4f1cf50aea55e9e3b4a67a79ad891e9e4ff27ba78e9d96e9e2e766ba78f9d92e9e785a73a7860c94e9e2e1663a7854590e9e3d167da797de9769e3e566da784359369e175675a78b959569e592a65a796c382ce28b4f1fdd3cd3c7e4cbe1559a78f4e9a69e2ba649a78fff9c69ec54e51a785d19869e3f4641a78b9b9fa9e131e5ea78f8f9ba9e16be4ea78ebf9da9e15fe56a784ff99a9ef54e46a7bd7e82f7af54f0bfd2d53c2f7cd54f16832553c2ffce54f1d2d2953cec342ea562a78fff90a9eff167ca7ad5d9729e2bfe6ca78a9b9329e151e74a78e8f9529e12be64a784bf9129e29fe78a78eff9629e3bbe68a7bf439229e145a70a78a969429e125a60a7855f9029e177e7f27860097c9e133a6f27a62393c9e924e77278f7295c9ee64267278e8b91c9e162e7b278b8b96c9e2f766b27843d92c9e14f673278fe394c9e2c2e63278fd390c9e18f67d278eb39749e67a66d27842a9349e89fa7527864a9549e152a65278fee9149e3b0279278fc99649e12426927b19985b4a924f1fff3893da89ca24f162f3093c2d14824f17c93f13d3aacbc4f1d6f3713c7a149c4f33053b13ce944ac4f55dd3313df5748c4f16173d13c5eecb44f096738835a89ed84e4a278b0b9c89e122e52278bdd9889e14f6422785dd9f09e3ff65c278b7d90e1ad84f1fff2613d711ce84f0ae52a13c5b94c84f15652213c7a14f04f1d6f2c13d409cd04f0c7b2413c29ece04f171727635409e10aa6027b4a39e31a804f0c013fe3dca6cbf8f57c737e3c86249f8f75293be3cd104fe5157c784ce99f1e177647c78fdd9ef1e2f765bc7843d9af1e39f64bc78afd9cf1e3f8e53c78ed398f1e2ff643c78fd39f71efb7a5dc78bd09b71e18c24dc7b4e39d71e3fba55c785f19971e192a45c78a699e71e2daa59c78ee68d312d38f) (ReplayFast.packedGroup 6 0x694f84b39253e3ace714f8bb39453e2f76614f853d9053e2af67e4f8e7d9793e164e6e4f84f39393e180e764f8b8b9593e12f6664f8b779193e17be7a4f8f6f9693e10ee6a4f856b9293e13be724fbfc79493e3bb2624f8f779093e4a627c4f8b6b9713e3fb26c4f8bec9313e179e744f84579513e6f5a644fb8509213a889f1dc13c27c25d4b09f16cd3427c79f44ce9484fbd1993e4ae09f170b2827c2a2cc09f0a5b2027c2b2c62bd7f8f8f2797e3e2a5a6f8f8b6f93e3e971e778f848295e3e15ca678f8b4f91e3e3dde7b8f8b6b96e3e2fee6b8facd293a4a971f169f39c7c7bbca71f16d731c7c5fdc871f1d393ec7d66949acd5d8f8e9c9ea3adb1f0b0534805363e133a758f85439563ebdba1e86b2c7c2d148b1f17053cc7c2b44b31f606d0f325a63e76fe0c00a4c7d9bf43fb9718f85c898b72a31f080130c7c29c4831f4e5d06385fa3e189e5e8f842b97ca2dd1f78392747dd84413ad768f931495e82ad1f35b132ae59a3e2f76468f84b398412f51f16df2d47c54b4d51f0bdf2547c5a7ce51f1eef2947c5b5cc51f1edf2147c5fdcf91f09df2e47c5bbcd91f0ad72647c21dce91f41e12a47c793cc91f08852247d0314f11f2bd5310d5623e3dd2688f8b9087bd2911f16173847c785ca11f09173047c5eec811f087b3f87c29ecbe1f09673787c5c1c9e1f1de73b87cc05cae1f70390ed159c3e150e470f8f439ec3e130e5b0f8bdd9ac3e14f64b0f8f3d9cc3e12ce530f8ef398c3e2a2e335ea187dd81413397d0f8b199743e158a5f2cb687c322c9a1f209f2f2e5d43e2c66550faf9687572ca1f1fff2287cd7e4f21f16cf2c87c260c3bfd690f8fff9243e3a72710f849c8533aa21f1fff3087d483c821f0b8f3f07c237cbc1f1f7f3707c32dc9c1f16cf3b07c77fcac1f0a9f3307c7bfc8c1f17ff3d07c260cb41f153920255a83e18ca4c66a507ca5a4e41f29c11a7c5483e3ffe620f9afc9083e8eee7c0f8aff9703e2a6e6c0f85479303e3a3e740f84af9503e12fe640f8a7f9103e299e780f8ec29603e97ee680f8ff99203e13ca700fb9909403e3a2e600f8b8b9003e2f767ff7853d97fde150e6ff7863d93fde3ace77f7935895fde8fee67f7851695bda8fef1fff3dfbccaacb7ef0abf35fbc54b4aded4bf7849c9cfde3ffe53f7b6fb98fde145a43f7a61e9f7de2a5a5df7918382afadbef79f726fbc302cebef1da52afbc7e94cbef0c6522fbc861c548d79f78fff967dee3ee69f785df927de3e5a78f6b8fbc7ffca3ef166130fbc87ac83ef53613f7bd5bdcbdef32b1377bc2afc9def17052f3b5dbde3e2a565cab7bc7ffccdef1d19237bc5464f5ef61052d7bc8f9cd5ef1d6f257bc5c14e5ef70ad0ad754bde180262f7854390bde3f8e7cf79fc3973de3a326cf78a8c933de3baa74f78aea953de2ece64f78b60913de15422d50bc7bd6774b1ef0855347bc575491ef261113585c3de177650f78ffd983dea2fa40f7a8ce9cd72feef1fc72fbbc309cdeef17bb27bbc29eceeef0bbb2bbbc7fecceef16fb28be51dde18027b7784ce96dde3a166b77b13b92dde3d92737784e494dde2bee63778e8790dde111e7d778ac7975de29ba6d77847b935de2a7275778ec2955de3c3265778b43915de3d0e797784c3965de10f66977853d925de3cf671778f73945de3bce61778a8b905de3b467e77b36e9b9dabcef3ed522eb5b9de3ba64e7784079d9de2b8656778b39999de13a6467785169e9de3e5a5a7784569a9de3c1e4a7785079c9de2e0a5277aed6918dac4ef0c01213bc2674f8ef60b72e3bc2bbcd8ef1f9f263bc597ce8ef175f2a3bc2a04c8ef1681223bc2374f0ef16dd2c3bc593cd0ef1539243bc7614e0ef16613ddb541de3ba660778b6a901de3f8e7fb7861397ede144e6fb78bdd93ede14f677b78f3d95ede3a2e67b78ef391ede2a2e3f46bddbdff24b76f1fc735dbc209c976f0c2739dbc289ca76f162731dbc5eec876f087b3edbc29ecbb6f1e7b36dbc55ec9b6f0bfb3adbc221cab6f1f4732dbc305c8b6f1d173cdbc77ecb36f170734dbc5d1c936f09c738dbc779ca36f151730dbc561c836f15a33f5bc9c44bd6f1d19375bc26a49d6f1dd33b5bdf2dcad6f0bb3335bc27cc8d6f0bf33d5bc8414b56f1ed3355bc734c956f1f2d395bc29e4a56f1679315bc2814856f27c50b585f2de3ce25cb78ee99b2de3c664cb784e29d2de3bc654b7ab70992de13a644b78f969e2de115a58b78aa99a2de17f248b78bfc9c2dedbc250b79f0b87792c16f099d205bc774cfe6f7c372f9bc310cde6f0a43279bc590cee6f1e372b9bc5d74ce6f08cf239bc2a8cf66f15392d9bc7614d66f09e7259bc579ce66f1de7299bc5eecc66f087b219bc29ecfa6f0bbb2e9bc329cda6f1707269bc5c9cea6f1e872a9bc309cca6f26b1229bc9c44f26f1d192c9bd68dcd26f1e3f249bd44dce26f17052f1b544de180261378aea904de3baa7e379b6395582bc6f0a2d371bc7cb49c6f08ad3b1bd4d9cac6f1dbf331bc32fc8c6f3a573d1bcfb54d2cd5a3786009a8de5be24a37b01b9c8de2eaa5237844a988de3b0242378b90827d2f86f099d2e1bc774cd86f6fd7261bc298ce86f16632a1bc5accc86f1eb3221bc7cdcf06f1f5d2c1bc24ccd06f0acf241bc54e4e06f1d85281bdf56cadc160378aea900de3baa7fd79b6397f5e112a09a8b7ebc5c148fad4fd78b309e0e2efaf1cfb2bebc301c9c1167d7b63e873c28faf4dd73debc20dcb7af174f35ebc54e497af1d8539ebd0f5ca7af152d31ebcaf54fbad43d7a96e87cfafbaf21bd2eebcfb54dbaf45d733cb5375edd2e75d7b8ab9575ed2ae65d7a3ab9ebf28baf08013cebc59c4b3af1e9d34ebc574c93af1fff38ebce95ca3af6d5d30ebcd65c83af38573f6bda59cbdaf154b376bc752c9daf0b4b3b6bc5c2cadaf088b336bc2a2c8daf08cb3d6bc7f2cb5af1e9b356bc556c95af1d3b396bc236ca5af1f6b316bc246c85af17f53e6bc23b4b9af089d366bc7eb499af086d3a6bc58cca9af1cf1326bc78c489af76013c6bcdafcb1af)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163730cf5617e2a7e685f8b1f9217e13ae705fa02f9417edcb6605f858e9cf6280bf17d93fcfc7f64bf3f0caf37cfd427c2f9d4f9fb6cf9de7efb3e579fb5cf99e7e2a7e479f8b1f9ee7e107e5b9f8a9690972d73f64bd25cfd4e7ce73f173730be54e7e8dfa639f8b1b90e7e84ba1dd6becfc2584bb3f617d0f6b5b67e8d3e4d9faacf9d67e98fa1ed6aacfc3004cb3f1e7122cfdff9cf33f1f612ccfc2384d33f14e124cfc58dce33f09d728cfd92f4c33f2a0d20cfcb6fcfd3f399b2f4fcd734dd3f7cf9274fcd6c4ed3f76bd2e1555a7e3b4a669f8fd2966328d3f4c7d0a9f5ea7ed53e5a9f8b9b9ebf2d53f749f254fdb27ce53f609f294fc3004c53f1e71214fdff9cf93f1f612e4fc238445596c9f8feb9327effce173eba4fc5834a93f609f324fc7f5cfcf9449f85ab9e27eb87a589f8bec9a27e3fb2489f8e979c27e3d9e509fb8948de9ac13f2d25204fd7c7cfe3f09613d7e57c7e9e3e6f1f8eeb9ebf29e3f1e9d3b8fc7ffcae3f17ad338fdd47c8e3f16373d8fc7674b63f085d358fc54b4963f0ad1398fc29c4a63f174b318fc7a2c863f1edb3e8fc200cba3f7a5d368fc83549a3f340310c45d47ef43e551f8a969947e15a2451f9f6a9e47e57aa591f85389a47e113a491f8aa59c47e3a96511f8b859847e1116411f8e8d9f87e2b965e1f864d9b87e67e24e1f8f469d87e2d1a561f85719987e146a461fade58c9d2f43f152d2d0fcaf548b396a1f92b7891c2943f0c01390fc79c4a43f59dd310fcfdbc843f43d93e0fc2584b83f08e1360fc7384983f15973a0fc2d5ca83f1fd7320fc58dc883f17373c0fc275cb03f62ef340fcdc9c903f358f380fc2154a03f1dd7300fd42f4803f08853ff7c5eb4bfdf3ed537f7caf549fdf089d3bf7c7db4afdf1ef533f7c329c8fdf0aa73df7c5eecb7df087b35f7c279c97df0b1716605cfbe2f7653ef843d98fbe13ce43ef858b8e342fbdf45ef2ef7d7bbcdbdf16b726f7c733cebdf0a4f2af7c2d3cf3dd65ef8ac5859aa8bdf5eef0fbb5e7be109e59ef8fa79a7befdde4eeea4f7c226ce3df0c9b28f7c5c2cc3df088b20f7c596cc6b97eef8fcb97bbe3b0a6eef8a9c9655a9ddf46ef3b77df9f4addf6097042b59bbe3d422d24a377c7764f5df0ae52d77c78e4d5df15392577d6774e5df178f2977d443cc5df1ea1110450bbe57aa744abe77d553cb9df43cf3677c28b499df1d393a77c21dca9df74af3277c241489df16e53c77c5594b1df1f653477c761491df15853877c737ca1df0bdf3077c5a7c81df0ad73fb7c793cbedf1edf37b7c5f7c9edf1eef3bb7c5b5caedf17f733b7c277c8edf16ef3db7c5b7cb6df56af35b7d4dbc96df1fd939b7df5bc179d536faaed98dbe3b4a436f8fd29ff4afadf62212eb7c2674dadf6ad326b7d1ebceadf626f2ab7d7ca4cadf269b22b7c279cf2df15e72cb7c5f9cd2df17bb24b7c21ece2df157b28b7c761cc2df09a720b7c77ecfcdf17072f37c311cdcdf09fb2737c2834ecdf4f932b37c2264ccdf60052337ce014f4df21e32d37c2844d4df0ac32537c5f44e4df39092937c2ef410b1626f8f01909be2e067c6fa742971be11a66c6f9fdf931be12ce746f8eb3951be16ce646f8bdd911be14f6786f8f3d961be39f6686f8afd921be108e706f8ee3941be3b4e606f8603901be2f0e7faf8ad397ebe9f266faf98cb93ebe141a77af844c95ebec00a67af84ca8d3128f5f7ecf3dd7c3004b75f1e7135d7c774c975f6ad339d7d7ca4a75f712931d7c9a6c875f77293ed7c279cbb5f15e736d7c5f9c9b5f17bb3ad7c21ecab5f157b32d7c241c8b5f1d873cd7c5a5cb35f0c4734d7c27ec935f6e8538d7d3e4ca35f0bb330d7c2264835f465d3f57c95a4bd5f60053757c5fc49d5f6d8b3b57d83843b0156af8f5099abe3dde46af8f6f932baf55f1fd92d57c574cd55f0b452557db63ce55f17c92957cdd64c55f0c792157c2894f95f17192e57c58ccd95f1fb314cf532beef9e5f28ba57c7bbca95f17df3257c7b7c895f70af3c57c5b5cb15f1e4f3457c7a0c915f50050e6f5c2be13d250af8b6b982be39be40af85ef9fcbe2d3e5f2f8bfb9bcbe13be4f2f8b779dcbe2dbe572f856b99cbe125a472f84429ecbe15be5b2fa5979acbeda5e46cca597c745ce65f17172997c5eecc65f0a7b2197c585cfa5f1d672e97d3a14b88d6d2f8ed8934be66d2752f8585954be3e16652f8645914be2e16792f8445964be1516692f8b15924be16d6712f84b5944be2e76612f9ad8904bea00a7e2fa742978bed45e6e2f8eb3938be179e762f853d958be3fb2662f8603918be2e2e7a2fbbd2968be3f8a6d8eb517c2ff4945f4e853917c259ca45f15673117c759c845f17bb3e17c21ecb85f0a7b3617c7b1c985f16173a17c325ca85f1e973217c301c885f17173c17cdeb4b05f7b053417c22bc905f17d93817dde94a05f1fc53017dca14805f3d853fe7c29bcbf9f1da937e7cb5a49f9f0cb90ff45df3e9d0a57cf84b399f3e3ace47cf8bb39ef3e2f765bcf853d9af3e2af64bcf8e7d9cf3e180e53cf84bd8c65ac79f5d1704e750f3e939e4dcebee7c775c83c15dcf8b9d95a3adb9f16d720f05373e3dde75cf8bef9573e2dae65cf8f6f9173e3c9e79cf8a9c90782b39f1e9534e7c30443d6949cf84f49c73e13be51cf8b779873e3dbe41cf8bfb9e33afd9f1dd32f67c780cdd9f17032767d3a14ed9f3fbf2b67c259ccd9f15672367c759cf59f17bb2d67c21ecd59f0a7b2567c73ece59f0b072967c211cc59f1e972167c301cf99f17872e67cc65cd99f4f932667dba14e99f08992a67c2eccc99f60052267c7b0c7d0978cf8f779633e2dae68cf856b9233e10ee70cf8b4f9433e2fbe60cf8b6f9033e17be7f4f8e9c97d3ee69e6f4faba793d3e3d42774f84429ad3aae9f5f2933a7c780c8e9f4e853da7cfefcb69f367f04b35ad3e9ace4b4fbc089e34ae69f1ffb29a7c301cc69f160721a7c5eecfa9f0a7b2ea7c55ecda9f09e726a7c759cea9f089727d25553e2fbe654faec79153e17fa794f8f419653e9d0a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb018e9da2c062b96f3018455acc063fd6d3018aeda4c061576e301c680a8c070202c3018b80a0c062b82fd018be0af4063b82dd01a3dfa740612eaed019434ab4078a02cd0184119f43b1a0308017a80e64056a03627f64807540618ca42feca80c73c5ca031ced62806940613c26c7ce280c59c50a031cf17c80c5894c581b9018400b64062f026abecc80c5c65d2037e7f5480db9fc2e01c9018400a24062ce2f10185ecac406941ed1018bc0a440613c2e1018b80a840639e2c1018b128e953020308017f00c7a757c0315d36f00c7ffd3c03178137df7b8062c6e7fb8d700fa0059c03b6014700c58ddec031d392f946d807c802d6018516a580693bae6018496a98061762c6018bd8a180617aefa01bf8bae8063a72da01969ba680666d2ea01b714aa8062dcaca018f42a28061616f2018f85ac8061916d2018b28a48063cdee2018b85a88061116c2018545a08061622fc018f95af00610d6dc0185b5a70061356ec018595ab0062e76cc019ad8a3006f55ef4018fe7ad0061632d40198a0a500647020aaef200d7eb5480333696200c74e5080398017c00c8b1d700308ad6c00df73c2a9d98018ec29fa3bd00317575400c787d90031fef4400c2fbde003092d5800c74e5a00308ad4800d7eb5c0032ecb2802680063ce2c0018ee9a00068efe7fff8b2297ffe3c8a6fff8aa293ffe2eae77ff8f0f95ffe2de267ff8ff791ffe2bde7bff8e9c96ffef9f26bff84e792ffe125a73ffa77f94ffe17de63ff845690ffe2e2a7dff9a99977fedc526dff9238937fea00a75ff8ed1957fe3f8e65ff8413917fe2dca79ff8ac2967fe2f7669ff843d927fe3ca271ff84d3947fe3bf661ff85d3907fe18227eff855a97bfe141a6eff8be8831329dff7c5d3b7fdb43cadff3369337fc313c8dff1d853d7fc5c14b5ff42ff357fd737c95ff0bd9397fd363ca5ff1d19317fc2f249afd42ff84009f3fe10165cff86059b3fe3b4a4cff8fd29d3fe6b6254ff8e9d993fe167644ff8b859e3fe111658ff852d9a3fe105648ffbfbf9c3fe143a50ffb960983fefd8240ff8468901b2feff08012fbfc7c74deff2e0927bfc78c4eeff0b892bbfc21c4ceff15c13a5651dfe90fe7b7f8e9c96dfea6fe6b7f8a9692dfeda1e737fb6bf90dfaa6ff163731bfd85f42c7d437f99b49f5fe10ae5d7fa37e8253adaff6e8f20f0535fecaba757fb4bf9b572aaff08252a56595fe2e16457f84459e5fe1196597f8ae599f5ad2ff0a8b24bfc256ce2ff0bab28bfc29acc2ff158b20bfc53accb1d7e7f8400979fe2b8247beb73fc20049cff16713b3fc5e04acff1f81333fc21048cff6c7d3d3fc73c4b4ff1e31353fc21c494ff0865393fc2e942d31527f8aca82752c4ff0801213fc59c4f8ff15c12e3fc2244d8ff1701263fc73c4e8ff1781363e551fe1002647f8ae0911fe1922787f8b80961fe3c62687f8fc0821c290ff1d39383fdfefca0ff08ad303fda87c80ff09d72f945fefe3bae5fbfb0be820fadf7f1f8127dfc3104ef7f1d352bdfc5634cf7f093d1d8851efe10027bbf8f4e96efe2f82444eb5dfc5d5c977f0c4f39dfc57bca77f09cf31dfc7614877f28ab3bae5f6fe3ce25dbf8ee99b6fe129a4dbf8f969d6fe81be55bf8bc2996fe2c8a45bf8f229e6fe128a59bf8aa29a6fe3aae49bf8bab9c6fe176e51bf8f7b986fe39de41bf860f9fafe3c3e5ebf8f8f9bafe19664ebfa2ef9dafe3d4256bfa9ef99afeca7e46bfac5f9eafe189e5abf8a9c92afad57f0c410f1a52afe133a72bfb38794afe744e62bfaaef90afe3a327cbf8f0b972fe2a2e6cbf99a2932fe10f674bf8f3d952fe2e0e64bf8513912fea26e78bf85de87752b17f4f3f345fc273c917f1e39385fc8824a17f1fc7305fc289c817f17bb3f9fc79ecbe7f0967379fc545c7b8d4f3f8e9c9dcfe744e573fa3fc99cfe17de473f99b49ecfe2a5a5b3f85859acfe19164b3f8b459ccfe2e16533f854598cfe3d16433f8aa59f4fe10d65d3f85b59b4fe2e764d3f8bd59d4fe6b62553f8be49963aca7f0905229fc2b94f27f16e52c9fc7614d27f1e85249fc313ce27f1faf289fc2684c27f15a1209fccda4fc7f0b0b2f1fc7c2cdc7f0c8b271fc5a2cec7f170b2b1fc222ccc7f0a8b231fc7a2cf47f154b2d1fc7cacd47f086b251fc2dace47f089b291fc26acc47f0b2b211fc5cecf87f171b2e1fcd6c4d87f33f1261fd60fce87f09cf2a1fdb63cc87f7aaf221fc3094f07f1f511980560fef9f2683f8af7920feefbe703f85f7940fe2a5a603f8bd6900fe15a27fdf843897f7e3d1a6fdf8b1893f7e15c63944bbefdb8a4afbf353333efdca6c8fbf16513defc568cb7bf244135efc2c4497bf1dc339efced04165d53df8eec98f7efbbe43dfbe6f8313afbbf1d852eefd9b7cdbbf670f26efce89cebbf488f2aefd4bdccbbf29251ee35177ee5be79df86279677e3b0a69df8a9c9277ec3be71dfb36f9477ea21e09ceb0efd9b7c83bf09cf3f6fc2f64bdbf0b2f376fc59849dbf52f73b6fd9c3cadbf3a27334759b7e2cc246dfa97b9eb7ece1e5adf9d139ab7e2f764adf84b389d72e5bf09e9296fc2214c5bf6cdf216fc7764f9bf17d92e6fdc63c165d6cdfb1e79337e3c7274dfa46f9537e744e64df90c49137ef3f278df85f79637e2a5a68dfb50796b9a91bf1e85386fc5614a1bf1faf306fd5a7cc54d40dfbef79fd7e13d25f5f8e9c9bd7ecebe4f5f85cb9f9f2eebf1cdb2bafd8a742db5675fbdaf91d7e29ae7afcbdafc2004b6bf167135afd287c96bf090539afc5b94a6bf156531afc7d9486bf1e853eafc5614babf415f36afc25449abf15513aafc7544aabf159732afc56dc8abf66ef3cafdeaf4b2bf1fb134afc552c92bf170b38afc79aca2bf2d6930afd427c136d415fb3779f97e893e5e5fbd4f9b97ea4be4e5f8feb9d97e187e565f92b79997e735e465fa35e9e97e18025a5f842a9a97ea5664a5f8ba09c97e3e2a60bca92fd3e7cc4bf7d9f212fd617cf8bf64bd2e2fdce7cd8bf0c01262fc79c4e8bf617d2a2fc7d84c8bf08e1222fc5384f0bf) (ReplayFast.packedGroup 6 0xa521a3afb1486bb5a85218600be4863ce2b921bd7eb648629c299218eebba486115aa921cf10b24862aca89218ac2bc486e31eb1218f2bb44862fb25f1ac890d76b5c243089d5090c296d82431e5b4090c5c2dfc430a8b5f10c2c2dbc4308cb3959678864a6eee21852bab8863fb27ce6e710c5d5d1c431cef7b10c2fbd6c431d396b10c22b52c4350057310cd4cd4c4309056310c5b950c431d857d10dca6d74430c4f6d10d237d344317d97510c7f6554430b2f6510c9104139d8a218b38bc8863d42b221fbc0b4887fa8292218babb888639dea2218f0fb08863e3e82218ff7bf086125abc21f5e0b7086189e9c218442bb0861342ac218ad0b308666d28c218585bd0863e16b4218645b50863a7294218b85b90861116a4218545b10862a96842184e5be0863c36b821844db608614b698218f25ba0861056a8218565b20862e7688219ad8bc0871f82b02185f7b4086115a9021a802b8086dc52a0218b72b00863d0a80218b28bff063f5ebfc18588b7f063a629fc18438bbf063ea2afc18e78b3f06184a2444c7e0e9f05ef83089d5be0ee105af8317ad4be0ea905cf8317b52c9869f063ffec7c18476a1f0639dafbc1860eaef06573edbc18bfaa6f077c823300f5e0c2005578309e965e0c76151783153979e0d2afd678308ad69e0c2fbd2783170571e0e3b054783091d61e0c23b507831ced7ee0c53b57b830c1d6ee0e57053b83170b76e0c5e2d5b83089b66e0e0d051b831dc17ae0c26c56b830b4d6ae0e45043b4195c18400b97062ce2a5c18ae9b1706161685c18465be7063a76b9c18e78b67062c6699c18468ba707c382a9c18ee0b2707928289c18b80bc7061536b1c18bc0b4706151691c18ee596f2bc3831fff50e0c21c583831d4b40e0c2d2dfd83088b5f60c2a2dbd830c9b4f60c2aeddd83091b5760c5fd59d830ae3347463b07c982f6c1dd60adb070682d6c18b85a5b063a76e6c19ad8a9b06113ac6c18f2da1b061516fac185a5aa503758308016d60c59c535831dc17560c78c5558309b16560f73051583170b7960c2c2d658308cb6960c74ed258317017160c73c5458335b16160c5e050583089d7e60d6f2d79833a3d0b2d7730610029cc18b38bb3062f16acc184e5b330614b68cc18ed0bd306113ab4c18bc0b53066b6294c1ade5893c3c98308015260c59c589831fad4260c5eb5f183086d5c60daefdb183bf414c60c7705d1831d315460c78c5918309b14460ccc05e1831cf15860c2d15a18308414860c232dc1830acb5060c5c2d81830a8b4060c21adfe830bab13866fd061002df418ae9a7d063ffeef41c1a0abd062e16cf418585a3d061196f7418fe5add063b56d7418f4da5d063a76e7418b19a9d075482c7418ae0a1d062e02fb418fc0aed0610e2db418ea5a6d061696eb418445aad061516cb418635a2d061236f3418bfaacd062f6ad3418b66a4d06119ae3418549a8d06121ac341859c8a1930683154b54a07f5079c827afcdea0c23b5ba83b8414ea0c2275da8317b555206b5061002cd41852da35074882f541844ead5062b82d54194549919b2a83080172a0c2c2d4a831f0b62a0c5c2d948185418b38be50639dab941860eb650639e29941e4a0ba50611a20870d4a0c2b4410e1c9418400a25063b82f14184d8ac506169ad1418b80a45061882168cf0a0c2275428314ed60a0da3a502830ae30b197f90639e2be41cb20b790611a29e41851abb90610e2ae4185a685a339c8346674720cf2b4f071f6418e78ad90639dad641861282e232c8316717320c574d4c8335b16320ea9050c83089d7d20c73b5748314ed6d20c73c5348316337520c23448615aa41e7c0859c39483088b4520e9105e483082b5920c5704c8cdd2418400a49062ba6e2418e76a890629dac24195cfa0906633efc418b25af1063c96dc418b85a71061116ec4184e5ab1063e16cc41859da31062e02f4418b19ad106158a7f2cea20c74c410e194418543b9106524a619cd220c20058883178b4220c552df083687f0ed06e1062ce2d84199b4a6106110ae8418585aa1063e16c8418645a21062e16f0418445ac1061516d0418aa5a410614b6e04184cda81061596c0418b9da01066b62ff81844eafe0610dadf818e78a7e063c62ef818438abe062a1a08cce7c0c21b51f0329ed1b5f7de072f02b7818a6bb5e0639de7afccbc0f1e05cf03173753c0c7c7dec01c781d000a1e075c02fb818a96aee062f5adb818e9ca6e07dc02eb81afd6aae06cd66cb8199b4a2e06fd1ef3818ec2ace072702d3818ff7bba0327031e7171c0c774d47038f0161c0fb605070382817ec0e92057b03ee816ec0c79153b0315452e6f7b6061002ad818b38b3607aa028d81b6aebd606cabab581852db56062cb69581d340b96061516a5818b85b1606111685818acdbe6061196b9818e95b66062b9699818455ba6061576a9818b8cb26074a028981b73fbc60639e2b1818b80b460639da91818f18b86062b82a1818be0b0606c58281818466bfa063d4abe8191b1b7a0610e29e81858697123dd035f295740c215d9d034fd74740c73eded0309fb5b40c5eedad03157b4b40c259dcd0317e71dab69a061002c6818b38a1a0614b6fa818b2daea062e16da818445a6a061196ea818af5aaa062b96ca818ff5a2a062faaf281d280aca077202d2818e78a4a062e02e2818e76a8a063c62c2818ae0b1403050308017e40c302d79030c656e40cd6c539031d3b7640c5c2d590317eb6640c226d19030a5b7a40c276d69031f1d6a40e0405290372c17240d03fc2e01a4818400b12062ce28481b2aebe20648eab8818545b620614b698818b2dba2061536a8818b85b2206111688818465bc2063a56b0818f55b42063fd690818aedb82061632a081c080b02062e0280818ae0bfc063b82bf0185e0b7c075e029f018438bbc0611a29500d780c21959e031ea50aac63c061002f7018ae9adc0611dad70195aba5c0693dee701a0d6a9c0688bac701852da1c062cb6fb018b85aec061116db018e95a6c061436eb018f4daac063bb6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe118adfb7846bb5a9e11b72dbb8463fb2ae118becb3846105e8e11922085abbec2316715b08c7a85ac23a4114b08f9045cc23174f5308c22158c2333694308c2c2df4231f0b5d08c322db423170b4d08c222dd4230a8b5508c552d9423082b4508c2b2de423cc115908c7cfda42343d74908db8a5c42316e55108c7a15842316514108d166df823096f5e08c2c45b82315bf4e08c74c5d82308715608c7d45ec81cc11fdb0a30462b7ef4119104ad04610aad4118fe3a50462f7653e6f208c7614957da4118f96b1046115a84118adfbe0463e7eb811fdb0b60462e9e98118ec2ba0465156a811e808b2046da1e8811be2ebc0462e0ab011da70aa503a02317054808e7b85c0230a3f5008c817d8023082f4008e9785ffc30ad15ff0ed385bfc308714ff0ebf85dfc31d1d77706bf861002cfe18600a3f862ce2f7e18ae9adf863ffed7e18aa5a5f863a96e7e185a5a9f862e16c7e18445a1f861516fbe18465aef863f96dbe18e9da6f862b96ebe1848daaf863cb6cbe18bfaa2f8611daf3e1844eacf8610dad3e1d520a4f863f5ae3e18e78a8f861622c3e18ae0a0f863f6afde1b13faf7862c66dde184c4a77862e02ede1ab36ab7862d5ecde185c0a37861526f5e18ec0ad78612ded5e185b4a57863a4ae5e1ae3689c434bc3167162f0c7ffd0bc30b0b7cf0c7c2d73c30c8b6cf0c5c2d33c3088b74f0c2a2d53c31e1b64f0c296d13c3082b78f0c2b2d63c3173b68f0c5fd523c335b170f0c23b543c3089d60f0c21b503c3aa417f70c73c57dc31e316f70c26252a819ee18bd6beb83ddc316715770c76959dc335b14770c2475edc31d3b5b70c22edadc3170b4b70c562dcdc3154b5370eb5058dc31ecb4370c838c10e1fae1d970aeb863b4adae18fd2a6b8614caeae19ad8aab867b0acae18e9da2b8769c2f2e1856889c6b65c315d36970e238525c3b4e17170c2b4545c308716170c552d05c31d4b7e70c2d2d79c3170b6e70c222d39c30a8b7670c232d59c31d3b6670c326d19c30abb7a70c796dc281b4e18400b5386180294e18a98b93863a62a4e18b80b138612de84e185c0be3863b02b8e185b4b638614aa98e184c8ba3864e22a8e18f7ab238654120a86c470c59c5e1c315d35870c2c2da1c30c8b4870c5c2dc1c30a8b5070c5e2d81c3154b4070c272dfec3089b5fb0c296dbec30cbb4fb0c2b2ddec3173b57b0c22759ec31ced47b0c53b5eec368e95bb0c73c5aec316334bb0c31cdcec308d153b0dfcb58ec3087143b0c54c43b41fb618b38aed863ffedb618442a6d861342eb6199b4aad861616cb618f85a2d861916f361b687acd862e16d3618445a4d861516e3618aa5a8d861396c3618f0da0d861136fd61852daf5861056dd618565a75862e76ed619ad8ab5877a82cd618bfaa35862f5af561844ead58639dad561e920bf9032ac3099d72b0c774d4ac3e86162b0c2e8d0ac30a637cb0c598d72c31eb36cb0c2cdd32c31f3774b0c2ddd52c31e8f64b0c5c7d12c31d5f78b0c55fd62c31cff68b0c7d7522c3093370b0f318542c35a6760b0fd18502c314d37f30c734d7cc31f2d6f30c22b53cc309057730c5b955cc31d856730c7a151cc31fbf7b30c7afd6cc30acf6b30c5dbd2cc31d317330c2b454cc3fa616330c21c50cc3386719b47e986541aba619ad8b6986b5ce9a618fecba9862fb2aa618497b29863b5e8a61c130bc98629a6b2618b0bb4986122e92618bddb898614f6a26185ddb098643123f80c130c7cb5f8c308ad5e30c7efdb8c3dca10f5f671863c723e1cf630c221558c333691c2b73186145a8c618a69bd1862c2eb4618f0bb5186122e94618bddb918610f6a461853db1186177684618ffdbe1863dceb8618b7db61863bce9861ad339256bd0c37dbf5430e418590c315974430c2edcf5f9f0618f4eac186199ad061a88c8233320c3c0617030c258540c31d573d7e701877f4280618febbfe86183e7afcdfd0fbe85bf4317854fd0c2d5cf5f9efa1ebd0abe86172ecfa18f7b9ebf31f4316717bd0c73c56f431e31316075e87144297a1d3d0b9e86125ad320d3d0c79c58f4315d343d0c774df7431fff5dd0ecc85b743d6a14dd0c5915d743154555d0c73bd97431e1f45d0c7c7de7431fef59d0d76b5a743dca149d0c74e5c7430c4f51d0c59858743170541d0cfb55fb433a575ed0ce15dbb436d5d4ed0c552ddb431d4b56d0c2d2d9b43170b46d0c222deb430a8b5ad0c232dab431fcb4ad0c76adcb431d3b52d0c326d8b430abb42d0c246df343d9a15cd0e2c842fe9d9a18b38a66862ba6e9a18476aa686ae5ac9a1c890a26862bdef1a1b5dfac6875482d1a18fd6a468610dae1a1be7ca86869baec1a18bdaa06863f6afea18b19afa8639e2dea184d2a7a862f4aeea19c9eaba86a1facea18549a3a862a1af6a18486ada86167228deeb50d6a7d2d43a6a17350c58dcf5f9a6a1bd7eb1a86133a86a18a6bbea8617aebaa1a333b6a86bb5a9aa1ee50baa8610aeaaa18ec2b2a862cc28aa1a7ebbca8639f6b2a18b7db4a8613f692a1bb30b8a862f76a2a1853db0a862af682a184b3bf2863d0ebca18bf38c243b94308854e50cdbf5d9433ed55650ce95d994338574650db575e943154b5a50c752da9430b4b4a50c5c2dc943088b5250c2a2d894308cb4250c7f2df1430a2b5c50c556db1431d3b4c50c56edd1430a4b5450c326d91430abb4450c246de14308015850c59c5a1431e9d4850c574dc1431fff5050f2c85814317f54050c23b5fe43089d5f90ea905be431fad4f90c21b5de4317b55790c7ed59e4316334790c73c5ee4309255b90d41b5ae430c934b90d43f5ce4308915390c7c458e430a934390c7575f6431e0d5d90c5c05b6431e694d90c58a5d64332bd5590d9c742fc1cb218ae9a2c862f5af321d0a0a44836643e3216990c2f5d26431fef3d7e78c87fa42a321ee90b0c862c6e83218f0f9ebf3fa4317375e90c7c7cf5f9dd21e710a74876a42ed2184f4ab4862a72cd21bd7ea3486addef52184568775b6a4317056a90f94852a4308573d7e794863a72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b6918c272d24630b6b7118c786d44631d9b6118c296d0463085b7e18c2b2d7863173b6e18cd6c53863690f7618c2215586316396618c30e51863162f7a18c56bd6863e4316a18def2d28633f6936c7790c6bf5aa4318b4eb10c682ce84318f32be0c6118a2dc8dc18c7ffdb0630abf4c18c54b5d063abd15418c776590639bd14418faf45e0630b0b5818c7c2da0630c8b4818db43dc063170b5018c222d80630a8b4018c272dffa30b6b5fe8c786dbfa30a5b4fe8c20addfa30acb57e8c5ced9fa335b147e8da43defa316715be8c7ffdafa308854be8c58e5cfa3162f53e8c2ed58fa317f543e8c5eb5f7a3a5015de8c2275b7a342810e7866f463ffedd50f5e8ccda4d21dabd18fffb2f4771a28bd18482bcf462dcab3d18ec2b4f463d0a93d18a67b8f463adea3d18568b0f4789a283d1f368bf74711a2bdd195eab7746b5ce9dd18aa5bb7463a96add185a5b37463bbe8dd18fecbd7462fb2b5d18b85b5746111695d18545b9747b942a5d18b17b17462b5e85d18e8dbe7461936b9d1848db6746177e99d199f8ba7477da2a9d190c4b2746177689d184bdbc7462f76b1d18abdb47463f8e91d18bb3b874688cea1d19a46b07462f5a81d18b46bfb463c2a2688df68c7ffdbda394d14f68cfe05dda30a7b5768c31ed9da30c274768d1af5eda31dd55b68c24fdada31e154b68c5eb42d19e6d18b38a9b464c0ec6d18ad0a1b461616fad18645aeb462d16dad1fdb0a6b462e16ead18545aab463d16cad18625a2b462a96f2d184e5acb463e56d2d18435a4b4616d6e2d1844da8b461596c2d18595a0b462e76fcd18b8daf34610e2dcd19ad8a734667e2ecd18b18ab346f55eccd18e78a334610daf4d1ade5ad3462d1ad4d1851a82f8329a31fff7268d5f3d49a344670eef71346f8ba84d1b687be3464c0e88d0dc68c7ffdb1a397514c68e7d45d1a314cf5468cd7e591a3b0d16fa86234615a2f0d18b82829c361a352f76868d267521a317bb7068c2eed41a31ffb6068cc65d01a353617fa8c5bed7ea324df7a4877d463ffe1ddecfa8c2215dea31fff57a8c777d9ea3bd5147a8c7ffdeea3d7515ba8e0e44177dd751acee888232ea31fff73a8c7a854ea3db5163a8c777d0ea344677da8c5d9d76a3157b18f176d463ffe9b51c5a8bad46299eab518fffb2d462cc21ddec5a8c7ffde6a3088559a8caf55a6a31ddf49a8c8625c6a3dca151a8c2eed86a30c7b41a8c25edfaa3321105df6f546af9e4466eea8da43d3aa35d1776a8c58e42c5dad51ad57b3546168a8d518be489c33eaa30c015aa8c2675aaa31d0b4aa8e0645caa30be552a8c20558aa30c1542a8c235df2a31cd75ca8c7eddb2a31df74ca8c53bdd2a30aef54a8c5e7d92a31f9f44a8c297de2a3165f58a8c2d7da2a3175f48a8c2a05c2a3168150a8c237582a316dd40a8e3e45fca31d3973286f9462f76de518f3da79463a2eee518a8b9f5735ca316176728c785d1ca309177b28c5eed6ca3087b6b28c29ed2ca31ffb354e7994774a2a6518b27b19463d0686518ec2be9474f221e9edd28e0145b4a3a8514d28c2415d4a316e55528c7a1594a30c6f4528c7a7de4a3e2515928c28b5a4a31f2d4928c22b5a0a1e2518b6aa8946184ec251853da09462df6fc518ef3af1463b46dc5184a1a714788a2ec518ee7ab1463fb2cc5185a2a31462f92f451ae8bad1463d42d45199b4a51463ca2e4518585a914615c27bace228c7b0d08a3215d7c28dfa2d70a31d9f6c28c24b530a35fad7428ccda4d615a8518f4fb2146a0ee88518456bc14780a2b0518516b41462b3e90518ecfb8146da1ea051be2ebb18380a31f2d283b601462d061e9effc8c7f64ba2dbf91cfc8b7e469d224e10cfc8daac5df23174923486be46fa22cf9185b2966431f231e9f7bc8c5a0d6f23cb916bc8c593d2f231d8573c8c54e54f23166163c8dff250f237bb77dc8c7f1d77230c276dc8c5eed37230a7b75c8c7fed572337ad134072e46110a8b918e9cbce477b22b391a83bb4e46145a93918f96b8e46115aa3918ecfb0e462b3e8391fdb0bf64657aadca0dec8c7a15bb230c6f4ec8f9645db237fc956c8c5b559b231ea146c8c28b5eb231f2d5ac8d559dab2353674ac8f72843b3de5918fe3a9646184ec5918bdda164614f6f9918e8bae6463bced9918ed1a66462b46e9918ee9aa6461646c9918a91a26463e5ef19185d9ac6462fb2d191b7c9a4646104ae1918f61a864666d2c1919ad28773b0323099d7f48c774d7d239a916f48c310d3d230a437748c26cd5d2315b36748c78dd1d23b6917b48c5a0c2bbdb691ab33b5a462d46969184f3b9a462fcea6918bddb1a462af6869185ddbea463ff6ba9184fdb6a46b9623196cd48c79c5d5231dd35548df3bd952316834548e5585e52316ad5948c7ab5a52309ad4948c56b5c5231dad5148c76cd852317d74148c20ddf92316775e48c243db923081f4e48c2e7dd9230a7f5648c75fd99230b7f4648c57c52921f4918e8cad246861e1518ea48c261cc20994918e9cb9246b736a491fb08b124792228491c688be246fd3ab891f688b62462b7e9891ee50ba2462e9ea8918b30b2246515688918b82bc2462ba6b0918fffb42467daa90919d2bb824670aea091b6aeb02462a9680918ea5bfc461696bf118b85b7c4611169f118545bbc461196af118fe5b3c463d368f118e9dbdc461936b711855db5c4612369711e388b9c462feaa7118bd6b85038e2316714388c574df62308ed5d88d5cb5b623089d4d88c28fdd623086d5588c7eb59623aa414588c817de623b4e15988c73c5a62316334988c2c45c62317b55188c5b35862308914188c2a4dfa2316af5e88c25bdba231d254e88c25a5cbc1ed118f96ab446744ecd1190c4bd0431a2309057a88c76156a231e856a88c56152a232bd57288c5d3d4a236e5b6288f72850a2317d97c88c56fd722316af6c88c7cb5322308557488c9095522325113ecd724463e7e8911a1ebbc446115ab1119a99b4446120a91118b72b84463b0aa1118ac2b04468b368111b94dbf8462e9e) (ReplayFast.packedGroup 6 0xf80984ceae0262b02d8098464a60263d92e80984e4aa0262b92c8098ee4a20263b2ef0098bcbac026156ed00984fba402617eee0098a87a80263e1ec00984c7a00261692fff1b433affc660c2dff1c978a7fc63a72eff18f0cabfc611eecff1e978a3fc715e2f7f18582adfc63feed7f1ce30a5fc6101ee7f1fcf8a9fc63a8ac7f18a72a1fc612cafbf18ee2aefc73de2dbf1cef8a6fc7c0e2ebf1b40daafc666d2cbf18585a2fc67b0af3f18b85acfc6104ad3f18612a4fc63b46e3f1865da8fc639eec3f19ca2a0fc61286fdf1d728af7c67a2addf18ab18274b3be317d976f8c73dd5be35b8b66f8c768d1be385717af8c5eed6be317996af8c225d2be31cfb72f8c211d4be31ec762f8c55ed0be316071bc67e7c63ba6b9f1d0f8b67c62fb299f18e7bba7c63b46a9f18ad1b27c63d8689f18e91bc7c61766b1f18e8bb47c69fc291f18bddb87c63e4a5f8ad0f8ebbc583e30b6540f8cdeb5fde34fe15f78c7fedbde322553eae67bc675f2eef1a55d82bdb5de31e716778e6bc51de362a77b78f81c56de33af96b78c2bdd2de31ed37378d159d4de30b256378c5c950de316177d78dda1575e317bb6d78c2844f8419af18f50babc64d02aaf1853db2bc6184e2208c578c5f8de5e3730b5978c5b149eb1d2f1d178853db25e30a877178ef944130da2f1ffc8b0bc63fb282f18442bf3c6168abcf18be4b73c62ce29cf199b4bb3c62b42acf18585b33c619168cf18b45bd3c67b0ab4f18b85b53c6151694f18f45b93c63b4aa4f18ed1b13c6189684f184e5be3c63e56b8f18435b63c616d698f18565ba3c61656a8f18b9db23c62f5688f184a1bc3c75aa2b0f19ca0b43c63d3290f18404b83c63bc2a0f19fb485c6381e316714078c2415fee30ae55fb8c5595bee31f654fb8c7615dee31e8557b8c23dd9ee30af747b8c7fddeee316835bb8e0dc5aee314f74bb8c2d15cee3ff9153b8c7f658ee31ea143b8ccda5f6e30b0b5db8c322db6e33d854db8c5c2dd6e30a8b55b8c209596e30c2545b8c7cade6e30acb59b8c2cada6e321e549b8ce515c6e31cf151b8c5c6586e32413040760dc7c0e2fd71acb5af5c63d86dd71d2b8a75c62fb2ed718e7bab5c6b716cd71c2b8a35c62f76f571858bad5c6bf16d571843da55c62b22e5718f2382b634ae3681b62b8c7a8572e185718ee9be5c70ce20bb2dcb8c774db2e3681b4cb8ccda5d2e30b0b54b8c322d92e3170b44b8c2a2de2e30b6b58b8c5ceda2e3ee7148b8c7fedc2e3160750b8c5eed82e3157b40b8c211dfce308975f38c2165bce31ec34f38ed9c41765ee718ee9ab9c774e2ce71db38a39c61766f67196b28745b6ce315d36b38c5dcd2ce316337338c7d154ce337596338c73dd0ce35b8b7d38c748c96b9ba718f38b69c62f669a71b9c5ba9c6728aaa718eb68c4d394e31fff4538fd545e4e309375938c55dda4e30c8f4938c797dc4e3095f5138f1cc584e3092d4138c2efdf8e3bfb15e38c2415b8e30ae54e38c5b95d8e31d855638c7a1598e315854638c533de8e31d6f5a38c777da8e3e0714a38fe1c5c8e3162f5238f1ec588e3dfb177d8611c610726104fc38ffe4570e30bb16c38ccda530e30b0b7438c322d50e3170b6438c2a2d10e31f2b7838c21ad60e30b6b6838c2cad20e3173b3d57781c63b4aa0718fd2b01c614ca80719ec2bfec666d2598cdfd8eaac59761dfb18fffa7ec773621ddef7d8f5ec55f63402767d8c585d1f6309177bd8c5eed6f630a7b3e1375ec6177697b18bddb9ec639f6a7b18fe39f6f38f63218943d8c2eedf763097b5dd8c5eedb763157b4dd8c585dd763176755d8d119c804dcbb18fffa2ec63bbef3b18fffacec6125ad3b185dfa4ec7cb62e3b190c4a8ec7f362c3b18b17a0ec7b362fdb1ffc8af6c6299eddb1b287a76c6a21eedb1ae23ab6c617b2cdb18b0ba36c62a2ef5b18ad7ad6c62f76d5b18f3da56c612ced490f2d8c25ed4b634c3d62d8c55ed0b63176722337e6c73562b9b1d8989119bb3631ea14cd8c2ec5d36317b154d8e6ac5936335f944d8d119de363336958d8c259da3631d6748d8c5d9dc3630b0b50d8c322d8363168b40d8c5eedfd630a7b5f58c55edbd63170b4f58c2a2ddd631e8b5758c73ed9d630c074758c25eded631f2b5b58c21adad630b6b4b58c2cadcd63173b5358c5ead8d6335b14358d0e1df5631fff5d58c58bdb5631fd956a866ac6abbaeab1ae1c9f6f355631fff6558c776515631d657958c2b95656316396958c30e5256309397158da43d4563162f6158d745d05631ea17e58c2215796333696e58c24b539630bb17658c2c2d59630c8b6658c777d19630bbf7a58c5c2d69630a8b6a58c7cad2963086b7258c2dad49630b2b6258c5ced096335b17c58e22c571633a516c58d577531635c477458c585d516317bb6458c259c67a588b18fffbc2c688ceb0b18e81b42c6190690b184b3b82c62acea0b18eb3b02c616ce80b18bddbfcc610f6bf31853db7cc63cf69f318583bbcc6168eaf318b0bb3cc6190e8f318463bdcc62e2eb7318ea3b5cc6adce97318b9cb9cc6b55ea731ae42875bb8e63ae314398f6cc5f663690f5d98c58e5bc61db318fffa6cc7a662eb31efa8aacc71c62cb318a67a2cc7bc62f331d898accc688ce677ae998c7ffd266309057198c5b95466315656198c7d9506631d857e98c7a157a6315856e98c533d3a631d6f7698ca8355a6335b16698d669d1a6317d97a98c7f656a6315af6a98c58bd2a631ddf7298c7ffd4a63b1316298d119d0a63e6317c98c862572630bbb6c98c5eed326316177498d009d52630bbf6498fb8c51263093f7898c2e44ddf5b13184b3b44c63ace91318bb3b84c62f76a131853db04c62af681318e7dbf8c6180ebe3184bd90e1bbc631fff4f18eb8842c5dee318f089d01b5c631ea16718ee8c56c618e318ac1bd8c665622306db18c7ffdac631ddf4b18ef545cc636e295318e18c58c6316e5357d618c674a2fa31aaee9adeb74631fff6d18c77653463ebd17518c2c2d54631f0b6518c322d1463170b7918c222d6463))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170b53e4c222d8f93158b43e4c552df7930c3b5de4c262db79333694de4d86cdd7930c7155e4c564d9793163154e462f275b92f3c9d764acf261616d3c98645a4f26bcfae3c98b85a8f261516c3c985b5a0f263b36fdc9852daf7261596ddc98b9da77264e3eedc985fa8f2fb5b93d5c966e4c5c2d1b930b0b7ae4d3bc56b9333693024757262ba695c98b15b972614b6a5c9851db1726113a85c98479be7262c66b9c98b9db6726151699c98645ba72666d27edcd4e4c59c593932b8f44e4c5ff5e3931d5b58e4c2d6da3931f5b48e4c222dc3930a8b50e4c562d83930c3b40e4c2b2dfd93098b5f64c564dbd931cf14f64ccda4ab31eec98585abb2666d27f8ae764c574d1d9316337b64c2bb56d93089d6b64e6b252d932b8f7364c5d4d4d930a3b6364c54ed0d93170b7d64c562d75930b0b6d64c7d2d65919ac98aadbab263eb6aac98b85b2b262b168ac98aa5bcb261316b2c999b497243a5930b5b43c464b263a76e2c98b9da8b262e16c2c98545a0b261476fcc985adbee2379930bb56e64c574d39931ff77664fb525599308356664d0e2519931cf77a64c5f656993ab496a64c754d299316837264f7d254993cb896264c241509931e857c64c561571938f496c64c2bdd319308257464c76a5519362a76464ccda511931f0b7864c322d61933d856864c222d21930a8b7064c7d1541930b456064c26ad01930b2b7fa4c5ced7e930b193d1477d26115a9f498f96bbd26141eaf498f07b3d27f6c2dca0c7a4c7a15ee930af75ba4da06dae9308254ba4c76a5ce93336953a4c56858e93563543a4c7c2df6931f455da4c222db69339454da4c25add69316310afc6ad26171ecb498642a2d26a492f349b4d4acd2666d2d3498585a4d261916e34984c5a8d262e16c3498545a0d262b16fd49851daf5262e76dd498fada7526571e8c48f6a4c203d5a935a8966a4ed5251a930b8f7aa4c32155291b5498ea9b55262d069549aa75b952629eea549ae8bb15263d428549cfc8be5277f22b949a708b652616ca99498a72ba5262dca4fe0d4a4d9a24171dc949c8a4a25261416f1498ffbac5263ffed149ca248777b22931fff70a4c777d42931ff760a4c2b5d029308777f24c7bbd7c9317df6f24c7b7d3c9315df7724c7a7d5c9316d76724e51251c931d397b24c32153491b649848a82a33ac931e9d4b24c574dcc937ab35324c7c4d8c930b134324c7575f49316335d24c31b5b4931f45318566927e492ea4985feaa926571eca49af94a29263d422dbef924e492564931ee56924f8924f1a59249a789b892666d2a2498585b09261916824984c5bf1262e16bc498545b71262b169c49851dbb1262e76ac498fadb31263ea68c49bd5985d4be8931fff5a24fae24126dd4499a3a85a732893f5510fef7912666d27b66d224c59c58893bf894224c5c2df093154b5c24d86cdb09309a14c24ccda5d0931f0b5424c322d9093168b4424c222de0930a8b5824c7a2da09309eb4824c266dc0930acb5024c5c6d80931cf14024c7fd5ff131e3178306fe261616df898aada7e2666d24cd2f7c4cbfd55f135d2967c4c91d51f1317537bc4c296d6f133de13ed975e2614b697898f2db9e262e16a7898545b1e262ab687898f1dbee26571e1752ddc4c7a75b7130b5b4dc4d71f4d951eb89faa8822db571348b30ba972e263aa68b89c584bce275312b389c9c4b4e263b2ec408c9c4f1025c7130c0151c4c26758713158141c4c2325fb131ec95ec4c2725bb1315c94ec4c7725db13179756c4c2add9b1309f746c4c2fddeb13150f5ac4c7c3dab13098f4ac4c3205cb1314dd52c4f5c258b131e1942c4c2d25f3131e0f5cc4c23ddb3131ff74cc4e8225d313b18904076a6263ba6c9898543a26263d0ef189b7db8261b631309e968c4c22152313ce8970c4fa2254313438960c4c73dd031317d97f44f7a257d138391050777a262c1a9e89f344bba263d42ae89aed696b9b9d1308ed4744c2fd5ed13445d5b44d7eb5ad1366b34b44ccda4b9a5e689b304a9a2639eec689a433a1a2613a6fa898f69aea262ac6da898489a6a27c512ea89d144aaa263b2aca898aeaa2a26184ef289853daca263bced2899340a4a27f9e214f6f144d76b4edb1a2898b38b0a2666d282898585bf2263e16bc898645b72262d169c898b85bb2261116ac898545b32263d168c898435bd2261336b4898565b52262f5694898b8db92263feaa4898566b122661be84898e98be2261362b8898e78b6226167298898ba287ee3d1131dd35444c2d95911314e54444cdeb5e1134fe15844c7feda11317bb4844c279dc11316171fa3682274e12c0898f0ca022611eeff09aa75afc2629eedf098feca7c26ba2eef098f50abc27f6c2cf09dfc8a3c26141ef7099bd6adc2649ba2470eb84c25352e13e4097384f8c24141da7098f43b1c26130e8709853dbec263cf6bb09b55db6c263ba69b098ef3bac262e2eab098ad1b2c264e4e1da2c584f1025e613152d5984c24b5a6130a0f4984f90243c1de30985a4a8c262a5ac3098ffba0c262d06fd098f96af4272412dd098f0ca742611eeed098442ab4272a12cd098feca34262fb2f5098a7bad42639eed509aa7590e232a13d2097284c7a854a1333696284c2c2d0a131f0b7c84c322d7213168b6c84db43d3213170b7484c222d52130a8b6484c7a2d12130b6b7884c226d62130a5b6884c20ad22130acb7084c5ced4213171b6084cd6c5021333f17f04f28257c13080f6f04d53ad3c1314f77704e38255c1316176704c9d4d4c118e098b38bd82613a6b6098ab1b58264ebe96098e78b9826ec026d8ed304c245d8c1315174304c29edf4131e7b5d04c5bedb4131de74d04c289dd4131e515504db19c3b45ca09841aa282610aaf2099104ac826bdb25076e904caf54b5cd92098ee9b8826150ea2098b43b08263d0e820984c3bf0262f76bc09843db702614f69c098f3dbb0263a2eac09840bb30263bce8c098a8bbd02613a6b4099dd2b50263c2694098b398768bc813172d5204e102588130b497aa8610261802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x154552f4c5bc58bd309f142f4c32cdf3d31fef5cf4c313db3d30b494cf4c2a15d3d3085554f4c260d93d38ae944f4c2cb5e3d36e2958f4d5fe5a3d32e8b48f4da2a5c3d31fc750f4c209d83d3162740f4c5eedfdd3087b5f74c55edbdd30bfb4f74c5e9dddd309675774c305d9dd314fb4774c561dedd3c6e95b74c7465add32d094b74cf025cdd315e55374da674fe51c6e98b72a1ba63dcafae98b42aeba62ca2dae98ad1a6ba61322eae98f11aaba615eacae98558b0ca315d30c017974c267565d30bef6974c5eb525d3ab697174c5eed45d30bbb6174c221d05d316477e74c789d79d30ca76e74c259d39d348a17674c7f5559d3cf696674c7f7519d3d8e97a74c760569d316956a74c22a529d39f697274c275549d316856274c589d09d31ee97c74c55ed71d31587048c763a6100298e984e0ba3a61322a8e98f7ab23a63eda88e9844ebc3a614b6b0e98b2db43a67daa90e98b85b83a61116a0e98585b03a63a3680e9864dbfda62e02bf6999f8b7da639a29140cfb4c5a55ded308a957b4ca99413a9cf698f4ea3da63f7af7698f11adda62dead7698fb6a5da6113ae769852da9da62cb6c7698b85a1da61116fb698e8daeda62ab6db69864da6da667e2eb69d8d48757356d30c0165b4c267516d31cfb79b4c2a1d66d31fc769b4c279d26d309d571b4ff5a546d31d1961b4c5b0506d30bbd7ab47f5a61802bd6984ceb75a62dca9d698f72bb5a63ca2ad698ed1b35a619828d698f5ebd5a63b8eb5698fe3949fbaad30c854ab4c2d2502d1e5698bd6a95a6bcfac569c134a15a666d2f9699e6aae5a672fad9698aa5a65a63a96e9698b85aa5a61116c9698e8da25a62ab6f169864dac5a667e2d16995c7a45a76352e1698ba9a85a63ea6c16985b193bc302d36ab37f34ccda57cd30b0b6f34c322d3cd3098b7734c5c2d5cd30a8b6734c562d1cd30a3b7b34c5ced6cd31f5b6b34cae3d98919669d4d49f9f3ccd3b1315334cf604f5f9c6698600a19a6133afa698f64ae9a61392da698ae4a69a63b92ea698afbaa9a63a1eca698ac7a29a61692a128f934c556d64d3175b6934c5c2d24d31e8b7134c226d44d3171b6134ccfc43d1982698ae9bf1a61596bc698f65b71a615169c698ac5bb1a7a592ac69b654b31a777128c69845d8c7d3e8d31ff75a34c5f7da8d31edf4a34c2d25c8d3c4695234c7bbcee39c46984f4b252308d30c017c34c79c570d31fff6c34c7a0530d309817434c7d8550d308e16434c738510d31df17834c2fc560d31e376834c54dd20d31f377034c220540d30bd76034d199d00d316d77fd4d17057f530b496fd4c2a153f53c3a977d4c2cb55f531dd767d4c5eb51f53bba97bd4c31456f531cfb6bd4c27ed2f5317bb73d4c55ed4f53096763d4c745d0f5317e77dd4cf6045981bba98f50b6ea615aa9ba9846abaea67daaaba9844eb2ea63eda8ba98f7abcea6194eb3a98553b4ea62f7693a9843db8ea613cea3a98ab392fbb8753dda941d4c7a85fb5316615ed4dfe2c10addda984cea76a618a2eda98e7dab6a615f6cda98b7da36a613f6f5a98bddad6a610f6d5a9853da56a62af6e5a984b3a96a6178ec5a98613a16a62fcef9a99ec0ae6a63baad9a98ed1a66a66252e9a98f5e85653535357cf1ec0726a6fd1689a99f0a8768be3530c8550d46c6a63ec6b648e8d4c5d4d23537db30fa9786a6ba161e9cd0d4ec2a583533fe14454606a63d3afea9844dafaa614b6dea9851da7aa73552089cf754c2d6d5d532901765473aa63a768ea9845dbdaa62e16b6a98ac5b5aa614b696a98f65b9aa67fc22474d354c7a758d5315d34354c2d4df5531f535d54c31f5b5531d133a8766aa616a6eaa98fa9aaaa618facaa98ea6a2aa6c7fa1d5cf954c59c5655315d36954c772d25531e5b7154c5ced455316bb6154c227505531ced7e54c53b579531cf16e54c58cd39531ed120b47b2a62ce2aca98ae9b32a62ab68ca985adbd2a62e16b4a98545b52a614b694a9851db92a62e76a4a9844eb12a639da84a98a76be2a639e2b8a98b19b62a6158a98a985b1ba2a7da520b52d454c2d1d9153b3290ba3622a64cbef0a995c7bbe2361530acb6854c7b2d21530a8b7054c562d41530b5b6054db2a50153d2c97f94c22ecfb65bf298f4eb7ca62ba69f298fb1bbca616c6af298eaeb3ca62c668f29a778bdca63f86b7298f12941b3ae5317ad2efe65ca6f966735cf394df2cc6391a7299cd7b1ca6ca6629d6c394d85f5f6532d035d94cf605b65309674d94c5d9dd65317bb5594c55ed96531cfb4594c25ece235f329908a8796b665317bb6994c21ed26530bbb7194c7fed46530afb18cb70ca612a6082cc194cba1471e9fd29faa887bfb7a531dd36e94c7bccb3399d29faa8832dbda531fad66946b4a7eaa217fee694c20051a531e9d7a94c73ad6a53089b6a94c296d2a530cbb7294db5754a53089d6294c29cd0a531d4d7c94c2a3572531e8d6c94c79053253153d7494c30d43a29a92985c7b24a6e2ce8929f094bc4a62a5ab1298496b44a6141e9129e0788783bc253686765c4684a70c52c1298ff9a04a61416fe298ed2af8a63f4ade298632a78a614caee2985c7ab8a67b0ace298ffba38a62d06f629f314ad8a79712d6298f42a58a7c0e20af6f314c22b54c530a0f6314ccda48a498629de64be8a62ecaba298f72b68a6e2ce9a299f00ba8a6190aaa29858bb28a610f68a298f23bc8a6118eb229c814b48a7f8529229b744b88a6914aa229841ab08a6a4928229f9a4873dbf8531e9d5e14e10a5b85309134e14c3015d8530af75614c2c4d98531f134614e3f25e853bfc95a14e2f25a8531d5d4a14c758dc85360495214c7d4d8853287519b4610a7af12f829c964ae0a7a592d8298545a60a61596e8298bcdaa0a64e3ec82985faa20a79d92f029f764ac0a62e16d029851d9e3f320531fd97014c5f65405314f76014c73dd005343717fe4c7c8ccf61bfc98aadb7f263eb69fc98b85bbf262b16afc984c5b3f2666d27100c7e4cae3def9317fd5be4c556daf931d5b4be4c7d6dcf93) (ReplayFast.packedGroup 6 0xced9efa8a3b675a52f6d9faa8adb67fa52d6d9ec6ca5b662d9ee6d98fbfa9b66153e41e0e36cfd5442efd86d9faa882ffbf5b3f5510b7f6eb661416ad58ed6cfab6535b31ea14b347ab67ff22aad9f334854bb95b3c409456cc7ffde5b315ff596cc54dda5b3095f496cc2efdc5b30b49516ce536585b3e8d9416cc2795f9b373215e6cc745db9b317174e6cc225dd9b317bb566cc29ed99b3157b466cc73ede9b30c7b5a6cc581da9b372a958a465366145ae4d98f96b11a349b317c1626cc57042ce984d98e87be36612feb8d9faa887dfbb1b3f5514c6cc54e42d9de8d9dc18aa3662c1aca70e46cdcc8511b31d17786cc5c5d61b30897686cc5eed21b30a7b706cc55ed41b31cfb606cc31ed01b3160718cb7fd663ffebf598516b7d662a5a9f59d8a4bbd66157eaf59e538b3d66e6428f598e8bbdd662e2eb759844bb5d662f769759853db9d662af6a7598e7db1d6618f687598b03bed664d623196ddacc2cb46251db598600a6d66133aeb598fffaad662b02cb598f64a2d661392f3598ae4acd662f2ed3598afba4d66111ee3598547a8d662b1ec3598640a0d6629bafd598f07af566171edd59b8b3a756611eeed598ec2b5c235ab31d5366acc74b51ab31fff7aace11a56ab3cf996aacc57fd2ab30a8f72acc747d4ab3095f62acc25fd0ab314ff7cacc2efd72b3df516cacd8acd32b3be5974ace55a4d21da9598600b2566177689598473bc5663b02b1598fb4877f3a2b31fc748acc589dc2b317bb50acc55ed82b30bbb40acc259dfcb315874b946f9661692de598fffa796610aaee59e72cab96702d214cee72cc59851cb3e6597b2cc2cb56cb3f4596b2cdb8a52cb364a93ede799663d3aa6598fffb1966157e86598bd6be967e8b2ba59da2cb69662d0a9a598eb7ba96629c6aa598568b2967e4d28a59e12cbc9663d1ab259bb7eb496667e292598eaeb89663a36a2598f8988cf384b3089b412cc326df8b30a9b5e2cc5c2db8b3088b4e2cc2a2dd8b31d3b562cc58ed98b316bb462cf592416a5f459ad309f2cb68b30c016a2cc267528b321eb722cf416548b309d5622ce216508b31fdd7c2cd4d8570b315196c2cc746530b31f69742cc5b0550b31d81642cc8f95ead1885984cebc166177ab059a9b087463a0b30c01482cc7f1dc0b30c27502cc589d80b317bb402cc29edff33157b5fccc2eedbf331ffb4fccc5beddf33158757cccdeb479e9cf9984cea3e663ba6f7998e9cade675d32d79984eea5e662bbae79984d9a9e662b66c7998baea1e663b7efb998542aee676b32db9985a4a6e662bbeeb99842aaae67c732cb99e9cca2e662bbef3998596ace675bd21ed4e9ccc577d2733166166cc78e67bb32a3998aefb0e66431283998e6abf6661776bd9992888e3d3bb3315df4eccc2cb5db338d9956ccc260d9b33816904676366671eaf5999742857536b330cbf6accc2d252b3315df72ccc21554b33fe9962ccf95a50b3308cf7cccc598573330c016cccc260d333338f574cceada5533315e764ccc5f9d133317bb78ccc21ed6333157b68ccc7fed23330bc770ccc27ed433337ad60ccc565503330cc10f287fa67cad2be998467b7a662cc29e9984c1bba67065209d4d74cc30059d33099d474ced465ed3308155b4cc3055ad3316154b4cc5f75cd330aef534cc7e7d8d33175f434cc2a05f53316815d4cc2375b53316dd4d4cc767dd5330b49654c6aa6673ea15d2e54ce4a6515331e9f794cc260d6533164f694cce0f502d19299ce4cb8a662c9ea2998642b0a6788d28299f2b4bf2662b3ebc998596b7267a93244fcce4cfa265d933159f564ce3265993316610f4f632663d3ef49984eaad266165ad4998fe3a5266104ee4998613a92662f76c499843da126614f6f8998e8bae266174ed8998ef3a62667c02c9a8f44cc79c551331dd3644cc583511331e9f784cc5985613309d5684cc7f1d21330827704cc309d41331627604cc5eed0133087b7f8cc29ed7e33157b6f8cc7fed3e330887778cc761d5e331d17678cc5c1d1e330c477b8cc5d1d6e3308176b8cc5bed2e3309c7738cc779d4e331587638ccdeb50e333e017d8cc594576331e516d8cc568d36331da3758cc909556331d91658cc548d16332bb5798cc2265663317f1698cc2ecd26330bc5718cc74254633465d618ce7465063309857e8cc5a157a3309a96e8cc7ba412319d199388bb4663a32ad198ef2b34663dd28d1984d4bd4663bf20978da8cc3005aa33099d4a8cfd1a5ca33d569528ce38658a331ec9428cc2725f2330c815c8cc5375b2331e0f4c8cc23ddd2330983548cc598592330919448cc5a1de2331587588cc21eda233157b488cc2f1dc2331627508cc882582330b2d408cc565456b9fe1984c28db1b7c330c276f0cc589d3c330a7b770cc55ed5c331de7670cc561c53218e198f38bd8663ba6b619d00cb5866135a96198ad6b98663b5aa61985bfb18662be286198459be8662b7eba198ba7b686662ca9a19842aba8661692aa198542b28662cc28a19da0cbc866165ab2199745b4866f5529219b714b8866aff2a2198fe3b08662c4e82198bddbf0662af6bc1985fdb70662f4e9c19860bbb066fb36ac198ac3b30662f9a8c19e374bd0663ff22710da0cc3005a833099d4a0cc7cfdc833ab69520cc5eb5883317bb420cc2eedf0330bfb5c0cc329db03317a74c0cc259dd0330c17540cf63a59033cf69440cc7605e0331fdd580ce7da5a0331685480cc2ac5c0330953061668067bfd2c0198b30a0066159effe98627affa644627e7ceff4c30053fd3099d77f4c774d5fd38de967f4c7acd1fd30add7bf4c7efd6fd30acf6bf4d41852fd3536173f4c21554fd30b4963f4c2a150fd309837df4eb7a577d322096df4c275537d30b2d75f4c7afd57d3ab6965f4c5eb517d317bb79f4c2eed67d3088769f4c789d27d30ca771f4c7f5547d3d8e961f4c760507d316c17ef4c74657bd309196ef4c7b953bd3168576f4c90943dd1ade98fe3b37a686c20c26c6f4c3005ebd31e715af4c774dabd396694af4c7915cbd3))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4f984d4ad3e6bbb20826ea7cc574d29f31e15727cc5c5549f31f3f627cdf17509f3c2797c7cc538d71f30ad16c7cc21c531f31d31747cc58c551f333f1647cceb8511f3098d787cc2f4d61f3089b687cc5c2c6aa190f98600b83e6133aa0f985ddb03e612f680f99a01bfde62f76bf798abdb7de613869f798661bbde6160eaf798543b3de63f8e8f7984f3bdde62eceb7798feeb5de62b4697798b7eb9de615faa779848cb1de6aac209d4c3bcc7b7df6f316615dbcc3005b6f3c9794dbce35e5d6f3837955bcc760596f369cf45bcc2c9de6f3172759bcc5eeda6f3087b49bcc329dc6f3096751bcc5a1d86f3082710b860de61802fd798f80af5e614aadd7984eaa75e6104eed79fe3cab5e610f6cd7986619ba431af30c017abcc26756af31f156abcc22552af31d8172bcc29554af3099162bcc7bd50af30ca77cbcc2a9d72f317bb6cbcc21ed32f30a8774bcc559c931da97985098593392f3099d44bcc2075e2f30bbb58bcc7eeda2f3097b48bcc5eedc2f3087b50bcc55ed82f30a8740bcc7f1dfcf30b275f3cc219dbcf317fb4f3cc7e9ddcf31767573cc74659cf31519473cf69e5ecf31fdd5b3cd9bf5acf317694b3cc27f5ccf315fd533cc2ac58cf309d5433cc5755f4f30c2d5d3cc5c541559da7984cea69e61986ea7985de85ad354f31e230b7a729e618028a798583bc9e6164eb2798b5ab49e63d6a927984e1b89e61986a2798460826a384f31d1b413cdc13c1635fc798600af1e6133adc798fe3a71e62c4eec798bddab1e62af6cc7985dda31e612cef4798ac3ad1e6931e1d80ea3cfd4e4147d94798ea999ef3c8f35dcf523cc74c588f30a8b423cc566c50a1f8798600ae1e6133ad879840ea61e64f4ee87984f3aa1e62bcec8798ef3a21e6574ef0798bddac1e610f6d079853da41e63b0ee0798b23a81e6194ec07984b3a01e611ceffb98e8bafee62d2edfb98efda7ee63c0eefb98b83abee6188ecfb9840ba3ee6152ef7b98633adee6155ad7b9842aa5ee66692e7b984eaa9ee6112ac7b98f8aa1ee63b02fbb98feeaeee62c26dbb98fb4a6ee63c46ebb9a41eaaee61232cbb99bf6a2ee63d9af3b984d4acee61132d3b98b7aa4ee63e6a0a58f1dcc9ac5477327d51cd770ee749b20800c1dcc2005fb731f8148a06f6e62ce2ddb98f4ea76e611daedb9f39cab6e6dbfacdb9de5ca36e63f5af5b998c9ad6e63abad5b9861ea56e6c382e5b995f8a96e62d4ac5b98e78a16e71f42f9b98448951fb737314e36cdcc2d1533730b5374dcc224ca8f1a9b99368b26e6b9ba89b99f00bc6e6ae66b1b98e8bb46e62e2e91b98bddb86e614f6a1b98583b06e6150e81b98eb3bfae63a32beb98a8cb7ae678127f5ccf5cdd975dd734605575cc5d959d731ce5475cc7b95ed7315e55b5ccf805ad732ead4b5cc5c5dcd730897535cc29ed8d73157b435cc31edf573160726d06eae757121f52ed5cc28ed3573163b755cc78ed5573170b655cc222d15730a8b795cc232d65731f9b695cc74ed25730b9b715cc7dad45731e5b615cd059c915982b9ce5cbf2e6112633f0de5cc7a75b973087d6a5c672e63d3aecb98ae9ab2e7c352ccb98fb1a32e62c7af4b98589ad2e673820a8cea5cc7a7529730c7d725cc29f549730b53625cc2d8c4fc184b98fb1b05a3f17346fd5c5cd7ccd0e51d8b98e9ca62e6e02e09def45cfd544153da8b9846bb22e63f6e88b98efbbc2e629deb0b985afaeb63a173f5510bbb642e63ffe91d8f05cfd5443ebda0b98fffb02e6119280b98647bfce7eaa21d8edf9cc7ffdbe7308c94f9cc2e5dde731ef7579cc77dd9e73090f479cc5c3dee730c8f5b9cc7a3dae731d394b9cdc05c2fede7398ae9a9ce63ea6c7398ba9a1ce616c664fcfd9ce6ce576731d976d9cc2add2a719b398fffbace7ea72ab39849bb2ce62aee8b39f2ecbcce65feab3399d5ab4ce6bf5a9339b359b8ce75ab2a339923ab0ce79d528339aee7bf4e6c566bd39852db74e62cb69d398545bb4e62e16ad398445b34e62b368d398b6db64e3ea73e5395a9cc2585aa7315974a9cf9765bc71e539d1eca94e613d2c5398a9ca14e7e072f939d89cae4e6166ede38ec9cc592d327308cb749cc57ad52730a1b649cc292d12731feb789cc2aed0271b139c89cb44e6146ede38c89ce84e5c27308d76f1c684e7fc72c1398bebb78e30273d239441c7f8e6f39ebe398eabb78e65fea9e399d5abb8e6bf5aae39b359b38e75ab28e39923abd8e79d52b639aee7b58e614b696398b2db98e61516a6398b85b18e6111686398acdbe8e62db6ba398b25b68e611969a398af5ba8e61436aa398525b28e63fd68a39855dbc8e7a472b2398542a20e3a47317ad491cc2a15c4733277511ce27658473f439411cc23b5f8736dfd5e1cc2d8db873a6a94e1cd7125d87316a5561cc2b159873a481461cd51fd1f41f4398400ad0e62ce2d4398beaa50e7db02e439dc80a90e62e02c4398be0a10e63b82f8398438ae0e611a2d8398e78a60e62bc2e8398e76aa0e63c6ac8398e86823331073450b2e697c0e61002b0398b38b40e612a290398aa8b80e616a2a03985dbb00e63f6e80398b3bbff6612eebfd985bbb7f6612029fd9843bbbf661306afd98542b3f6777b28fd9853bbdf6610e2b7d985a5b5f66151697d98f2db9f664da2a7d98b4eb1f664d6287d98bd6bef6680520c76ddecc574db7b308714decc552dd7b30b4b55ecd6eb597b3170b45ecc2a2de7b31eeb59ecc7a6da7b31d3b49ecc796dc7b3d449783068f67b3b2c3d9d2eca0f67abb2fdd9e6ecaf767cbb2ddd985dba77663f6eedd98b3bab76612ee4816e6ecc755d1bb308d77aecc5f5d6bb30a37240b75766166e95d985bbb9767e352ad58d2ecc233d8bb3174f42ecc2b3df3b30c4f5cecc593c902dd9d9e2348793b33b3550b0f4e7a7663d3aa9d9843eb276614fa1e74c4ecc5eb5e3b3d72958ecfcca42d39d1d9bce787e5b23b309f770ecc547d43b3f551064f70766180281d98fffbfb663d02bed9ce94854dbbdb31fff4f6cf3b65ddb3095f576cfd54411bd) (ReplayFast.packedGroup 6 0x153953a2703163a5a80c59498bfd16d21ebf45e3a2b7d1639fe9f458fffbbd163d1eaf458abfb3d162bfe8f45fa9c874fbee8b17855ba2c7bddae8b1cef4ba2c307dce8b1e1f6bc269d163a5ac745fda2a1d162cc216eefda2c2005768b16716da2ca4c5368bf34575a2c5405568b08f165a2c30dd168bfb390f6b7cd17728ab3459358b4d1617769345863db8d1612f6a3458bddb0d1614f683458abdbf51613cebd458b8bb75162ece9d45f2a2bb5176a8aad4585c1b35162e1e8d45863fbd517ea721e3edaa2ea115aa8b16ad4aa2cc4045981e5458fffa9516191ec5458f3fa151611fef945cd9c824fb728b16df6ca2c577d328bd5f96fa87a5163c5aa9458b4fb25162dbe8945856bbc5162ddeb14584efb45162fee9145dd6c8537bc28b0b9750a2c2d5d828b14d740a2c7f5dfc8b16375f22e5e1413adde45d922a79163ce2ee458ee9ab9163ffece458bc2a39162c8af6458f22ad916128ad6458aa2a59163aaee6458baba99163deec6458e77a1916183efa458f0fae916123eda458e8fa6916113eea458b78aa91613e2ca458599a29161966f2458a9cbde13648b1fff6922ef115248b09617122c5f5d448b0a376122c24dd048b0b377e22c54e53d71bc45d5a8b71162a729c45ec22bb117a88aac45e222b31162d5a8c458febbd1162afeb445f1dc85b7ba88b0b574a22c207dc88b171f5222f8ee42dddc445fc22a11162cc216d6fc22c5985708b17df5422761163c6e9845feccba1164d6215ded422c79c5908b1dd34422f57e5e08b16455822c7915a08b09454822c5515c08b1ef75022c73bd808b1e1f4022c7c7dff0b16f15fc2c27c5bf0b0b334fc2c32cddf0be8b957c2c754d9f0b0a0b47c2f5e15ef0be7855bc2c59843dddd7858af7a5e163a5afb38f3c2ddef54f0b1d5363c2e3a150f0b0bbb7dc2c7eed770b097b6dc2c5eed370b087b75c2c55ed570b15fb65c2c2c1d170b0a8779c2c2d1d670b1fc769c2c219d270b09e771c2c7f9d470b17fb61c2c231d070b0a177ec2c5d9d7b0b41616ec2c7bbd3b0ba98576c2c26755b0bd98566c2c7c551b0b08957ac2c7f756b0bb9856ac2e43e52b0b1ee572c2c74654b0b151962c2c26a50b0b16fd7cc2c270c3d45b98584c2a8fe3b30b081d4cc2cb77413a9e9858afe8b3e3530b099d64c2c5835130b171578c2eed65630b09d568c2c7fbd230b1d9570c2c2955430b5dcf60c2c5ac5030b0a8b7f42c2c6d7d0b1ff56f42f91e53d0b1faf7742c5a155d0b0a056742c7bf43ca58e8584cebda163ddeb68584c1b5a175e0a96858482b9a162dcaa6858f72b1a16130a86858b42bea163f5eba85dc42b6a162f769a8584b3baa17a50aaa8585f7b2a162e2a8a85f242bca16184eb285853d9db73a50b08014942df175c50bc2795142c2b45850b14e34142e2345f90b8e055e42c21c5b90b0c414e42c2105d90b7cf95642c74c5990b09cf4642ccfc5e90b0b455a42c2635a90b0c794a42d97bc2d35e4859a38a9217320ac4858ff7a121629a2f885a2e6b5103710b1cfb6c42c2c1d310b0a877442c7f1d510b09e76442c768d110b3e1d7842e73e5610b0b816842c2255210b8e057042c2755410b0bef6042c7655010b34717f82c7fbd7e0b5dcf6f82f91e53e0b0a8b7782c2c6c3fe9af058600b3c16133a8f058542bdc174c0ab7058f80b5c1617029705844ab9c179a0aa70584b3b1c162ace87058bddbec1610f6bb058543b6c163f8e9b058bfdbac16118eab05850bb2c162a328b0584eabcc162bfab3058ecab4c171c0a930585f7b8c1668e2a3058ff7b0c162d6283058f29bf416bb9ebd058502b741615169d058fd7bb4161636ad058ffab91e39a0b0c014682e3815ea0b0bef5a82e6415aa0b0c274a82c589dca0bbe195282c29ed8a0b157b4282c5795f20b16fb5c82c561db20b75610e8c664161002e9058f4eaa416133ac90584eaa241668e2f1058ecaac4163fded105aee7a44161516e1058645a84161636c1058acda041616b6fe058b80af8163feade058a98a7816159aee058b89ab8163abace05841e8b1231c0b08017b02d79756c0b7c5d6b02c2b452c0b88d17302d01b42e01a6058600b18163b028605fffcbe817280aba058543b6816130e9a058ac3ba8162f76aa058f3db28162af68a0585bdbc81612ceb2058533b48162c4e9205852ab881613aaa2058b8ab0816133a820585f7bf016f8babc058568b701610e29c058618bb017a80aac058f8ab30163fba8c058fb4bd01612aab40584c885a83a80b2fdd04ea65016133ae4058e8ca90162a32c405b37ea1017a00af8058bddae01612ced8058feea60161986e80593f3aa016184ec805853da20163bcef0058ed1ac0162bcabdf8e802c2c1d200b08477002c7f1d400b27e76002c26a5000b09c31f8e7ffe7a2b2bff9ebfcb7fe6e6ba9ff99b63bbfe612ceaff984eab3fe62f768ff98afdbdfe6168eb7f98ff3a8fe3aff3099d4bfcc2a1dcff3168753fcc261d8ff317bb43fcc21edf7f31e7b5dfcc259db7f31dfb4dfcc5d1dd7f31f6755fcc205d97f30a6745fce8fe5e7f309d559fccbf75a7f3095549fcc7f75c7f30cc32f8968fe63e2ac3f98b8aa0fe61826fdf98fe8825e37bf30c016efcc26753bf31d1976fcc54655bf366fd66fcc5c851bf31fdd7afcc59456bf36a2913f3757e63ce295f98ee9b97e683c2a5f98f56b17e6135a85f98ad6be7e63b5ab9f98487b67e6173e99f9853fba7e63afea9f98af8b27e771b289f98ea9bc7e61416b1f9ca3cb47e662ca91f984ceb87e6150aa1f98f6fb07e7a8f281f9c3bcbfbe62dcabef98f72b7be6130a9ef98b42bbbe612deaef98b30b3be721f28ef9ea7cbdbe7d5f2b6f98593b5be62e4e96f98bddb9be610f6a6f984b3b1be6104e86f98af3bebe613aabaf98ad1b6be63b469af9857e8a483d5f316b5557cc7ad595f309c3457cc330de5f34d8f597cc3005a5f3099d497cc3045c5f31d81517cfb3e585f31fdd417cc259df9f317bb5e7cc73edb9f30b074e7cd1ef42ca1ecf98fb4ab3e612aaccf9848ca33e613aa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3658f64a8d961392c3658ae4a0d962b1efd658407af596cc12dd658b82a75976a32ed658e7bab5963feecd6584c1a35961232f5658543ad5963d0ed5658bdda559614f6e5658ffda95963a2ec5658b7da15963bcef9659bd6ae5967c02d9658f28a65962ca2e9658ad1aa5963b22c9658a91a25962fe2f16585d9ac5961422d1658bd9a459629eee16585eca8596f3e6c16585a2a0596541afe65951e920437ccb0c016f32c26753ccb08357732e59955ccb15816732c7b251ccb09c97b32c563d6ccbcea56b32e4c94123196658600b9996133aa665d132b199714ca8665840abe996182aba658b0ab69962ebe9a658acfba9963b3eaa658f4fb29961306f498c532e7ae5e4cb1ebf5932c7efda4cbade94932c5f7dc4cb09831a3868996133ac2658ee9a0996129afc65ccd2af1963bbadc658531a71963cc6ec65856eab1961266cc658b99a31963d7ef465a270ad1975bd2d465cfc8a51979d4ae465d83285f7b48cb0b0b6232c322d08cb098b7c32c5c2d70cb0a8b6c32c562d30cb0a3b7432c5ced50cb1f5b68d4721962eca88658e72bc1963dca5e30d832c3005a0cb17154832c260dc0cb09d55032c295580cb1d814032c3045ff4be5a55fd2db805bf4b1cfb4fd2c2beddf4b1efb57d2c5eed9f4b087b47d2c79edef4b0bfb5bd2c7fedaf4b09074bd2c221dcf4b0ac753d2c5c9d8f4b0ba743d2c571df74bcba55dd2c7465b74b1d294dd2ef695d74b242555d2c5d9468d9cba58f38a2e963dcaf3a58ab2ace962d0ad3a58ad1a4e963d62e3a585baa8e9639eac3a58a7aa0e963d6afda584a48c7937b4b1e716ed2c54653b4b1d1976d2cdb1d5b4b1ee966d2e6a951b4b156d7ad2c5fc56b4b17c56ad2c2c952b4b5e310ef2796962bcaa5a59bd6b16962b4685a58ffdbe69639eab9a58bddb669639f60c50ccd2c3005d34b099d54d2d0785934b081544d2c3055e34b1e9f58d2c260da34b09d548d2dbac5c34b15e5256e686961646c1a585c8a06975f22fea59176afa97924a7680ef52c270d3d4b1e117752d21855d4b4291164e73a963ce28ea58543bda963d0eb6a58bddb5a9614f696a58ffdb9a962df6a6a59bd6916438d4b50614352c268df54b17655d52c7395b54b1ee5525266a961802eaa58f4aaaa961582164ce552dda3c13398aa584b3bca962eceb2a58bddb4a962af692a58e7db8a9612f6698ed152c3005854b099d4152c7ffdf94b15815e52c7b25b94b09c94e52c7725d94b1d0f5652c223d994b0a8f4652c563de94bed255a52c2bdda94bc4a54a52c5865c94b24650602692962bca5e30e252c3005094b099d7c52c5605714b1ec96c52c2725314b15c97452c7725514bed256452c5a1415ed88a58567bc2962d0a176ed852c7a75a14b1fff4852c7575c14b3b950601682963d3ac0a58ae9a0297c352ff258fb1afc962c7adf25861ea7c963a26ef258546abc963a9acf25844ea3c9614b6f7258b2dadc962e16d7258445a5c963a76e725855da9c962c66c7258662829cb0e4bcd257d92fcf15764b0bfd759276c9610aa9b25859687b53d64bf8b95592c793d964be0254592f9125e64b33695992c5b95a64b1ee53f4964c961802e32584cea8c963d92c32584e4a0c962b92fd258ee4af4962f2edd25f692a749613061ff6f692e84a411edad25d8e2824639a4b0c014692c2675ea4b89255a92c2f95aa4b08154a92c3055ca4b1df75292c2bbd8a4b179f4292c7e7df24bd9255c92fece4133dd9258f4fa649613aae9258fe3aa497238a0c26e492d3a447c0189258600bc4963ce2b125fb12b44963ec291258470b84963be2a12585f8b0497c28a8125bc1cbf8968b8231d6df12c259dbc4b1d674f12c5eeddc4b0a7b5712c279d9c4b17174712cf8044f4df6258f38ad8963ba6d625ea12a58962c8ae6258aa2a9896176ec6258f7ba189639defa25860fae897ee8ada25841aa6897544aea25d4228313b544be0256512c7bbd144bebc57912ccda5644b0bef6912ca575244b2b8f7112d96cd444b1fef6112cd1c5044b08277e12c21ed784b0c476e12e0015384b09cf7612d268d584b1fd96612dc405184b42b17a12c5c2d684b24e331ae750963ce294258ee9b9096be52a4258b56b10963d5a84258b3bbe096121eb82585cfb6097e78a98258ba7ba09788d2a825ea3cb2096106a8825f5e2bc0963e7eb0258b8ab4097df8a902599b4b80961616a0258645b0096131680258b85bff161516bfc58ac5b7f1614b69fc5851db8f13df8b295d57e2cae3d9f8b65b347e2c56fdef8b34715be2c2cb5af8b08274be2c21edcf8b172753e2c2e9d8f8b5a9d43e2cc915f78b082f5de2c558db78b1fd94de2f6ae43ea5ebc5af3eaaf1704d2cbc5be2eacf13178b1e5b18af7cf1613d2d5f8d9e2ccda479a9d3c5841aa4f177e72fb38f1e2c5ced478b1f5b61e2cae3d757183c5d394bf7162ecabdc58e72b77163dca9dc58af2bb7167c02adc59756b37162e2e8dc5844bbd71614f6b5c58abdb571618f695c58b038b85bcb8b154b52e2c21ad8b8b0a3b42e2c21c5f38b1fb95ce2c23e416a5d9c58f75a67161436e9c58eedaa717d3b2c9c58fcaa2716fa16f1c58576859d3638b0a8768e2c8494cdb991c58bddb871614f6a1c58e8bb07163bce76b0c0e2c574dfd8b1fff5f62f5b15bd8b0ba34f62c30cddd8b0a335762c74dd9d8b17374762c2bfded8b09ff5b62c54e55089d6c58fffa5b17918ae6c5850ca9b17398ac6c5f462a1b163ffefac5c562aeb162bfedac58a9ba6b1629feeac5efa8aab164d62cac598009f2cb158b09837962c5b5d658be2c56962c755d258b089f5e6278b17f98aa2c58bebb0b16146e82c5859b9d973f98b17df5e62c5b7db98b5591542267317c28aecc5fba2ab317318accc5da62a3317d28af4c584c19cccb698b29316a62f1315298b09df7262e7d15498b84c55ca2713161306e544c262c2005f18b16715c62c5405b18b08f145a2663163ffee8c58a8faa316130616eee462c7ffd118bde457862f8515618bf7456862f0315218b151f7062c5c7d418b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4364aac28dd12ab170f78aac53fd62abfd2968aac754d22abce5570aac78fd42ab8d5960aac5c1502ab15df7f2ad3b6d7cab38f56f2ac2ff53cab0983772ae91955cabb6150467739574caa8e559c7abd9561346b6558bb2b595639ca96558af2b9956ab226cb0d32ac279d8cab17e7432ac5eedf4ab157b5d2ac27edc129da558fffa6957a4aaea558ecbaa95611aeca55849ba2956166ef255b80b82b5b64abf8b9056b74956180292558f38b89563ffea255ee4ab09562bfe82558647bf156151ebc5584afb7156157e9c55ed4abb1563aa6ac55efa8b3157072a8c558b8abd156feeeb455c9cab5156299e9455b5d0b9156f966a45584eab11563baa8455d3cabe157b72ab8558b72b61562aca98558b42ba15689c2a855b700b215614aa8855862abc1567762b0558ec0b415639f69055857db81561232a0558608b01562f768055843dbfe5617f6bf958ffdb7e56120e9f958443bbe563af6af958b93b3e563dd28f958f60bde561722b7958ae8b5e562f1a97958bf8b9e5667ba59ced3cac2a1d8f2b1e8743cac5eedf72b0a7b5dcac5bedc129db95a9b0a6e5689c2eb959dd887463572b099d65cadc3dd172b17bb79cac2a1d672b1d1969cafa6142a3193958fffb8e56190aa395da8ab0e57b64a0bbec1cac7ffdfb2b093f5ecac5c15bb2bbad94ecaf0255db2b094d56cad4d859b2b959546caed455eb2b1fff5acac533dab2b16854cca656563ffee595da8aa9656299ec595ad30a1656f966f9958e8cae6562a32d995f4caa66577dca1d6ef4cac2675532b176964cac2da5132be19578cac7f75632b1f4968cac5d25232b08a92814786563ce2a19584ceb0656760a819591f3bfa562ed2be9585ddb7a562cf69e958feebba562f76ae958f3db3a563b7a8e9585debda561152b695847db5a5639f696958ed3b9a562b4ea6958f28b1a56141a86958e88bea563e12ba958e8485933b52b1fff4d4ac77fdd52b8295554ac533d952b1d85454af7b65e52b08ad594ad943da52bc731494af4165c52b499d514adcc85852b40ad19e960a5788d2fc958456af25791b2c730ee4ac2675392ba895764ae82e5592bf495664af5255192b17dd576c7d256133ab49585eeab4a3a92ba4954a4afd545c92b70170fef69256171ec4958507a12574e2af895b8b3ae2563b0ad8958f41a62579712e895845687fdb512b1d53644af4255112b08c9784ac77dd612b1e8f4b9c74256176a8094c84ac5f4552f1e09585dda82563ff62e16e04ac2fd5f6718095ec0abfc57a22abf15d38ab7c57b3b29f15fb8abbc56106aaf158b82b3c579a2a8f1585679c05bee2b97155b8ac2b3dae2bf8b904a765c56190ae715f58ab34534e2b0c01638ac26750e2b1ec97d8ac2725762b15c96d8ac7725362b158f76927ac563ffeab15e334b2c576a2a8b15fe8abcc570e4ab315c1e2b4c562fea931585feb8c563c36a3158b85b0c561616831599b49ea4bfa2b1ebf5e8ac7efdba2b44e14e8ac5f7dda2b0b2d568ac21549965cd15ec8aa34563a7ef515dd6cad4576152d515fb0aa5456571ee5158aada94563eb6c5158b85a14562b16f9158aa5ae45613169688ec8afa455322b701762347a4561802a91584ceb24563d92891584e4bc4562b92b1158ee4bb493a22b0c01488ac2675c22b0c15508ac2855822b17dd408ac5d7dfc2b16dd5f0ac593dbc2b0c854f0af6855dc2b0bfd570af58559c2b0835470aeeb65ec2ba4655b0accda4cb65d61584cfa5857434ae6158f97a9857bd4ac6158beca18563b9efa15df34ae85666d256b0ed0aec855342b099f750adbac5542b15e5650ac2d95142b14e5790ac5b949221b2158f38b48563ba69215841ab885788d2a215dd6cb0856ff9282158fe3bf056184ebc158bddb705614f69c158ffdbb0563a2eac158b7db30563bce8c159bd6bd0567c02b4158b28b50562b4694158ec8b90562a46a4158bf8b1056176684158ff8be0562f66b815b960a9123b02b0c014c0ac79c5d02b099d540ac774d902b09e9440aef995e02b93e5580ac2055a02b1615480ac5d7dc02b159f500ac7a7d802b0983400adff25ffcb1fc75ff2c209dbfcb0c274ff2c5eeddfcb087b57f2c29ed9fcb1ffb47f2c745defcb0ba75bf2c5bedafcb1de74bf2cdeb5cfcb3e0153f2c79458fcb165143f2c568df7cb1da35df2c7645b7cb15234df2c5fc5d7cb0bb355f2c7c2597cb1d0945f2c59cc2c99f3e58600acf96133ad3e584608c61327cb099d71f2c774d47cb8b6561f2d078507cbade97ef2d4d857bcb50616ef2c298d3bcb166376f2c798d5bcb096366f2c7d751bcb0add7af2c24cd6bcb1d3f6af2c7afd2bcb170572f2ed4654bcb094d62f2c5f7d0bcb09837cf2fed9573cba8a96cf2e1b9533cba9e574f2efb951149a9e58600b27963a3289e59388bc7963a52b1e5e772b4796e85291e58e7db87962f76a1e585ddb07963b0281e585b4bfb962edebee58449b7b96c4169ee5b2d9bbb96761aaee596df9324b9dcb15e54772c7d25edcb17495b72cdeb5adcb1da34b72d40a5cdcb1ffb5372c2e658dcb09915cd261b96125efae5c572aeb9725cadae58af2a6b966f5aeae58ed1aab963ff6cae58bdd9cfe315cb1ee57972c909565cb1daf6972c2f65b6c992e58600b8b963a32a2e59388b0b9779ca82e58460bf397d74ac8e4de72c26a5b9cb84e54e72c2755d9cb15d55672c7e3599cb39dd4672c7395e9cb1ec55a72c768da9cb4a674a72c570dc9cb1d915272c7b9d89cb2f0d0b28613966d8ef8e585ddae3962f76d8e58e7da6396e7f2e8e58b28aa39639ea1ea2e472c300511cb1e717872c207561cb1f016872c2a5521cb08c17072c2b0541cb1e516072c73ed01cb0afb7fb2c5eed7ecb087b6fb2c2fed3ecb088777b2c7d1d5ecb0ba767b2c599d1ecb1ee77bb2c7ba56ecb164d6bb2c570d2ecb176d73b2c768d4ecb0af163b2c5d950ecb16b105027ed96160ebb65d99485c1bb6cb88a54db2c2095d6cb089355b2c2d1596cb620b240862d961802f3658f38acd96133ad3658ae9a4d963ba6) (ReplayFast.packedGroup 6 0xba75e53ab69d6172e9a758efbba9d6121eaa75fc5c85fdb94eb9275453ac2f95e4eb14d7593ac2e7da4ebf8b90b4f649d61802e27584cea89d710eac275860aa09d6142afc758e6baf1d63f3edc758b6ea71d6176aec758f4fab1d6150acc75da3aa31d62cc2f475c0b48593b68ebe4756a3adff2528eb31257c3a791d617faa47584c1b11d62c9e8475dc3aab553f0eb4add3fe46e1d68de2d875d0d2a61d63ea6e8758f97aa1d63ec6c8758bec99fc310eb0a85783afef5560eb160d683ae4ed520ebb3b5703ae8ed540eb0c01603ac79c500ebf8b97fdac7d857f6b08e16fdac73853f6bafb577daf06d410adafb584ceb3ed613068fb5df12bded7faaab7b5d3dab5ed63fba97b58661b9ed63e2add54d3dac788c83b9c7b58a7182d4b0f6b0b39043c7eed61616bbb58645b6ed62d169bb58b85baed61516abb58f45b2ed611368bb58b9dbced62e3682b8d9dac7b7da76b166150da64ed7cb6ae3b58f6fa8ed6db9ec3b5e0da8793b076b0b637edac7d8d7b6b4ef16edac7a753b6b15d376dac2d8d5b6b1f6366dac58cd1b6b1d5d7adac2bb56b6b0bc36adac830c113995b584c29cd73cb6ba9b552dac260d8b6b3d8142dac259df36b17bb5cdac73edb36b78394cdaf06d5d36b174f7c5c6a6d61802c9b58f38a26d7236af1b58fb0ac6d611c2d1b585f8a0493236bd6b570dae0f15436b174f60dad79f5036b82697f5accda57d6b397d6f5acf3553d6b154b775ac5c2d5d6b155b675ac74ed1d6b2b8f7b5aeaa656d6b357d193e75ad613d2eab4cb5ac7a75cd6b0b45535af97158d6b170b435ac746df56b155b5d5ac74edb56bb5350eae66ad6140a1ee8f55ac79c5556b1dd3655afb2d5156b1dad795acdd95656b9d55695ae8ee5256bbe25715ae72d5456ba9b9615ac5b95056b1ee57e5ac5595796b1f656e5ad94cdf0f19cb584c28fa5bd96b1e71565ac2675996b1dd3465ae7ae5e96b1ead5a5ac26b5a96b15ad4a5affd55c96b082f525aeff55896b9735425ac2c9df16b17275c5ac7c9db16b17bb4c5ac21edd16b0a7b545ac259d916b0afb445ac5a1de16b0827585ac579da16b1f07485afbcd5c16b1519505ac7465816b9729405ac9f9dfe6b09a95f9ac7f75be6b08954f9ae375413a9ef358b72abcd63dcacf3584c2a3cd62ca2f7358f28adcd6af42d735860891ef32e6b0801739ac7a754e6b9935639ac5a150e6b096f7d9ac538d766b0b456d9ac2b45366be5c5759ac5c2d566b1d1b659ac556d166b1d3b799aed4d5666b1d5d699ac7c4d266b0b53719ac58ed466b093b619ac54ed066b3b0d7e9ac222d7a6b1e8b6e9ac562d3a6b0c6b769ac212d5a6b1f4b669ac31e51a6b08717a9ac78a4e4e5b5358494b54d618f295358635b94d62cd6a5358445b14d62b1685358b1dbe4d62d36b9358fa9b64d705720b52cc9aed8d5d26b17bb549ac73ed926b0a87449ac7f1de26b09e7589ac5465a26b1d19489ae38d5c26b3ef5509ac5795826b1da3409af78d5fc6b09d55f1acdb1d94f1de358600a78d6112aee35865aab8d63b02ce358b90831431c6bb0357b1ac57946921b6358600b58d6133a9635840eb98d62f4ea63584b3b18d7086a86358f8abe8d6112aba358feeb68d7f8f29a358ec0ba8d612aaaa35b37eb28d62baa8a358f43bc8d6130eb235853db48d63cf692358b7db88d63bcea2358533b08d6155a8235c61abf0d6196abc358f28b70d618a29c358af2bb0d61642ac358ad1b30d639fa0c2cc61ac3005e86b099d5a1ac768da86b1ea34a1ac5795c86b1cfd521ac5945886b0b210616610d61802f83584ceae0d62d6ad8358f5aa60d61986e8358608aa0d63fbac835fe3ca20d63b02f03584aa82753606b1cfb681ac2c1d206b0a87701ac7945406b1519601ac7465006b97297feafcf944de1bfd584ceb7f5617769fd58fddbbf5612f6afd58bddb3f5610f68fd58abdbdf56150eb7d58593b5f56154e97d58bb3b9f573baaa7d58e8cb1f57b4f287d5cf6a87f73f7ab1e715deac774db7abb7554deac7ab5d7ab09ad55eac56b597ab1dad45eac20dde7ab1ef159eac57c5a7ab1d3349eac7cfdc7ab1edf51eac5c5587abeed541eac260dfbab16615eeaeb755bbabc9794eeac7b95dbab0985487c6b757cbaacdd58bdda27531bab099d7aeac57f56bab0afd6aeac9c452bab1ee50ad1797562bf6a5d58543b17563f8e85d58593be7563b4eb9d58ff3b675613aa99d58b5aba756b39ea9d58661b2757fc329094c4eac2675e3ab0ca758eac259da3ab9ed548eac7f75c3ab0cc350eac5ad583ab172740eae2de5fdab087b5f6ac7b95bdab15e7655267b5618aaaa78f76ac26755dab174f676aeb3551dab8ad57b6ac86256dab22316b6ac2eed2dab097b736ac5eed4dab157b636aed4550dab1fc77d6ac2c9d75ab1da76d6ac5d9d35ab15bf756ac5b5555ab16b5656adffe468118ad58600bcb5719aab2d59ec0b4b5612ce92d58bb3b8b562f76a2d58abdb0b563f8e82d58593bf35612f6bcd58f6ab7356b39e9cd58ec0bb3563caaccd4d66ac2cb599abb5150adf633561802f4d5da8aad3562b7ed4d59a38a5356165ae4d58fe3a9356104ec4d595d3a1356dc52f8d58bddae35610f6d8d585dda63562f4ee8d584b3aa3562e4ec8d585d3a2356b39ef0d58426ac3563b02d0d58f2aa43565452e0d58be6a83564c4ec0d58590a03562bca1650ffaac78457eab6bc36faac817d3eab172777aac57955eab087b144e73d56c20a8f5585c8bdd564c060bbadbaae05a5aeaba7554baafe2e4ee39e7558b30a95534eab0c0163aac79c50eab1f617daac238576ab1ce16daac215d36ab1dd775aac5b5d56ab171565aac260d16abdd5579aac330d66ab16c369aac267526abbe2571aac8d7546ab1fdd61aac315506ab09f57eaac329d7aab73ef055377556cac209b4ceaac2a1ddaab21254a206b5563ffecd55d2aaa355613eef5558a77ad5562c3ed5558a8fa55562e3ee555b80b85bbb4aab099d62aac774d0aab1fff7caaf695572ab1edd6caac277532ab15dd74aac310d52ab)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17017a26c7345689b0c416a26e0ee5289b08717226c2635489b086d6226e12e5089bbf297c26c73c5709b17536c26c2a25b389984d8fffa4133d09b1fff5426eba35909bd3c54426df175e09bf28d5826da43da09bff8d4826c5d5dc09b15f75026c2bbd809b091f4026fa8943a3dff8d8600afe36133adf8d8fffa7e378f1aef8d8f64abe361392cf8d8e87a3e36111ef78d8547ade36101ed78dcd86a5e363feee78d84c1a9e362cc2ad24e3c6c30050f1b099d7dc6c7ffd771bf98d6dc6c54dd371b095f75c6c25fd571b14ff65c6c533d171b1ddf79c6c24fd671b81c569c6d6985271ba79571c6d1385471b7cb361c6f1ed5071b14e37ec6c2b457b1b8e056ec6e8a353b1b087176c6c2e055b1b083d66c6c30c51b1b1d817ac6c7f756b1b0a556ac6c7da52b1b099172c6c54654b1b16a162c6c5b950b1b63e105bd7e6363ba6b98df4c6b6637bd1a998d84d9bc633d31b0c0154c6c2605931b1e3744c6e21d413adf18d84ceac6363ba6d18def46a463613bae18d8621a86361486c18d8a99a06363e66fe8d8f1fafa378d4a08ceef46ebc353d1b88757746fcf14129dae8d8fffb3a3612c28e8d8ecbbda363aaeb68d846bb5a362fae968d851bb9a37a3b20936d346c7ffd8d1bc1b54346c2585f51b1d975d46c755db51b08d74d46c5f5dd51b0a375546c24dd951b84c54546c74e564a9f28d851daca363c76d28d8b85a4a361516e28d8465a2f13451b1e9d6146c574d051be48d7e46c2a75791b169d6e46c23cd391b1fad7646c8075591b16336646c5c2d191b173b7a46c28ed691b0a8b6a46c7d4d291b0b5b1aa9792363d3aa48d852db12363cb6848d8b85be2361516b88d8aadb62363c76650acc46c7a75d11b15d35446c31f5911b1d134446ec295e11b16335846c58f5a11b0c3d4846c59c5c11b1fad5046c2275811b1ced4046c7535fe1b1cf15f86c2a35be1b2bf14f86c2a6dde1b0a8b0b5d6bc3615decf0ddd3a8267b1e1b099d7b86ceec454e1b70de7aab5c361722970d8f43b9c3694521650d386f67658e1b9b0d4386c233df61b164f5d86c313db61b174f380b66c361802eb0d84ceaac362b02cb0d8f64a2c361392f30d8ae4acc363b92d30d8bcba4c362beee30d8e87a8c36111eed24e186c2675061b1dd37e86c7ffd7a1b1ddd6e86c2f753a1b0ba37686c2acd5a1b16b36686c7acd1a1b0b377a86c7cdd6a1b1e8f6a86c757d2a1b1cff7286c24cd4a1b17336286c57fd0a1bad297c86c754d721b990d6c86f06d4159d990d84f4ba4362a72a90dc486b2436130617dec486c5f7de21b16615886f0435a21b14e34886fd835c21b88a55086c2b45dc19c10dff06a04371ab21d3eff06c20d57c1b7f776f06e9e553c1ba65557fa7b8361126ae0d8e98b383616a68e0daa28821c3ec1b820d5b06c74fdac1bd3c54b06eeb65cc1b17ad5306fbaa58c1b53614306e06a5f41b1d195d06c5c2db41b0bc94d06c2c2dd41b08cb5506fcaa5941b0a8b4506c2d2de41b0a9b5906c78eda41b38574906e1505c41b0b535106c224d841b1d13520660836106afc0de82caf0374f2adc0dd32aa70363a32ec0d8a8cab0375feacc0d85e4a3036176af40da378ad03616a6d40dab6ea503612d2e40d85b4a4033481b15d36206c2b45081ba80d7c06c58cd701b1fad6c06c7d15301b089d7406cdb84a8f1a80d8e9db20362e76880d8b85bc0361516b00d8435b4036175687b4c806c3005c01b1fff5006d1bc5801b44e14006e17d5ffeb1d815ffac24bdbfeb0b814ffaee6e5dfeb514b47026bfd61002cff58600a3fd63d3af7f58ae9adfd63f7ed7f5f77aa5fd629c6e7f585daa9fd68de2c7f5a270a1fd610aafbf58fa9aefd616a6dbf584eaa6fd618faebf58f0aaafd6112acbf5d852a2fd63b02f3f584e0acfd733ead3f58a8ca4fd616d2e3f58ab4a8fd62edec3f58ed7a0fd61626fdf5fddaaf7d6104addf58b80a77d63f02edf5c2faab7d6125ecdf585eca37d7cbeaf5f58b19ad7d675c2d5f58b9da57d6607a33f0f2fac7eb54beb0cc562facc7842b1985f584e1be7d67c3ab9f58f08b67d690c2c864ccfac7b95d3eb88a554facf87593eb092f44fac2b452d69f1f58fd6ac7d63e8ad1f5ea4287a3323eb0ad170fac21c543eb087960fac263503eb08f97f7accfc57deb0b396f7ac7c6d3deb158b0fd57bbd63ffeaef59f6ab3bd672fa8ef59cc1bdbd706eab6f5f67ab5bd616c696f5d57ab9bd679aaa6f58aa5b1bd6169686f5be2ebebd62e16baf58545b6bd62ab69af58e9dbabd7076a614ad57ac574d95eb1fff457ac232de5eb1ecb597ac5c2da5eb158b497ac552dc5eb1e1b517ac22ed85eb0a71417ac58cdf9eb0c8d5e7ac2275b9eb169d4e7ac2bb42fe9ecf58400ab3d63d3accf58ae9a33d616a6f4f5863ead3d7614ad4f58b1ea53d72eeae4f58465a93d61996c4f58565a13d62d96f8f58f65ae3d62e16d8f58445a63d61516e8f58f45aa3d62b16c8f58aa5a23d61136f0f58b0dac3d61876d0f5858da43d617d6e0f5845da83d614e2c0f58638a03d6a31eff7599f8afdd617aadf75c15ca7dd639a2ef758546abdd62b26cf758b80a3dd67512f7758fb9addd63f82d7758aba964c32eeb080173bac59c54eeb1fff63bacf3550eeb154b7dbac2d2d76eb7c5d6dbad817536eb170b75bac2a2d56eb097165bac7f2d16eb1d1b79bac74ed66eb091b69badd80526eb33f171bac5fd546eb3c5561bac837c2e0183758b38bf5d63d3abd758ae9b75d63ffe9d758585bb5d63e16ad758645b35d6bcba8d75ef3abd5d62e16b5758445b55d61516957585a9b95d62a96a5758f0db15d613d685758b0dbe5d61876b9758565b65d63bd69975863eba5d614e2a9758638b25d69ed289758bfabc5d617aab175d852b45d611a29175fddab85d639e2a1758ac9b05d6146281758544bf9d63ee6be75ccec855d3bceb0b0b4f3ac322ddceb170b573ac2a2d9ceb154b473ac2b2deceb0a715b3ad3da5aceb0c8d044e659d667e2098cf33ac270d4ceb1d29633ac24450ceb1d197d3ac98242cb1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xffad5836c5605a0db1d974836c2fddc0db1f0f5036c223d80db0b8f4036c76154e29ffadfe94afeb7eaa2dfad846fb92533f5b1fff77d6c754d5f5ba7ad67d6c2e0d1f5b16377bd6c7c3d6f5b1e1f6bd6c297d2f5b0a7f73d6f62e411fda7ad8400b1eb63ffe87add8a6beeb7c75abbad8e80b6eb612c29bad8ecbbaeb63aaeabad846bb2eb62fae8bad851bbceb6126eb3adbce7b4eb63a7293adb80bb6763c75b1e7151d6c7a75875b1dd341d6c7ffdfb5bf14d5ed6f06d5bb5be0ad4ed6c5915db5b1e4556d6c25159b5b154546d6c5d5deb5b15f75ad6c2bbdab5b091f4ad6c747dcb5b0c4f52d6c7bbd8b5b153942d6c260df35b14e35cd6c5985b35b90ad4cd6f06b5d35b1ee554d6c5a15935b1faf44d6c2b45e35bd0ad58d6df3e5a35b1f5348d6c2d4dc35b09cf50d6c31f52d69c1ad8f4ea06b615a2feadd956afab62f76dead8543a7ab6108eeead8e8cabab61792ceade856a3ab7000af6ad8fa9adab616a6d6ad84e7a5ab618fae6ad85a2a9ab72d6ac6add852a1ab618f2faadaa3caeab7501adaad8b1ea6ab610d6eaad8545aaab62e16caad8565a2ab63b56f2ad8e8da9533655b0bbb6956c7d1d255b09677156c3005455b1e9d6156c2675055bd0ad7e56c7d4d795b0b536e56c244d395b0c7d7656ec295595b083d6656c7f75195bc4ad7a56c7605695be6756a56c273d295b96b57256c7ebd495b17690602712b63ed284adb37ebe2b6180ab8ad8b43b62b63f5e98ad843dba2b72d6aa8ad8623b22b7000a09cec456c2815e15b0c055856c2da42d61d0adcfe68e5f3215bc32d0af7782b61802a0ad84ceb02b63ffe80adf896bfcb63d92bf2d84e4b7cb62b929f2d8bcbbbcb63a1eaf2d8447b3cb6151e8f2d8ffbbdcb611eeb72d8a9cb5cb61306972d8a71b9cb62cc2a72d848cb1cb6150e872d8f43becb62f76bb2d853db6cb63ff69b2d8e8bbacb62df6ab2d8ef3b2cb66f5a8b2d9f00bccb62ca2b32d8f28b4cb63b46932d8570b8cb7ba5aa32d8407b0cb7812a832ddd6cbf4b62f5abd2df754b8333ba5b16714e96c79c5da5b1dd35696d53ad9a5bdb094696cf1c5ea5b16c35a96c53ddaa5b17f14a96c2ecdca5b0c895296c56458a5b0a494296c5dcdf25b38295c96c73ddb25ba2a54c96c2f65d25b08255496c7995925b0b6b4496d95fc2ed5f12d8fffac4b7399ad12d8a9ba44b612bee12d84bfa84b629fec12d8a67a04b63bbefe2db487af8b7919ade2d8fffa78b6127eee2dfe16ab8b62cc2ce2db5d0a38b6f966f62df916ad8b63aded62d8449a58b629c6e62df706a98b616a6c62d8468a18b61476fa2d8f1dae8b68de2da2d8b85a68b61516ea2d8476aa8b643beca2d8f2da28b62a1a089cf916c5a15645b099d6916e9e55245b6ba17116dfddd445bdb956116c5465045b76f704ea7f0b6133abc2d8fffb70b6177e9c2df77abb0b63d42ac2dd3cab30b6d7428c2dbfbbbd0b7ce52b42dbe59b50b71d9a942d8a71b90b615a2a42dede6b10b62d0a842d8eb7be0b7779ab82d8feeb60b62caa982dcce6ba0b613aaa82d848cb20b63c2a882d85e4bc0b73f9ab02d85a9b40b61626902dffe6b80b62e16a02d8aa5b00b610d6802d844da47d3ff9b15d35fe6c746dbf9b1d3b4aa667f361476efcd8b1dabf361276cfcd8a9da3f362e16f7cd8445adf363d16d7cd8ac5a5f363b56e7cd8e8da9f3618d6c7cd864da1f361096fbcd8fa5af533779b1f1515ae76f363ce29bcd84cebaf362a32abcd8e8cb2f37339a8bcd8feebcf364fceb3cd8454b4f363e2a93cd85ddb8f363f76a3cd863db0f362cf683cd84eabf7362f76bdcd843db773614f69dcd8f3dbb7363caaadcd8ae6b3736139a8dcd8e7dbd736190eb5cd8463b5736180e95cd8ea3b973678e2a5cd9bd6b17362e7285cda814be7362ca2b9cd8ac8b673614929ab4cce6c3005d39b099d54e6c7ffd939b1fbd44e6c5955e39b176958e6c27f5a39b1f6948e6c5bf5c39b09d550e6c75bd839b089540e6e5ad5fd9b1d815f66ea565bd9b162f4f66c31eddd9b17bb5766c78459d9b0a7b3beb63b36133af6cd84c2adb36e1eed6cdcadaa5b37572ae6cd8a8ca9b363a32c6cd8bdda1b363f76facd863daeb362cf6dacd8f94a6b362e52eacd8e7daab3610f6cacd853da2b363cf6f2cd8feeacb3678e2d2cd8fd3a4b36180ee2cd8ad3a8b3613fac2cd8fb4a0b36a052fccd9bd6af336181adccdbdce85943399b099d7666c774d599bc4cd6666c2775199b09b37a66c78dd699b08cf6a66c577d299b15397266c260d499b4edb1c7a71337b19a84cd842bbe3362a72b8cde466ba633b19b690f4c66ea335d19bc8cd57866a337069ac8cd841aa233617eaf0cddd6cac3362f5ad0cdf754a433629c6e0cd8f4ea83362ba6c0cdc0d4a03362e16ff4d8465afd362bd6df4d8e9da7d362faaef4dc9a6abd361116cf4d8525a3d363fd6f74d864dadd361576d74db474a5d36113ae74d8f2da9d361516c74d8f1da1d363ea6fb4d85a9aed363a26db4df246a6d362c66eb4d8b1eaad36187acb4dd052a2d3657e2f34d8ac6acd362a6ad34d8e6885783269b165b71a6c58ed469b1f5361a6e623416a5834de53abf536147e7facdea6c2005ba9b0ad14ea6c21c5da9b1dc156a6c76859a9b0c4146a6ca195ea9b098d5aa6c2ce5aa9bee0d19f8655362c66e54d99f8bc7d34a9b96b562a6c2d150a9b0b397ca6d51e5729b0bb96ca6c2a2d329b166b74a6c796d529b158b64a6e6235129b169b4b3a7c5363ffe914cd8a6c7ffda29bde4d48a6c2f95c29b14d750a6c2fdd829b1cef40a6c2e7dfc9b0c5f5f26d6bf43cbdde4d8fffa79374d1aee4df426ab93692bace4de746a39361002f64d8b38ad937a78ad64db687a593784f2e64dbe2ea9937e51ac64dbcaea1936eebefa4da4f7ae93685deda4d852da69362cb6ea4d8b85aa9361116ca4d8b25a29361196f24d8af5ac9361436d24d8f4da49363a76e24d8adda89361576c24d85eaa09377b72fc4d99f8af137589adc4de1dca71363b82ec4d8b76a1b83589b08016626c59c5189b) (ReplayFast.packedGroup 6 0x150f73cec7c3d4f3b088f63cec263d0f3b0b8f7dcec283d773b1ff76dcec22b5373b1d3975ceea4a54251ab9dff0eb2e77a1728b9de36cbce770db2b39df45cb4e77c172939dfd6cb8e77eaa2a39d846fb0e763a72839ded6c87f7bfb3bc59d5ecec7ffdbb3b8e9d4ecec57dddb3b088f56cec2a3d9b3b158f46cec2e3deb3b0a0f5acedc59dab3b08f74acec7a0dcb3b153952cec76153129c59d8fffa16771d3af99dff0eae677bd3ad99d84ffa66762bfee99d8abbaa6763a3ec99d8f2fa267612bef19d8f3fac67611fed19d855fa46763bfee19d8a67a8676d21ec19def6ca06771d3afe9d8b30afa77feb2da94ef4efd5453d3bf495774efa2e55d3bd8d9674ec237cf4d98e9d8b06bda762a5ab69d8600b5a763ffe969de60eb9a763fe6a69d8405b1a761816869d8505bea763b4aba9d8fd2b6a7618ca9a9d8532baa762ccaaa9de0ecb2a7741728a9dd736bca772172b29dcf8eb4a762b02929d855bb8a762beea29d85fbb0a762a1e829d8e87bf2763e1ebc9d8447b7276151e9c9d84c7bb2762b1eac9d85c7b32767b0a8c9d9ad8bd2763a76b49d859db52762e16949d8445b92762a96a49d844db127614b6849d8415be2763a72b89dd38ab62778252989ddf8eba2763b0aa89d8f41b2276123a889d8e8ebc2779712b09d8ffbb42763e5a909d8f07b82772242a09df770b02763c62809d84d8bfc762a62dcc0df8ef04a5be3b951d6dac67c763ffeef1dff0eabc771e3acf1dfd6c823fb1e3bf91d7b8ef6c756e3bf4956b8ef42e52e3bf551738ef1b654e3b86d9638ef82e50e3b08df7d8ee79b5763b69a515ea76c763ffe9b1d84ffbac762bfeab1d8abbb2c763a3e8b1d8f2fbcc7612beb31d8f3fb4c7612fe931d8effb8c76da1ea31d9ad8b0c76f8ba831df46cbf4763a76bd1d859db74762e169d1d8445bb4761136ad1d852db347610568d1defa8bd4763ffeb51d8f96b5476177e951daed6b9476fefea51d850eb14779282851df4a09cb03f23b1fff5c8ec2475b23b1d1d4c8ee4475d23b09ff548ec57fd923b1577448ec747de23b1e5f588ec257da23b097f6f0e64477e92ae11dfaa8a847771b2c11df45ca047611beac1cff0ec7ffd7c3bfd290a7f778763ffe9e1dd60ebb8763cfeae1d8effb38767b0a8e1d9ad8bd877d1b2b61d8e9db58761176961d8b85b98762b16a61d8bc5b18761396861d8f65be8763bbeba1d8f96b6877543a9a1d85dfba877d7a29120d50ec59c5943b1fff450ec7cb5e43b0bbf590ee4485a43bfb61490ec981dc43beee1510ec533d843b35f9410ec78c5f83b15315e0eeabb5b83b1cf14e0ec7685d83b7f2d049f6b077eaa26816e60ec7ffd183bb81d7a0ec5e15683b0b576a0ec27dd283b14ef720ec207d483b161f620ec547d083b171f7c0ed205c2dddb81d8fffb6077c03a981d8b56ba0763faea81d8a87b2076183e881d8bcfbc07618feb01d8f3fb40762afe901da40b85b7bc03b1705500ec2d25803b1fff400eedfb5ffdb15975ff6c2addbfdb0bb74ff6c7edddfdb167757f6c25dd9fdb157747f6c2dddefdb4817043b6dfb63d3ad7ed8ae9a5fb63ffee7ede186a9fb73bdac7ed8f2ea1fb612bafbed8419aefb63a6edbed8b9ba6fb6131eebed8f8faafb616becbed8ebfa2fb615fef3ed85ceacfb618bad3ed84ffa4fb70db2e3ed920ea8fb61476c3ed8b85a0fb61616fdedbce7af7b6399edded99b48cef33bdb1fff76f6f97b55bdb08c966f6c2e5d1bdb1ef77af6c77dd6bdb090f6af6c5c3d2bdbd7390647797b63ffea5edcfd6b17b783b285edd736be7b782dab9ed8547b67b63a3e99ed8f2fba7b612bea9ed84bfb27b611fe89ed8a7fbc7b63bfeb1ed8fffb47b73eda91edef76b87b613caa1eddc18b07b6d21e81ede7a4bfbb6177ebeed8f968777bbddbdf514f76c7ffddddbbaed5776f5bb59ddb73214776ee0c5eddb1f2d5b76f3d24177dd6ed8e8ba5bb62e2ee6ed844ba9bb62f76c6ed853da1bb62af6faed8e7d925f375db1fff6d76cd7e535db14cf7576c761555db16616576f416515db499d7976e9e5565db46e16976c746525db15197176eb3b545db73216176c745d05db17177e76c225d79db17bb6e76c29ed39db157b7676c73edab89aced8600b33b63ce28ced84cebd3b7b72ab4ed84eab53b63e2a94ed8b60b93b63fbaa4ed8b7eb13b63ed284ed84febe3b752b2b8ed8ec0b63b639a698ed8bddba3b618f6a8ed8e7db23b6160e88ed8f63bc3b614f6b0ed9e38b43b6180e90ed8bf8b83b66f5aa0eda704b03b62ca280ed8f08bfdb61492bf6d84d4b7db62cf21de4cfb6c79c5dedb099d57b6c774d9edb1fff47b6ec525eedbf16d5bb6e25b5aedb35f94bb6c533dcedb1d8553b6c59858edbd05943b6d2675f6db53615db6c7465b6db15194db6d3b85d6db732155b6e95b596db0b5d45b6c2ca5e6db08a959b6c76f5a6db09bd49b6e3c35c6db0bbb51b6c31ed86db17bb41b6c29edfadb08fb5eb6c73edbadb1ec74eb6c585ddadb0c9756b6c301d9adb4e0946b6c734deadb37ad5ab6c7445aadb17094ab6c7c25cadbbd291f82695b61802c56d84cea15b63fbaf96d862aae5b62dfad96d84fea65b613aae96d8b60aa5b7ead2c96d8bddaa56312dbcf49656c7c5b63ffeb16d84f2b45b77062916d8f96b85b6177ea16de7a49a43b82dbbe6d40b6c57ddfcdb1d0f67366f9b7d172de6ddc6cb39b33cdbd8d97736ea1142d9dae6d8ecbbd1239cdbc86d4736e99b5ecdbfad95b36ff4a5acdbf5514b36f82e5ccdb08df59d6699b61802c66d84cea19b62b02fa6d8f64ae9b61392da6d8ecba69b617eeea6d8f87aa9b6111eca6d8640a29b629baf26d85c7ac9b6e2ced26dc136a49b7b8dae26d8a9ca89b63d06c26dd8e28786304db1ff77e36c5a0d78db9c6d6e36c74e54e299c6d8a9cbb1b63c32ac6d8543b31b62d0e8c6d8f43bd1b62b0eb46d8bddb51b610f6946d853db91b62af6a46d8ffdb11b6178e846d8b7dbe1b63bceb86d8b13b61b62b2a986d8ad1ba1b66f5aa86d8b308c45b90db0c014436c2b95e0db))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f149dec32cdc77b0c4f51dec7fbd877b0b4941dec2a15fb7b984d5edec5985bb7b9abd4edefc6f5db7b096756dec5d9d9b7b3ef546dec8c75eb7b17bb5adec55edab7b15e54adec73edcb7b0b0752dec2a1d8b7b1fc742dec279df37b097b5cdedf3e5b37b15a34cdec768dd37b09d554decdb1d937bf3e544dec73d418a1f1bdd95eac6f63ffed1bde52ea46f61416e1bd85daa86f62feac1bd8f0da06f61236febd8a8dafaf62e16debd8545a7af63d16eebd8f35abaf61696cebd8f1da3af611d6f6bddc5eadaf64e22d6bd8e8ca5af6c20ae6bd93aea9af62b52c6bd91f3a1af6165efabd84e7aeaf63f5edabd85ec955fb357b16e5755ec7b95557b9dd5655ee2a95157b698f795eca6759549b2bd84ceb4af794ba92bd8ea9b8af61776a2bd8fddb0af62f7682bd843dbf2f6150ebcbd8fe3b72f613ce9cbd8bfdbb2f6190eacbd8463b32f6142e8cbd9388bd2f613aab4bd852ab52f618aa94bd8b58b92f63fbaa4bd8f29b12f6140a84bd8661be2f6442a1ee8dc5ec2675b17bca5d4c5ec754dd17b0a0b545ec2a1d917b1687445ec561de17b17bb585ec21eda17b157b485ec2fedc17b1f47505ec305d817b1f67405ec589dfe7b09d55f9eceec5be7b0a554f9ec3155de7b16b1579ec7f759e7b1e53479ec2815ee7b0cc35b9ec7ebdae7b17bd4b9ec224dce7b156305a969cf63ce2c73d8ee9a1cf794bafb3d8ea9aecf7fc7adb3da559a6cf7c27aeb3d8b22aacf62a8acb3d8627a2cf61692f33d8542accf7309ad33d8b30a4cf63ffee33de52ea8cf61416c33d8eeaa0cf6574efd3db714af4f63f8edd3d8413a74f62c4eed3d8bddab4f610f6cd3d8abda34f61776f53d84b3ad4f62e0ed53d8623a54f62b0ee53dc002a94f6139ec53df79aa14f6168af93dc238ae4f64e22d93d8e8ca64f6165ee93d91f3aa4f617b2c93d8fd7a24f6104af13d8f32ac4f611d6d13d8f45a44f62a36348cf09ef2975427b1d53609ec282d027b0b49493a7f8f794babe3d84c1b78f616929e3d8e96bb8f6150aae3d8627b69739c7bca5d471ec754dec7b0a0b5b1ec3215ac7b0b494b1efe2e5cc7b77bd40b4698f61692c63df6eea18f787bafa3d8f38ae8f63ba6da3dc74ea68f794baea3d8ea9aa8f61416ca3dd9eea28f62e0af23dd6acac8f7812ad23dd386a48f6129ae23d84c1a88f7ceaac23d8b30a08f63c8afc3d84a2af0f62de2dc3d84f8a70f61666ec3d8659ab0f7d7bacc3dd81ea30f62bcaf43d9455ad0f7107ad43d84b3a50f6463ae43d8bdda90f6150ec43d84f3a10f64e22f83d8ed1ae0f62b46d83db9fca60f63c46e83ddf72aa0f65e02c83d85b487ebb107b9fdd781ec5eec69a5b03dc74eb40f794ba903d8505b80f67deaa03dcfeeb00f62f76803d8543bff770ababfdd9388b7f76760af3dccfeee3a75dfbbca5d57eec282d9fbbf3dd47eec2075efbbca5d5beec754dafbb0bfb4beec7d1dcfbb1e2753eec329d8fbb1e6743eec305df7bb1fd55deec7fb5b7bb9ed54deec794d1159ebddc74eaaf7794bacbdd8505a2f762d0af3dddf7287ebb67bb8e9d69eef297527bb0a0b71eec57bd47bbe75504a770f7794ba83dd8642bf777bbbabddd8af79205bbbbbca5d4eeec282dea29eddd8e96b29735bbb1e7166eec774d1bbb8e9d7aeec5ab56bbb1ead6aeec26b52bbb15ad72eec76b54bbb1db362eec5f5d0bbb08377ceec59dd73bb090f6ceec743d33bb081f74eec2e7d53bb1f9f64eec29fd13bb167f78eec75fd63bb0b7f68eec7bc523bb1d3370eec7cfd43bb0b4960eef297503bb1d2d7f6ec2a157dbb1d396f6ec7b7d3dbb8e9d776ef29755dbb1d53676ec282d1dbbda5d7b6ec28fd6dbbad596b6ef02552dbbb515736ee9c354dbb3165636ec59850dbbcf5d7d6ee6b7575bb16856d6eefb9412dd9addc74ebab7794baaadd8505b2b7651568addc66ebcb7612ceb2dd8ab3b4b76463a92dd8bddb8b7610f6a2dd8543b0b7613ce82dd8553bf3762a32bcdd8ed1b73773daa9cddb9fcbb3777dcaacdd9780b337616d2096ec66ec2675e9bb34d35a6ec5eeda9bb08874a6ec329dc9bb9ed5526ec7f7589bb0c95426eee375f1bb61056aae6e3761802d8dd84cea63762d0ee8dd8f43aa3762b0ec8dd843da237614f6f0dd8abdac376174ed0dd8b7da43763bcee0dd8b13a83762b46c0dd8ed1a037613aaff5d8b5eafd7614aadf5d8e7aa7d762c9aef5d8ec0abd763e820c50e7aec30051ebb099d7baec73956ebb1ee56baec57952ebb3ef573aeedc354ebba95d63aee15750ebb17bb7daec2eed76bb08876daec329d36bb9ed575aec7f7556bb0c9565aef557516bb168779aec7a1d66bb158769aec21ed26bb0a7b71aec55ed46bb14fb61aec2e9d06bb16fb7eaec779d7abb16276eaec79453abb165176aec27555abb1d1166aec73d51abb1f417aaec7a8d6abb16bd0b26755761802955d8e8cb95762a32a55d9dd8b157647ce588ec2aec3005f2bb08fb5caec73edb2bb0a874caec7945d2bb699d0e8c6a5777cbac95d85dda25763f76f15d8bddac57610f6d15d8e7da4576150ee15d8553a85762ca2c15d8e8ca05773daafe5d84c88bc037cbb099d6f2ecf0253cbb0a87772ec5a1d5cbb1587672ec5eed1cbb087b7b2ec55ed6cbb1d876b2ec329d2cbb0c47732ec589d4cbb0899632ee7b550cbb1fdd7d2ee3c3574bb0ac3042c769771d3a9a5de52eba9763aa6aa5d8505bef5394bb1fff452ec2d25e4bb90b9592ef0765a4bba0b9492eeb9b5c4bb84d9512ec7ffd84bb8e9d412eff675f8bb09e95e2ef0175b8bb09ff4e2ec57fdd8bb1577562ec2a3d98bb1d1f462ec797de8bb095f5a2ec79fda8bb08ff4a2ec53fdc8bb0abf522ec77fd88bb905d422eec525f0bb08ad5c2efa365b0bb1ff34c2edcc85d0bb1717542ec29ed90bb0c7b442ee3a75e0bb2189582ee9555a0bb092d456c6417613cae05df46ca8176115ab148e02ec300500bb099d7fcee3a757f3bf4956fceeae753f3b158177cec7b255f3b09c967cec57251f3b1dc97bcec2add6f3b15f76bcec2fdd2f3b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1ef772fec243d4bfb170f62fec323d0bfb1e8f7cfec74e573fba27d4b9c767f63ffe99fdf0feba7f629aea9fd85fbb27f639de89fd85cfbc7f618beb1fd8f2fb47f63abe91fdc27e85a7bc3fb1fff50fef3bf583fb178540fec2d5dfdfb09f75f7ec207dbdfb161f4f7ec547dddfb171f577ee89f5f039cefd8fffa3bf72dfaf6fd84ffadbf63cfed6fd847faf3f32dfbaddd737ee6bf54dfb0b83637ec58dd0dfb1f0f7d7ec787d75fb1cff6d7ee13f413bd9afde97ebabf61746aafd8b9bb2bf6131e8afd8f8fbcbf615feb2fdc27e82f7ba5fbbcfd497ec7f5dc5fb150f517ec307d85fb0c7f417ec55fdf9fb84fd0b6f6f3f794badcfd85a4a73f6150aecfd8fffab3f77f7accfdfc7ea33f612c2f4fd8ecbad3f63aaed4fd8beba53f6146ee4fd849ba93f6166ec4fd856ba13f744fa4816fc7ef85f571fba57d6c7ec7ffd31fbd0fd747ec54dd51fb1d1f647ec25fd11fb1ddf787ee35f561fb09e975be743f63ba690fdd6eeb83f7fefaa0fd8ad9b03f63c6e80fd8e9cbd5f3fefbdf7d5fbec27a51af9df7dcbbea7df62a72ef7de7beabdf70efa16d6e7bee3a751efba27d7bbefd5f56efb0bef6bbef5ef43ddd977dd13eb9df63c9ea77d842bb1df6189e4816c3bec7ffdf6fbab7d5dbec54ddb6fb1d1f4dbec25fdd6fb690f503e6adf61802cb7d8f38a2df744faf37dd6eeacdf62a72d37d84c1a4df7bafae37d8fb0a8df611c2c37d8ef8a0df63c6efd7da7ebaf5f68b823caceebee3a753afba27d76befd5f55afb091f66bef7ef417dd8d7dc2beb6763eafbe57d5abef6765aafba27d4abec577c83c1e57dd03ea15f34afb1fff62bec5e5d62f9857d8fffbe5f744fab97dc4beb65f6299e997d8ba7ba5f610aea97d8627b25f6119e4816c4bef2975e2fb0a0b40b46c5f62beed17d8e87a45f7ccfa0a8ef0bec774d42fb1fff60bee3a7502fbca5d7f3ec282d7cfb0ab36f3ec5acd3cfb1eb3773ec7cdd5cfb15ff673ec74e51cfbda557b3edd1456cfb0acf6b3ef29752cfb0a0b4ab4799f61802a67d84ceb19f794ba867d8f64be9f61392ba7d8ae4b69f63b929a7d8447ba9f62b1eaa7d8e96b29f63a728a7dd13ebc9f7da4ab27dc74eb49f794ba927d8505b89f7ceaa1ff6d13ec267584fb1fff413ec2f95f8fb17dd5e3ec235db8fb1cd74e3ec7eddd8fb1df7563ec53bd98fb0aef463ec5e7de8fb1f9f5a3ec297da8fb165f4a3ec257dc8fb0b5f523ec5d7d88fb0b49423ec74e5f0fb1e9f5c3ee3a75b0fbca5d4c3ec754dd0fb0a0b543ef81f590fb1d2d443eebc35e0fb0835583eea2e5a0fbb515483ef9d554e19e07d8542b297340fb8e9d603ef297500fb0a0b7fdec59855aa9bfbd8fffbffb3bf7befbd4fdec787db171efbde7deabef639de4816e7defdef51f7b0c1f240b7def7af7ab7bd8f8f9205baf7b1e714bdec774dcf7bca5d53dee98f58f7b083543dec5c55f77bce3d5ddee9cf5b77b0a2d4ddec2cb5d77bfe3d55def84f5977b164545dec7915e77b094559dec5515a77b) (ReplayFast.packedGroup 0 0x15bfbca5d66fec74b51bfb1fff7afef67f56bfb08c96afec2e5d2bfb)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b73 : f 73 = false) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 53, 65, 72, 97, 145, 146, 152, 193, 207, 208] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 73 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 104).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 146 ||| 2 ^ 152 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h146 : (2 ^ 146 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h53, h65, h72, h97, h145, h146, h152, h193, h207, h208]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 146/2=73 by decide, show 146%2=0 by decide] at ek; simp [b73] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R3.H2 := by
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
  have result := Packed32Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L2Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b73 : CertH5.Sinz.extAssign p w 73 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (73 : Nat) = CertH5.slot 8 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (8, false, false) (by decide)).mp ⟨i, (coord (q i) 8 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b72 b73 b76 b96 b103 b104


namespace Packed32Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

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
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed32Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L3Proof : Packed32Bank.R2.H2 := by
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
  have result := Packed32Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L3Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed32Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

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

end Packed32Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L4Proof : Packed32Bank.R1.H2 := by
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
  have result := Packed32Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L4Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof (Packed32Bank.R1.main (Packed32Bank.R2.main (Packed32Bank.R3.main Packed32Bank.L1Proof Packed32Bank.L2Proof) Packed32Bank.L3Proof) Packed32Bank.L4Proof))
