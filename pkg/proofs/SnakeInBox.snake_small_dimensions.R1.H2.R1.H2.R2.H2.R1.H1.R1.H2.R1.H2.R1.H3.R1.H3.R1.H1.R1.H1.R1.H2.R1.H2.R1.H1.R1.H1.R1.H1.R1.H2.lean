import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(35,false,true),(37,false,false),(31,true,true),(55,true,true),(31,false,true),(41,false,false),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,false,false),(37,false,false),(31,true,true),(55,true,true),(31,false,true),(41,false,false),(41,true,false),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 10939850883))) (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (leaf 39034206347267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 22541666230281)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 92918464454791))) (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (leaf 110512261111943)))))) (.fork (.fork (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (leaf 81000833945388945089052676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 95118293082253) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198697607) (leaf 120294539230241169366663302)))))) (.fork (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 98416693764227)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (leaf 122109329903209914249134212))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517546408279781031942))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 48929945346069) (leaf 18143619768329)))) (.fork (.fork (leaf 31337759301641) (.fork (leaf 48929945346057) (leaf 18143619751945))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595979))) (.fork (.fork (leaf 3959644179) (leaf 6107127827)) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (leaf 15944730714125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (.fork (leaf 1302559) (leaf 18144022454295))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122606352326811) (leaf 122606218076311)) (.fork (leaf 122606218076303) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128104984289447))) (.fork (.fork (leaf 128104447385737) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 33538124898317) (leaf 59927477723179))) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (.fork (leaf 61026049810471) (leaf 34637770743823)) (.fork (leaf 61027123585067) (leaf 61026049810447)))))) (.fork (.fork (.fork (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 105015105872015) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (leaf 106114751733905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 33538661834773) (leaf 64325524299827)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 64325524299797))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 134702322573477) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 34638307680295) (leaf 65425170161715))) (.fork (.fork (leaf 30239992635415) (leaf 65424633258007)) (.fork (leaf 34638307581975) (leaf 65425170161703)))))) (.fork (.fork (.fork (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 100617327796375))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 106115288604825)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472861) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (leaf 4362477601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54431396159491)) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 42336097181701))) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926090784102505085681668) (leaf 125907571875973)))) (.fork (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 118211393167559))) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 1646665))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 59929625469003))) (.fork (leaf 59928551710733) (.fork (leaf 51132727140421) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 1695823) (.fork (leaf 52232238784527) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 61028197556239) (.fork (leaf 100949364581849158054887438) (leaf 100949364644899552838074382))) (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843434513) (leaf 62127843418185)))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 122609976533143) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882073) (leaf 103972048137830297584173128))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 67626206978075) (leaf 67626072629275))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 1810525) (leaf 68725718491165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196))) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 123709622460577)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15772442819))) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (leaf 64328209031237))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805190037703) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (leaf 138004481728683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (.fork (leaf 140203773255855) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856913489)))))) (.fork (.fork (.fork (.fork (leaf 62129722499121) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (leaf 139104664461493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672183) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 151729562424653919393988790) (leaf 151729562424653919393857718))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8523833451) (leaf 8255332459))))) (.fork (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4309257))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (leaf 4260111))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))) (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4358445))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (leaf 4227389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4342091))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095))) (.fork (.fork (leaf 4227409) (leaf 4292945)) (.fork (leaf 4211027) (leaf 4325715)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103))) (.fork (leaf 4227417) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (leaf 4227445)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4489633) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (.fork (leaf 4473271) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4407759) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 4489693))) (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315))) (.fork (.fork (leaf 4555235) (leaf 4489709)) (.fork (leaf 4424181) (leaf 4407799))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4489725) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4489727) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (leaf 1138795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 9664421904) (leaf 14698020880)))))) (.fork (.fork (.fork (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 116558433779736)))) (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (leaf 13691543628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 13087637548))) (.fork (.fork (leaf 112161729380396) (leaf 116559775957036)) (.fork (leaf 11543470124) (leaf 14698250284)))))) (.fork (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 11543666732))) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 14698315828)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 136351656640566)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (leaf 14228611156)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))))) (.fork (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))) (.fork (.fork (.fork (leaf 136353133035596) (.fork (leaf 117661971955796) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (.fork (leaf 136353669906516) (leaf 14362042454)) (.fork (leaf 14362173526) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 38790381618) (leaf 39193231434))) (.fork (.fork (leaf 39327498320) (leaf 39461732434)) (.fork (leaf 39730249820) (leaf 40535769206)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 5620291) (.fork (leaf 5702319) (leaf 5784249))) (.fork (leaf 48189956681) (.fork (leaf 48995361355) (leaf 49800766029)))) (.fork (.fork (leaf 6161127) (.fork (leaf 51277341265) (leaf 6341373))) (.fork (leaf 6423303) (.fork (leaf 6505233) (leaf 6587163))))) (.fork (.fork (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 97))) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939949187)))) (.fork (.fork (leaf 1089541) (.fork (leaf 37934023614467) (leaf 37935634227203))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 90719172731011) (leaf 117273036364967636236304517)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 40134925950981) (leaf 40133852274697))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 118482109704489460334379140) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017446539126980612) (leaf 95118293049477)))) (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 81605370723237347941498886) (leaf 82209907429028706310520840))) (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 99516339658901) (leaf 99516071190661))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))) (.fork (leaf 118209782161559) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 10403078283) (leaf 18143888236557)))) (.fork (.fork (leaf 51129505521691) (.fork (leaf 124527476834463938610626700) (leaf 18144022454287))) (.fork (.fork (leaf 52229017165851) (leaf 52231030431771)) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 106113677861009) (.fork (leaf 55528894275589) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 89464347790445215167578120) (leaf 92919941079177))) (.fork (.fork (leaf 101716168335497) (leaf 101716168319113)) (.fork (leaf 128759233702948603344208010) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130303739076749))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129968307114532419996532878) (leaf 1482805)))) (.fork (.fork (leaf 64324987412517) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (.fork (leaf 105015642841255) (leaf 135802505322675)) (.fork (leaf 135802505322663) (leaf 135802505322647))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135801968320663) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 35737953542185) (leaf 106115288703129)))) (.fork (.fork (leaf 139101174472877) (.fork (leaf 134200063987519584241811612) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 54430859288579) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))) (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 40136939708425) (leaf 57730333810761)))))) (.fork (.fork (.fork (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (leaf 51132458639373) (.fork (leaf 100344827939109294114897932) (leaf 61028197556295)))) (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))) (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 122609573945487))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 140848787191137255437123730) (leaf 1761367))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426767385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 123709622509721) (leaf 136904298930329))) (.fork (leaf 1794139) (.fork (leaf 67626072694811) (leaf 138003407790235)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 141302345474265) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7181459491) (.fork (leaf 15772459235) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 15504007331) (leaf 15772442787)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 1876069) (leaf 55531981545509))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 135805726941411) (leaf 66528037642313)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 62129856946225) (leaf 138005018599635))) (.fork (leaf 138005018599603) (.fork (leaf 151125025714356761367576756) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 140204444672215))))) (.fork (.fork (.fork (leaf 136905775440087) (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414))) (.fork (leaf 66528440393785) (.fork (leaf 113643491687329514818043960) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 8255266907) (leaf 8255135803))) (.fork (.fork (leaf 141304358985951) (leaf 140204578824415)) (.fork (leaf 4243717) (leaf 4292879)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (.fork (leaf 4292895) (leaf 4276519))) (.fork (leaf 4276535) (.fork (leaf 4211015) (leaf 4260169)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4260207) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4473225) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4456857) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4473255) (leaf 4407723))) (.fork (.fork (leaf 4522419) (leaf 4456887)) (.fork (leaf 4489661) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4522431))) (.fork (leaf 4489675) (.fork (leaf 4456911) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4456919) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4440547) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4456951) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4456959) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (.fork (leaf 745483) (leaf 109960827043856)) (.fork (leaf 11678146606) (leaf 13422362643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 745491))) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 12080021539)))) (.fork (.fork (leaf 483363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 1925283) (.fork (leaf 11543273516) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 16308863020) (leaf 11677425710))) (.fork (leaf 109962840309806) (.fork (leaf 16308879406) (leaf 12080078900)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 12080341044) (leaf 16308928564))) (.fork (.fork (leaf 12214296630) (leaf 109963377180726)) (.fork (leaf 16308944950) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1990715) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 745539) (leaf 942147))) (.fork (.fork (leaf 112163608428616) (leaf 116561655005256)) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (.fork (leaf 15772336214) (leaf 16309207126)) (.fork (leaf 876635) (leaf 1990747))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩, ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.scStep1C 8 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩, ⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩, ⟨(sz.scPropC 17 4 (by decide)), ⟨(sz.scPropC 18 4 (by decide)), (sz.scPropC 19 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), extraU1⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xc960496804b43c581c5a062d868b028b4045a1c2c0c2dc0858305a082d00160fe6c1f982f9a07cd0de605e6f01e60ee6837340b98339a09cd807307b341d9a06cc1acdc1598059a1ccd06660266c3198119a00cd0fa607a6f85d301d34369a0b4c034d0ea6c1a980a9a194d04a600a6e1e4c0e4d0326869302936024c1c4d06268113061378213001343f1a0f8c178d81e306e34171a038c1d8dc1b180b1a198d04c600c6c3d181d1a068d0d460546fc0518391a0c8d02460c4682236008c1f0d078685c301c370d86058680c343a181a1b02860c868243402183c1bc1c180c1a1a0d05060106870360c0c040d0c068203000370ffa07fa85fd40fe837eb05fa01fa877d41be80bebe19f409f500fa87bd03bd42deb037a0d7a82bd405e839eb833d013d431ea08f400f587dd03dd42eea07741b75e0b7403750eba835d015d61974097500ba879d039d7033a0d3a829d404e838eb063a023a861d410e800ebf87ed03ed42f6a07b41bb505dac07683b6a0db502da0cdae09b401b50f5a83ad01ad61ab40ab5015a872d032d7812d062d4116a00b41f35079ac2e680e6a1b35059a019ae1d340d35029a864d024d601341e35071a818d068d7c1468046a1c35061a021a860d6083400350fea83f505f5703ea0dea82f5407a83bab06ea02ea8675413a803abc3da81daa06d50d6a056ac05a839aa0cd5026a0c6ae08d400d50faa83d505d5607541b5505aa80d507557e0d5405550caa8255005543cab072a032a8695414a804ab87150315408aa18540855801507e541f2a17940795e1b940b9501ca8765036560594199504ca806507a57074a034a86a541528052b0e4a064a812543128112be00941f15078a85c501c54362b058a018a874541a280a2b864502454022a1e140e15818506854142a02141c15e0c1404150c0a8205000561fe40fe50bf281f906f9705f201f2877941bc80bcb0cf204f2807943dc81dcbfc2dc80dca1ae505720172873960ce404e50c728239003970fb207b285d940ec836cb05b201b2875941ac80acbc32c812ca01650f320732819961a640a65013287190319702320c328219400c83f4b07d20bd281e943748174be03a41da506d2816906694134b00d20f5283a940d48354b82a900a94394a0ca404a5862902294014a1f240f25e172407250d9282c900c961d240d25029286490249700920f12838940c48344b05120112870941848084bf0c120412800943f881f8a17c581f106f14178a03c41dc5c1b880b8a19c504e200e2c3d881d8a06c50d620562f01620e62833140988318b0462006287d141e882e8b81d106d14168a03441d45835101514328a09440145f0f220722819143488148a0245871103114088a18440845c00883f0a0f850bc203c2c3708170a03850ec206c2f02c20cc28261403083d0b0742034286a141508050b872103214090a18840885802107c141e0a17040705fc3608160a03050e8206828141619040905008287810381703020d02828140408380b06020202860141008000bc3ff01ff217f903fc0dfc82fe603f81df906fc817e067e704fc00fc87be41df02df3037c0d7c82be405f039f3e0cf804f90c7c823e003e43ef307bc0bbc81de436f016f380de075e41af205781979825e005e43cf20e780679e1a780a79013c871e031e604781879043c801e07ee707dc0bdc81ee43770177301dc0edc836e40b703373f04dc00dc87ae41d700d721ab982ae00ae439720cb804b9c3170117200b90f9c079cc2e700e721b39059c019cf0e9c069c814e432701273009c0f1c838e40c703473828e008e438720c380439860e020e400721fd80fd9f0bec03ec86f6417b007b21dd983760176433b209d801d9c3db01db206d90d6c056cc05b039b20cd9026c0c6cf046c006c87d641eb02eb303ac0dac82d6406b03ab383560156432b2095801598796039640cb21a580a59ff012c0e2c8316408b030b20859801607e641f3217980799c3730173203990ecc06ccc0b303332099900cc0f4cf074c034c86a64153005321c99832601264313208980099c3e301e321719038c0d8cc163006321d19068c028cf86460246402321e180e19030cc3430143202190e0c060ce04181819040c800607fa60fe817e903f486fa02fa780fa077a41bd205e819e9827a007a43dd20ee816e9c0dd035d20ae901740e74c19d009d218e904740074fc3ed01ed2176903b40db482da603681d6906b4815a065a704b400b4879a41cd00cd30d340534809a438d018d3c08d030d2086900340fd4c1f502f5207a90dd405d4e03a81da906d4816a066a609a801a90f5483aa01aa7c3550155202a90e540654812a618a808a9005487ca03ca70b94039486ca4165006530e940694814a432501253c02503c520e2903140d14c145004521c2906140214e18280829001487f203f2617c807c90de482f200f27f0ee406e4817243390139201c987b203b240d921ac80ac9c059039920cc902640c64c119001921f4907a40ba4f03a40da482d2406903a920d49815206524129201481e49c1c900c921a4905240124c3890189204490c240424f801207e241f12178807890dc4c171007121d8906c402c4e1988098900c487a203a2606881a89054480a20722783220122431120888008987c203c242e1207081b09c161006121d0906840284c3210121201090f040704fc0c1034120a0901040e0483026040818090404800207fc707f80bf881fc437e017e301f80ef8837c40be033e3c13e003e21ef107780b78c0de035e20af101780e78e0cf004f10c78823c003c61f700f710bb881dc06dc7c16e006e21d7106b802b8865c6097001710f38839c019c70d380538809c438e018e302380c38821c400e03f63c1f602f6207b10dd805d8c07603b620db102d80cd8e09b001b10f5883ac01ac61ab00ab10158872c032c7f812c062c4116200b01f310798c2e600e621b3105980198e1d300d310298864c024c601301e310718818c068c7828c008c438620c3004310c18c106000621fd107e80be8e07d01bd105e880f4077460dd005d10ce8827400747c3da01da206d10d68056880b461cd00cd1026886340234700680fa883d442ea00ea30da805a880d443aa01aa3c0aa032a2095100a80f28c1ca00ca21a5105280128e1c500c51022886140214600501f9107c885e401e47e1b900b9101c88764036440b230cc804c8806443d201d2381a406a44152202901c91832401244312208900091e1f100f110b8881c406c460b1003110e888344014470c880488804443c201c2303080d088284404203823e0c1004110c088204000443fc307f00bf081f8437c017c380f8077841bc205e019e18278007843dc20ee016e1e06e01ae1057080b8073860ce004e10c708238003870fb007b085d840ec036c305b001b0875841ac00ac3f86580258402c21e600e610330c34c014c202610e300630e046018610430801807e860fa017a103d086e802e8780e8076841b4205a019a104d0c03403d420ea103500d50e0aa002a10e5083280128618a008a1005087c803c87c2e400e421b2105900190874860d2005210c908248004870f100710818843440144301100e108308408403043c104000421fc107e00be0c0f8037820bc101e00ee0e0dc005c10ce08270007061ec00ec1036086b002b07e02c01cc10660813006304118300600fa083d042e800e8386d002d0406821d400d41815006504128201401e41e0e4006410d208290009061c400c41022086100210700200fc083e042f000f030dc005c080e043b001b03e0580198104c0806007a041d0303400d4082a040500390383200120431020880008187c003c042e0207001b01e0b0003010e8083400140619000901008087800380703000d008280404003803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb6313188e1c262533dc90f618c7241ac628290f818310c15d61eeb049987ccc2c160d8b0585834e4546128298b718304c11460d1b059987faa6f93094105ce85bd414fa1e0c99e4c78ac16660c729ee4c200416c63ac90f0d82b0415663f4898e4c206c143609330f998246c3dd622309d64c2d8c16ba0c1b0599835aa79931fff05e687e9a699329890516493263fda0a5d0efe8d42261931e8914e8831227e930af306444bd2616661e2a9ba4c5fe43ff208830b684ad2612e6081b161882d8a7a931fff0b3882eb43c2a17929ca4c5b8c3e062fc115508304a7c930d8b06358bf0418092649849982baa7493081b0f0d824cc156616f3057989e22689308010f4485a043d6209b10fc482124186e093712b849e2666a20c889dc4c7fb412ba165d05b18b78412852d8986b1824f41036093305b54a6263f36160698c4c77441281218986788ba227d1308a306b14ba2615e208a29b44c31ac4d1309330bb94ea2614e20bc29544c24843ff132898fca87c0c18860aeb04f5824cc116616f304e58cd4418693f098b7187c2c19160933045982bac2e3634909184c5b8c3d260d151a84c2d8c2b72081b049987c2a621309c30609484262dc616f30ef9824cc15660aeb040d87c6c18860b630f8187a4c182524098fb88312270131f9b0bcd4a0263d121ef305058312418e208989bf8cb0043b6927f18f3c85c5277e308d506348cd443de60b330fd982e2c2da239009cf8c7a242f2a0b550624877242f252ef18f44820143ff216a90b684abc63fda16e306b182d8c2c7a1e2304028362c1716093305998f9c41a362a509bb8c5b8c3c661733049987ccc10363e71058d8d9426ae309330f19495c669a21f089cb8ccd44111129718654830d262e30d810bb8831227ce31fed05758206c18861fdd06b14a9c63fda16e310388310c3fba090306b18e1c61826081b1838c24cc123520718b7182bac3dd609330f998246c14360c130f118358a7b6308a906024b6c61b0208f1043883122736316e30f1985ccc12661f3305758206c16360c4306b18354c182522b18b7188cc4126616f3048d8cd4418260889047982bcc3e660ab30f758786c18860d5306b148cc62dc6177305758206c11120c4306b18cd441aa61df31718c304c15661f1a9318c7e543e0634309518cc4041a461ed89118c7fb4792216e29618c570c2ce134318ff6830141b160b8b049982ccc15d6081b05358310c77a30b6315e8c2974153933d18fca87c0c18860c050575824cc1b1539d1868d8304a53a31fed0b7185bcc13e61df3049987ccc15660aeb040d859ac3e3632909668c21e42b7134d1992882c0c71a316e30bb9823cc15e609330f9982acc12361eeb0f0d8b94266a31e890b34831a418912d518b7185bcc3be60933055982bac10361f1b1728c310c6ca30d6305b18788c54a30a9306094c9463fda177315f087fb415e638910559829743c360b629028c7a242dc615c90ee4830d43f2a0c130f618a582472308010430825841b0135918ff685b8c3c6617330659824cc3e660ab305758206c1636096b1948c2d8c153a3c91852e87b0c69230c430f818304a71231fed0b7185dcc11e60af3049987ccc15660c6b048d87bac3c360a9d062182d8c3e0639118f618304a52231f330b354c44611e61f330f654f84610020da10630836024c230a9106c04e846103a09b9059e822e2442308010b9982c2c4c420d809208c32143d0a1de69408c31ac153930118439879cc12660ab306358246c2bd6252095f0c2a7467c30933063548f863f2a0c129ef0c310c5bc32ee1050d4d7861166170a92f0c24cc103539e1854e857f4128531e1869c8250c16162ee18f9987baa6dc30b6d044949b8613121ee3061d87dec1a0e0a47173085b2417da1fa90fb6876d42ca608929fb0c26245ac20ab10bad8336c13360c5b0fed82c1c42c12d61860082284634125618fcd87dec3b69296184fe85e4a62c31f9b0683485862d9217a905f64b9861a0e0a47160085fb274c3099b05dd4a9861802081d0ef48771c2f2e1df7048782adc108a17e11d40822e43f3608ba9bd0c20043d120d8106248348414d209309ed0c7a24179217c90bc949686132a17a50f924a6863ec231a18f7082502434316e310208ff04128536a184c8831224d430b3305c587fe25543166b1950c7ccc163522a18b7187b8c3c061f0306a68304c16da0c930449482863fda16e30f1988c84778127218ff685b8c2de621c11190c24cc2efa1f7d11804d4863f2a1ff89290c81045441392184008d0043d1131218f9985cca424308010bd08be025c430dad04144d886173615ba9310c296412713a2185cd859ea54431fed0b71890843efa2fc114208304a48431fed0b718290c3c86177d1fe0c2f4c18252fc18ff685b8c3efa20c09de0c7fb42dc61e330b99832cc12661f33055982bac1636096b1a60487063fda16e30b79827cc3be609330f9982acc15d6166b0f8d8d30640820c1305e98a1043c8620c1858182a727e831e890fff827bc2c7e0c489da0c262416d21f690b6448d063d1222410b714b50614d217510498495063cd20c9106984a5062bb61ddb04cd87e6c108e0d071320cb00417d93a41840e879f418fa0b9c9120c5f8c3fc60c489620c7a242dc61f8904248304a50830bd304fe8250a40831dd30f818790a5f03166106c04de06166616ea93c0c56e43ff13b8184cd87f6a57030a9d06c0825ac15660cb296c0c24cc10360d6292c0c3004103a0839059e825043b8209b89740c57f415193681853e87ae24d0315fd054e4ea06148e2c011c404ca061566098a9140c30042f361ddb04a0877c415113881846d830ec1a0e20818558832c45e03098905f685fb42f520d290b644cc0613361e9a9180c2bac14853d018b3282ef41a7135018f0a82e9418693901864285fe252031f951880c7c0c140921018bfe834541af12e01861d832c44c0317d10b644e8062d9209d104a04c806132a1755052283312580330010f714d0061b020c490b9987ccc13e530018419828cc1125) (ReplayFast.packedGroup 6 0x2e358fe18c4526c6b1e89121a8d954546b16f304f9824cc3e66090b0b998bf52486b17730679824cc11661e330b858bf56127208010ff6859644c420a9d1ed2836027bab1ded04838266c16b608070423830c4454121d58efe82a727dab1fed0f5e88c526dab1e890635859ac12661f330bb9827cc6ca92cd585598d35612d60a9c926ac2acc12d538d58b71831ac2cd609330f9982bac163620411bfc8868256ab0a1906c04cd563fda16e30bbe87df42c8535558f2e82a724aab1db505bd823ec13360c5b1a728336c1561365586248cd4411e20888952ac5c2c47ca0888912ac5974107a0a9c962ac24c41a622d4106a882a44724130558ff6856f42d7a0a9c97cac200418d6096b049982acc10e60cb31ecac24c41a620d511308496563ffa0d910698879e4512a0c729f4ac254418912e958439879cc12660ab3048d857ac5a2922958600820743bd20be9045c49256126616f29c4acc48416352895859987a2a612b1f9b04434825612f63e150f51826926e2b09db06bd87a94134a1ea30bf848c563b7a0a9c9e8ac7e6c52292d159e0a8250a6a2b1f9b052349456148e0893148ac341c5589311585518224a422b173306c04f8563db6097b0bf887a924c2b0c01040e877a43fd21dc4910ac7eb46dc13c158b718774c7f8134158aec83412482b16e30bad85cec19620ab10f5c826e43ca20891042c8206445c933e58bb88360247cb08b306794f7962d920bd106584d79675020c0d1cf2c7e6c3bf529e58f3087e847dd2377106c04bb963ffa09429b72c7b8c15c60ce3042982b4c112522e594808840418252ce58b2d8321a69cb0c0104c487a6c3fb630e584a087e442d913f658eda87954112537658fd68224a4ecb0c0104c48207413060c950eda859542d921f910694825043ca61e9b0b018266c1b32175d0b9d826e254cb0acd0f0b4c9963d121e6905348312258cb08e515304d19613121e9b0bcd8266c3f36175b17004fe9610022a8906024de963fda16e30bbe87df4188533a5862685d341a193da5868c834e25b4b0d390f9982c2a4b4b0adf17924e6963c360ab305794c69615ea0b9c90d2c26e47422097d05ce4da96103a0d2d0408833d475021f9b0efd8221c181a1e0d046e82e72514b1e6d0696833d469923a809792cfd1412d208d506348cb143d4e3d249192c29f417393d258ff68cd442de61ef304f9857cc3be60933059987ccc11660ab305758206c3f660b8b0b358322c3e360d6305b188094143a22309012c20043fda16e3136285df415260c130f1187c0c40820a9d04408bb14180a16d10ba68287a438b0bed06b685b225d8b15b90ffe8287a4d8b0c430f0f8bf02558b0b6d05f64cb1610021fed0f74827a43d8e1f011df88cd44110626a10f794fd1610021fed11a2824043e02091d0f8e89c62468b1fed0b7189214670a2445178287df411fa0a1d068e8310c54720aeb0f75824cc3e6608f304448322410e23b589222c20043d121e1104888319c2c020b011ab489c6416063de115784ce1610021e890ff685b8c2efa2f050f08824442c020b011ab489c6416062af1040d824cc12363e490fca8304c17fa0aa69242c20043fda0d010440878742e3a22189782c20043d1234d104448322443f208710638827242b923569151c82c0c6ee20d81059085c843c422d890f1189fe4680a093306c58c014100934058b718206c16c60a931db44c0162dc61f0b048d856e46ff317fd060949fe67ce20c43049985bac3dd60d8b059987ccc100a0a0b11088226451f121f9840085b8c517224791dbc8e46465120c1312ac87b0c4c3208c105608836451f31f0b0635856e45f822f7986bc8310c4ef337810f454ede610021e890ff682d544612210915388e6c47e120c491754856e411521f710478836042f7216c118948e524153a0c431324831aa48f316e3126488ee41b260879166887c2c1266174b040d85c5467731f4505b148ee63d121fed0b718e464767209330b7987c2c1b160c6b054d831242b720a9d17e085e5411520aa90bfe828141826163d06694a2e67fb235391c8c8ece412663b5904fe8c8e2767316e305658206c186a0b630fca8a9426a731fed0b718364c647209330ef58206c16c61f45052e82f0a74731e2106c04a8e664b23ee8991cc7a243fda16e30b798246c76b20c49060983074115226309fecc20043d121fed1e6c8842418921771045487dc411e233d11b6c824cc3c663b5906c0830742d8234a89b6cc5b8c10363e7106b182d8c3d2628289e6cc5b8c723232890609895643d863b59106cc24cc15963e71061a85e5461913b598f4485bcc1b160c6b06248bf042f2a3db092acc2d8c10360c1b050d824cc16661f330b798326c3d9639f1061a4c96610021fed0b7187c0411022d990bbe87df43bc60c43057587bac12661f330bf5823cc1436088910c48358a5b3308010ff682a7469a20c6b05358222412660b33059082bc419e21e21040d82e2c3fd629011f444d2662dc60b63040d8306c12660b33048d8326c2f260c12938cc203c44313b19853d859ec13360b9b0fed8211c2ef63b411bf84e4663d12091b0f8d824cc15660acb0ef98bda24c3316e30f498270c69d21670910cc20043d121fed0b71887a415021e1104888319c17120a9d1a68898c418d6166b0644824cc3e660973040d82c6c16c60c1304e1859c243d31e1f1f74c20043fda16e306c0878cc6b2209330bbe87df415d60c429a74c7a2412e60d73049982ccc2de616cb17b4c31242f2a0c3493b4c7ff43d993b698bb9877ac19120c7105e14f5a6100220a106c04d5a63fda0c1d050e858743c3a091d1a2482b7c64a23591044483224435208010f4482c0415e20cf11754857245b520b63040d8306c14360933059987ccc12360c9b0f65881425b531fed0f61829746392328914148358a435308011f54c7a9c1b012ea9840082c042ee230c89d54c7a6c2f36099b0fcd8241c148e26409a54c20043d121fed0b718c94411120c89043882b0461921795045487dc411e23129052e827f44992)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e30538836042ee208890b108208413521f530621824f44d020bae9f21c20043d121fed0b7185d4c16a61e23061a82a742c2a15c30624887b414e2304386c085dc41112082104d44de0e3fda0b6306b18570c3c460a9c91c1c7fb42dc61773056582bac10360b6306b18570c2c460d53049185d4c3c461e430fd782a74169a166b04b587ccc156609f306598cd44507a0c349781c2e541a462d8117f64ec0e6f4a166f065782bac2dd6093305998af743c961615063883312420708010ff685b8c76fa09330f1985bcc12960c6b048d8cd44182625ed0b1782bdc1a5e092f15ee82c5475fa0a9d0eee85c8c1ac608a50f0d85bc419e20ab30b978360415e6087106448f84417ce0bcd1b524ebf610021e890f61827f416c63ac91a4c8306c77120c8d0ee482ccc74921dcb11c887d0416e93b7d8bb98592c15960aeb040d82d8c1ac6162318be897b4165d317d8f4485b8c18260d1b058d85c6c3e360b330f99822cc15661fb305c58352c2e660c4b0b358322c3be63351165e894f4189225bd0b178b4f42c2a0c711900830d24b7b1e891e5e830d4164a31dd0ae48245419e2092f0644856e47c223749105e4f2f6132a20bc965ec7fb42fee0af70f7b8a2f62b8630bd8b9182a72417b1e89129e831245a7a3d3d061a824942e120c7105974f4f663ba0b2e969ecaa742c2a162e929ec7fb45c9a1daf0ad7858bc2b860a9d0eee87f7416461e430fd782d34507a0c3513ae8f8446d4a17e6941ec7d142e120c8905b8826847c2228a50bf34ef761a460d6295eec7a242de6094b1726831225bbb1db5102e8977616f6330114eeca684180131dd8f4482d542c2a2fed0624824cc3ee21773040d8cee42e113cdd8662831c4189134dd84c482dec19f6099b0b2d87f6c2e0e21c497aec33341005375d988e85b8a4ebb1e891db48222419520c4891aec3004103a309d1e3687a646f91395d9e2e85b8a52bb1fdb061d828ec13361f9b062d85cec137608870f5d82ee468b93c5d86c58246c51d9345d978e8207248bb091b06094e1761236285d93248790a60bb2ced048d48176103a1db51d8c82dec3ef6099b0fcd821ec3e0e08bb045c8e844137215d905ce879143eba0bc49f4ec7a2410363a490499831c47ce92a9d8b718304c12360d1b049982ccc15960ccb062a830d2613b081d045d8221c43492f1d854c8b9b26e3b0c0106588fcb4563b15d104a04cc7612aa0bd10eda8e9b41961351d861a8358c2ea60c54948ec274c1125311d85758206c12860a9305b14d876180215e1067082502543b0aeb04a14c876148e221d9bb28b982783b169904a04b07613121e9b0bcd8266c3f360b7b17308ffb616521db497f6c5b8c1296091b0b928afb61a460c1299f6c7e6c187523ed8b4c822e27bdb0989046d830ec7bc925ed84e18d3b45dda0b6298f6c2db413a521ed85b187b145ddb0c1b05998792a4ddb0c0104c4832c4156215d105e88c39259db09330b254d3b618ca09c30f0a82b1251db0c131876c7c0c6a4120ed86008773419620ab10ee887e4412812b6d8fee82a7266db0c13155082a727adb092104984b5b63e3209c49ab6cc9941261256d8f428785a72db1fa50f918358a62db0cb10f828e9842eb52e6d9d08826e444da17789d36c23ec18b60cda9936c7c8c1059226d8bae82e7278db0c01040e85e642f820b9d1436c2074181a0d3d04864feb62ea20c4897d6cbcb4180137ad9bb88d6424f5b1e890b718206c143609330f9985bcc3e160d8b048d87b2c64ca0c490adc8d4042ea226ad860987c0c18092aad84c487a6c2f36099b0fcd8576c120e0c3b0b448f1d42fd920ad8b6e8280a7e5b085105584bcb613821dc105bc49cb62b763b2d85cd87cea565b09890f4d85e6c13361f9b0bad830ec15620c510b644c4b613121ee30bcd8eaa43f36096d061d8291c5cc237650b644f0b653ca08009616c31142e49342d8f4485b8c3dca081f0be9830d2405b09890bcd87e6c18760a47173a85b22579b16f10f9182224734a0d6296e6c200417420a6106c04e73649aa3ed494e6c576c3bb617db04cd87e6c2cb61f0704238341c3f0e2d349166c20043d121e330b79893367d2a0d809c66cf654100128cd86c887ff412f120cd8ff68fb541a722e950f21824e4569b1e5d061e82a72469b09fb0efd82fec13361f9b062d87c1c108e0d070bc38b4d25c9b1f7106ca82c924c9b0c0104c485b243fb60c3b04cd87e6c15b60a7b0bcd8250412e226149026c5bcc13e609330f998242c2cd63ed5069c4ce363da209c90b184f6361a621e91162a4d63616363c1492c6c35f46319398d8b2d8321c7481318d8600820743bd20be90b5c85cb4751b173b045d832ec451b099b0fcd8316c108e0d07173085e1c68e9308d8ff685b8c2f3a085d0b2187c0c11060c13058682e4c5d013d0d8ff685f742db1350d8439859cc126608b3048d8272c782a0c349706cc0343d11360d8f44876cc10e60acb0b18830d4179217909606c20041b0216d91c06c34cc501b0b330f054c036179209c9061a8c4441a1137f58ff6878cc2e660cb3049987ccc1566090b057582c6c12d60d391e0a82a743cba0942977ac78cc2e660cb3049987ccc15660aeb058d825ac782a39e0927ac7fb410e62e950499857f450213f7586c0834e419820d3093bacd7841a713b75840e8296c48ea165b0b3e821f4190e0b9c92bac20041b020b6118bac78cc126609b29f3ac5bcc18912e758f718eaa4442a2e609d3ac7fb42dc61743046185c9278eb1e290b644b1d62fda34759b7282fb248eb1e9b0bcd8eaa413361f9b04c38291c6dca2e6093dac7f6c133609fa95dacf6d42bce09850ef34f6d6170a1f8504c74d6d63c661733049987ccc2ee609f31cb84fad63f16094b062282c924d6b16c904b68dd92556b090b049c4cad618121f24915ac200414d61e6b04b582ccc11660ab306a58292c19660d810622833c416493b358bb98cf84486933358f4883122466b0c8911f285c2a5a6b081d0b9685fb417da36e5189ac21f42cfa0b9c9f1ac208c1739) (ReplayFast.packedGroup 6 0x336c9fddc7fb42dc6081b060d8286c12660b330f99831ac6a761e8b0fa587b2c153a09e305ca830d414ba27f09b5dc200449760d63040d8586c126608b30f1985c2c447524bb840085b8c1a4a0d230f128d4ec12661773056582224186a1e610f4983604712a0c129a9dc7fb42dc60c6b048d8fd8a6277080106338de9415d61eeb049987ccc3c660b0b111dc36043cc23d00961dcd16c56e630cb13b9880ec2eca0cae901dc7fb47bb633510b79824cc10360d630b1e88f6e1a463ce29eedc20043fda3f5b0b1e834941a463adb1a6882d64468a3ee905a085c2275b708010ff685b8c5d961ec3052e8304c45620d1b051082ccc3c1616d89fadc7fb42dc60d63040d8306c14360933059987ccc12360beb0f6587bac74b60b9504ca8304c5a560a93061e8310a74b716e3061a87a4c18262e4b111882f0a68b708010f4487fb42dc609c30ae18a6ac681626eb150d8e46c187a163d10388b54454e238d10f218358c10360c1b050d8586c7a160933059987ccc11661f59048d82a6c11d61ecb0ad98304c3f2a0c35066985854142a1f450401832242e120acd0666826c415520b610b0083122723708010ff682a7414d60b330f0582b643db20a21192c4a86e10021fed046a87b545dd63deb04998206c1ac6163d054e829ac2cd60b330f998782c13e61ed905808cd427bd708010f4485bcc2c1633510f088244416023e49066c4bbae1002226b0f4449bae10021e890ff685b8c66e60c1305ca8348c1ac6081b060d8286c12660b330f9985bcc12960cab0b5587eac18d60a9b0f45823ac3d961eeb054e830f43c7a2a7106698790c57560c3506348b1ac44d71eb10ad88331258d708010f4487ffc2f9a33510b088244414f208030ba6829b42de2082c95d5c7ffc1a8a0a150f928200c3ee216f11cd5c5d3414d929ab8633830dc6f4a0d65057587bac13d6166f049987ccc116616f304798286c1396335106b1878941a4a3f2b861a87d142e11372b864285a142faa1f550b6a8dfcc13be2e2a9695c200410361e1b049982acc2c160af31f0585b625c5708010f4487fb42dc638cb04e187b0c2d262b7318658bb2c1ac6081b060d8786c12660b330559878cc2de61f8b04a5831ac2fe60af3062282a743e4a08d90fb8836044ce60c489765c20043fda163d069282a7418d60a6b049982ccc2ee61e0b10a54e32e7b163f4b1865c35942eca162e9fa5c20043fda16e317258304c12360d1b049982ccc2ee6081b0f058358c2c7a0d2510a5c5b64144208889725c7fb41a460d63040d8306c12660b330b0587e2c12960beb062287c9419e216d9060e82f0a5f1708010f448360416c21e11068887d3410993d8b8b718d02c79160c1311458348c1ac61e1b055982bcc55160c250ba285c2255170cc505388fc2a4517370b0ff64f22e3fda0d1b19b982ccc7a161e0b06b1858f415b13f0b8ff68d82c6e173d0b06b18de0c2c7a0a6b140682b627a170801040d8786c12660ab30b0582bcc19b23e0b851082c841111360b84008348c1ac6081b10d1824cc11b21e331f544d02e2dc6164b0f25824cc16660c6b048d8306c7ce537f3840087a243d6209b10ad885c242eca1f73052b82ccc3c960cc494f9c20043d123b730f40856c4186e2f7313b9835943cae2f0319b98b10259e716e3048585c2c126608b306358246c2c363e7297b9c97b44ee5377390f689dce2eca0a569db9c7a9c70e52b738bb28309a66e71fed048d82c6c12661f33040d859ac16c628bd06b1485ce1aca16269f39cde0c18252e7385b18b78c1ac5267395718200274e70d530f118af44188522738ff685b8c15261ec315b68310a70e71fed0b71828e41aca176518f18277c7566162f0497831143f160c4b0525824cc3e6608b3040d82c6c3cd60b6306b185c8c1a463f629d59c7a2470263351159983514128a161505b18312410361e1b049982acc3f160af3052287dc42e112b338f448c34c12a632d306918c84c172a0d6304998306c3c66094b063582a6c16660ca50bf98792c16e21f71067885bc418923e9d0638827142b861e1f040087fb41b020a9d06a0877741206082906698b6243d5a0c6d047a8337c1a5a15ed04838266c140e1e8704d1828b265a715af052287e2c1496093304598206c3cd637829869c5b8c7aa60a450fc58312c12661f33040d82c6c62120b629ea9c20043d121fed0b718c84c12661e330ff98252c18d6091b06098324c13860b63060d8286c2c361e1b059987ccc11660ab306b98792c2f560c9b0f6587bac2b661fcb05798271418e20a710624836543ee235010652822243d0a16230f9185c8c512617b50fda8220416c20bf5066685e0c7a912893840087fb41b020a9d0410827f4759209a91a4c8f52418da1ead06468210c3c06261304cd8241c3bda15ed069682f34122d26138f718211c1a8e291c9909c5dcc10360b6306b185d14144a17089c09c5b8c2de609f30ef9824cc3e660ab3040d8312c3e360b6306b1829145bc709c315f64d78e625a0d6d1d544e78e710238091b8e4c78e744617d50faa85b5413be366317b182cba55c7087104148350419113ce38ff685b8c13e61df30f9982acc2cd61f1b1fb1ce44415392f638f4485b8c4bda0c13048d8346c3e360933059982acc2c960d4b0ef98331418e20c49172685eba6cc708010f4485b8c13c62f030ad7858bc79460b530f118868c6f060c6b0535859ac12d60933059987ccc156617730b258202c13e60cb30662831c414e2304306244868e3fda081b060d824cc16660c6b0f2582a742b860ac49e51c20043d121fed06b18206c18361e1b049982ccc15661e330b79831ac16d61e4b057982b14198a15c30638829c4153a0c4906c08240c2ee2093d0b108222274471e890b718ec0c420609e31781856bc2c5e23830499878cc2de61ff3063582dac153633511bc18306c14361e1b059987ccc15661e4b0f6587bac15e63e43196183314186a0c71042a8312265871e890ff682d542c2a0c491ba1887b42e1215c3055482a7412060cd29ba1c20043fda))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x291f8bfe825e42cf20b191ed082e426c3f08011d24822247d3a0a7119f24887e120e0b0704cd8316c3fb60cdb13764a07e11263fef0b3a8d7ba7fdf1ee3044985c346bdd27ef84918348c3f5d2bef84c487b8c3f5a1653198e85b226bdf0b6d0f418253273df1fed0b7188bbc1826091b058d824cc3e66081b0b358adb41ac522ef8ff685b8c12060d53054e8883c1ac528ef8fc58792c3d96336e9fb7c5b8c1b16091b060987c0c3f2a0c0499b7c7a2466a20c3504ca85e54148a0c49063885b1262df1e9905ce485be3fda16e312d28b6bc183a15c31d478a74416c6088319a88206c143609330f998246c3d961eeb06098310c3f2a24c9061a8d0c42c2a0cd118644b6be3ffe394916178358c7c9e093304d982fcc15961f2b05d587dac15d61e4306218d2bc4ed231ce9a57c20043fda16e30fff85d3410060dad050a8a8bc18260d1b058d87c6c16661f33055982cac2cd61df3054e8cd44147a391913398be2c18e20c210b844a8be3f2a1e23061a8a74466a12c2f8b718206c18360a1b1327824cc16661f330b798246c11d61ecb0f758cd4418261e43062187e542e9a0c35050a8200a639f08010ff685b8c4b4a274f06098346c1636171b059987ccc11661fb305c5859ac19160a9d0adc858f455e20821177849d3e3f2a37830f118348c14d6166b14e882ccc3e66335105c58222c723627809f27c5b8c18d6091b1f394993e3d121fed0b7187ffc10360a1b049987ccc2f661f0b06c5831ac12360a9b045587bac153a0c130f218310c3f2a1e230f6687ff419a615b91f248fe943d5216d09f47c20043d121eb10ad885b12751f16e30fff8570c16c6081b050d824cc3e66091b045587bac182620410f8187b342bfa0c429d87c2c1c621e0c5b0ee88f43e19b60cb09687c22ec781e1f9b0be88236c1961310f848382c1c13360c5b066d832c4156217d11a724c83e2fa617de9107c978418d53c0f84c485cec1176099b0fcd87a6c3fb608db17fb4ffde6aaa0c4297fbc83b42d9137f784c48211c148e1e4704cd87e6c2cb6175b0bcd858ec73ef0cb110768980263ef1ee30fe8832c42eb6099b0f438211c1a8e0ba316008224c1aaa31ec9a7bc7a242dc615e505224a3de3d121f2914b8483de3fda0af31c6882acc3fba1e1b06b14adde3fda16e30bb9823cc15e609330f9982acc18d61eeb0f0d8e9cc1ac52e77840087fb42dc6163514f98d95c2e4e08d7054f8340411021e1d0b8e8aadc11aa17d504b4831a466a216f30f79877cc12660b3305598206c3c161f1b05b18358c756e0d2306098270c2eca092e9d5bcf49413b12ab79e5b835942b5d22b7919a834e2796f16e315ab8d0dc16c6081b060d8286c2c360933059987ccc1166160b048d823ac3d961eeb0ad9828e42db2176504ca88864125e0c351a8085854142a0c1313d687c0c40820b6117ae8310a686f0a390b7185d94125e09c3186b8265465ae0d63040d8306c14360933059987ccc12961fab048d82a6c11d61ecb0f758304c186a1f0310208334c57560c42996bc5b8c1a460d2506098246c1266177305658fcaa61af16e30b6c8b4ac3c160d6305998348c73a12b578b71832142d0a16d916958782c2eca0b6306b182ccc125e0d23068d8c4226caf1fed156382d8c10360c1b050d8586c3c360933059987ccc11660ab30f1985ecc2de6160b0f8587e2c10560d2b0fd5831ac12360a9b0bf98792c2f560d6b047587b2c11561eeb0ad982bcc512e0c67061b834746f4a3351064285a145a5528979a0b8d85c622e0a45138b885cc562d2717864285a147a152b1784008a45c61963d0b10f6829c45e0a3917851083602522f3b871f234c45e10021e890f58826c42e1136178f6a8885c5dd61e5704b28295a442f0a4519a882b14530d34178ff68bb1c5e4e0c1d061e825642c7a1e3d0bac823645cce0c430f218b79c3d4e335096f3c20043d1216e30fff8e39c1b0231a705a085c242c4a1f710b78830d418920d93048a8304c100639ab06694e39e10021e890b7187ffc2c02178915b98859c18260b950669830d4142a08030566833342e9a0b6115e6829b242cf35010fe2897b25ccf1e850bea87d542daa1ea7040087a242dc61fff06c08c69c168223910b8487dc42de20c490568899cc4b4e0c130b368264c135a084319d287b324b4f16e304f18da9c19a531a78f448e9241112087112044da9e10021e890fff82d042e121f710b788312415a20a6d1339836b42e9a08430f86821325e4f1fed054e88c9c190a16850bea8b4aa464f08010b71828e45f8e3351169582d647dd20995178287d0418c20c3505a082d742e1209fd1668834943ee20c13131887c0c408216d105c68334a5f8f08010f4485b8c3c22091105808adcc2db2263104ca8bc94182635010f0a8242413893ec78efe879e25d8f08010f4487ac42b6237729563cdcac587615d718634f31e2ee60af3049982acc6a761e1b1dee4c31e1002290715a38de9462761eeb05108b692568f080110c38a61c770e3e4719a8827cc409a1f3305108798442293e4784008a91c14420b21152a834e2548f08011823824cc12163d010f308f0b41b02380d04ec4c11e10021e330b058360413b21e6111a24ee1e10021fed0b1e8ddc41ab20d6306c08586c3cc2277494c3c589c12ca0c2690c3c2004138615c316798f40414421e611e438ddc47d513c87840087a243fda16e3054e829ac2cd6096b059987ccc15661e0b058d832cc13b20c1306c08e5243f2a1e1104888d0c2520f1e59062c8256462762a0704e18570c681626ea9503c20043d12357b046a87b5412d2166906348b7ec1266090b1e80879847242161104888271c3e4e1fc71b7d85d1a5bf71f8b04a58d4ec188a0d2306b187c942c360a0913ba4dbee13121ee3048585a2c10363d01053c8e5b413420bc706d38f3241a5a39e30bad8336c13360c5b0fed8211c160e237b85f685fb41ada26b49abdc20043d121fed0b718daec2c2209110b0082e247f760d6306928348c3c4a353b049985dcc15961709061a8ad243d26) (ReplayFast.packedGroup 6 0x940b6b0c7e6c9ac3088705c39b982aac36a610f06595862ffa0978a2b0c2e742eea6f00acb0c79641b01696186008edd4e2c308e104f082502c2c31e19048c9f9861b025e6186ac82a72dcc3081d353097a0415c61e0d048685cf43dba0b9cb530cc4d410394a61840087e843cc20d80b130c20743dc616a3055182e742f860892ba30c7c5c3dce3ed4b230c2af4137a3dff3dd08787c3fda080f04ef82a7418d60a6b04b5824cc16660ab30bb98352c19666ba0bdd0c31dc3c5a0cdeb5d0c20043d121ea736d0826c42b621e57398082c92db430c770bd78337c2de265a184b48f844111179a18600820743fb217d938d0dd604173951a1840e826641b3249c105ce57a8615660cb31f0853a862cde396d041f55a86f5420800b350c308414420ca4bd50ccafc15895aa1840e822ec110e309d3fe08c5bac54308013a408b7343cb23f74b650c23d410594ca184e689b843f36179b0eed87bec3bf61689285082a22e1432a65062f5428618025581060082074128216a1262053c8617fa1792bb90c7a242dc61ee50ef28207c3fce08ef0bc785f4ca6430d912fa058c865f5a0a50a190c262414924120ae90c20742eba16dd04dc5d486186e0a571f478c174588179218ff69ef04e9022dcd06ac834e412320a9ca090c26243dc678c10b1482ca42d2a16890aed8776c13361f9b04238341c11267b8105b6857b2844316d304495f0863ffa0d912c105b086e782164f0b2f836441a2d64218b718304c7292385cac10cba543c6168219932878c2904308473b408266c17e215db05445ff0617b23680afe0c7fb42dc60b430ba18798aaf832ef50ff659f063de60b330fd95ef0610022dcd06c0878641a7173c18f4485b8c115a0cad3ba05f7063f8617c4aee0c7a6c14b6099b0b2d85cec130e7ac0a2e0c20043fda09190f0c8ae0293830c01042d832ec128208390f5c5fb061176088725605bb063b6a4ec185bd87dec13361f9b0f839ab02f5830c873e6056b06e58216e2b560c22ec95830b873e605cb062e6661010f9985c0c9a017cc1840e8e9048e020ce30f5c87cf4173964c18be1859f415c578c1b8a085a243bb61f9b0fbd96d043b6960c18f45835e281831eeb177282d3abe831ffd04a189de412f177418b278597c3ffa09433aa082632b6835d413dc05ad06103a1ee304c187de416f20a5310565f506aa020942aea0c2734f0816d4184a187a34ea832f490b7555506138615c32220515063ffe0c850f4285f3c4dda1716b8a0c26243ffe1e710f14969043dbd5e418b4b82b3411bd4e41846d876ec3ef60b3105bc878143b695a41860082074139a2aad1730825043f3616f50f7d877ec98830c0d0f06823743ee9644184be88c92888372013c405e1063dc615db0eed8a50413361f9b0f698211c44397f818ffe836445ef16f818b4482a2413124581114059e0615321f1505e25ee063ffe1edeadc0c31241b2a3500a5c0c224c5e3e0846a9c0c7e6c3ef60a471fb25f6063f5a09cd17305b6063e2a0a990ee25d60617320940aac0c7704613965819d2087ae28b0309f126405e606103a1e9b052d8266c2cb6098706438c4d419c57e8185e68ea02bd030b872440821f419c57681860082624108e0a470f238266c3f36165b0aed85e6c2c7616890544825042be24c818f3885b22e9032dcd049c5520616a2084cb240c5a442d194481867287cdaf10363010b715620616460923368052206103a088705c382e7419c61f5d047157c0613361f06b780c5bd412814f0184b4878c2ee0316a104a055c06154a1755045251c06103a3f7f1d208277415c54b018bd282c92e6031755046a8dcfac6036d0104f1948043fd95d0185fe8304ada0368013e005340616360c12ba80cec3c2fd9550193ff8790aca031e330b99824cc3e660aeb1ac68250ae2031dcd1d8782fb2c2031e330b99824cc3e660aeb058d9a802ec030bcb0be5824cc3e66091b0f759a806782a1e42a500c20841b0172019038881faa4030a9d1cf78a17418d57c018ff685b8c1826375d0499831ac6a760a9d05b18b784508168018ff68246c163609330f9982bac1036166b1de88250a4fff1fed0ffa889542fe933ff854e8240c18253dff8f3287e942b6d35ff977f8790a4bff081d0f7182bf42dfa170490ffc2a7412061e42977fc7fb42dc6170306818304c50820a9c917fc256415393cff8fcd822ec452934ff84e08294249ff081d0f718330c158608e2907fcd5fc18253f7f9d20826e25eff170d0f264ddfe3f360b8693bfc32c415623f2d06288e80246ff0c0106588fcb46311357f85fe8250a4aff0c01040e85d6c11b6099b0fcd87a6c3e0e08bb0f5c826e43d32169905ce820e41281347f8bcd822ec3d7209b90eec8f07240ff39ef0f214fefe10021e8906bc859e42c221db895dfccc743b6a2555047d8574418b63d0e92dfc241c6602221e94dfc211c3c8e099b0b2d85d6c120e163b10404eafe2e5a17de955fc5bc4194932bf8b6282b043e313cbf9f9f87fb2597f0d230fb88258c2e1217450f924c2fe3fda37831f9fc26f4157a0a9c9b9fcc45c3d2d273f86968337a767f08010f44826242dc61ee30fff836347cbe1fd1138f832c414260c93051985d6c11b60cdb06098266c3f360c5b0fed821ec3ff60c070f43822ec11f60b0715f788a543bda16450636879b42eda16c90f6485a543b6a1e95052a8368c4fde097f04b18334c2ffe0b8305ff8247c2f5a0a7f0eff87a9c3f9a1e7f0aff82c344d3e09ff06a287bfc10fe16ff06bf82bfc16fe177f0b86831fc3efe08ff067f859fc3b6217cc9f2fca17c139d2e5f8f4485b8c186a2c5f060982e5410aa0a451e6e4b17e138634ed04b1820941489285f93cf8785413863e8f0f538cdbc18ed279f8f4485b8c182639490fca8a27c4d3e0a150adc8fe943ff20c050f6c85b441a461ea9066949a7e10021e89061a831dc66a21eb104d8878042e020b610f844a27e10021e890f088244418092f1f84cd85cec4529271f8600820743dc61fd1065885d6c13361ffb04038211c503d)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81b1d249d22612661e331f08592262b6a0ab5348487bb2b11308e9047282a22911308e5303890e42a1130c6b048d8bbfa81130cc1049083602be1316f304f9877cc12661f3305598242c15d617330b3587c6c782a1e4304a187fb4409a2b4d3a405b4263d12093116a0835441892667112a08f2fc7ad16909b6588341a92130c01040e827ec17f617fb04cd8316c2cb61e9b0f8382f6c15760941054482a84c8821eb8a504d08441281720996e6832cc739a20a0a104c21cc6022093306358f2fa981309f32c0489c82a8131ee30efb8243c151e4b80ac04ca444797d68098b198797cf3e170098ff68bf042bf20c5d1f635ffc6efe20942aff8c20041b0231750bb05dfc6d7e216e2abf8c587c8fe167f1bf789cfc28fe359f104eb87fdc97e16bf1bf788dfe297e316a73ab85cfc62dc60873174a824cc2ffa245caef8c2074110e0b872f409a9842d463e3505715e7c6d3e259f18474821dad3e309d70b538587cc3e151f186be82032c3e31f5f05af975c2fde31fed0f218250c120621d4bb78c2c6c3e361f33055985ccc3be66570b578c246c1a360b1b049982ccc3e660c0b04858782c2e66166b1f6a924c2c9e308732ec899642f1e357711e0a8246c16361f1b049987ccc156608730b99877cc9ee30d3132b8824c2aee365910698824c496e23ed53b889da4296e3166b04b587ccc156609f30659995c2bae30cef0ffb82734eae30877057299382cae308010f4487a44152224ccb4b8c24c492e31e8916a083544cce23ed5151a8f5a44a820c48a738c30441b0a6ec0ab38c813418916671840087a242cd6096b0f9982acc13e60cb33138c312484e3254106c05f1c618d6166b04b5824cc3e660ab30bb9827cc196642d0ac38c34c412621e91054888b32a0e316b53038c26d45802084705238266c3f3609fb3a5855ec63bf64d60b3d8c2624469a4d610fcd830ec1a0e0bed29d8c25b41ada6310a1d8c7b8c18661fd304495b6c610023ed532c8831ac12d60931049982acc2ee60cb338d8ce8e41a1151b1a27082e72c36309890bcd8eaa43f36176d061d9ecc4fb0216c8b358c7e6c2f3654b0bd58c7734ea015ab18f018590ad5637161060052ac62dc60c351c8c88f82c56309cd2598952c4b6626cb18fcd932c63bf674b1b8288c272a96368b10600592c619460b9ca258c26b42f2578b18ffe836443d1968b18b7082f84128170b1849985daaa1631ffd06c8834c467921e8caf98c33d43cda0bed04838266c3ff6080717bf5ecc64a2a1ee2ad98c341c558a4330a598c5e6c75521f9b05b690cc6fc2226e0be98c23a476ea58e0b698c20043d120931069885a44132224ccbc98c7a245a8236a10698524c69c620d38b898d2984dc620938b098c2d9415ca1e272a0885b1adc634a31069c538c610021fed069898a84f2426de106608307419314a3184008222419120b21056083602f8632e950698570c611521ed0b618c207415323a1104dc822e4173a15d90fae9b042d06335710575520c63d36179b04cd87e6c120e0c3b2d8857f46110a08450bc29b082efa33b2d0b3d55f466a2a2c00b3e8c5a6410a20cf8bde8c3004c222081cb5e8c207413060a990bbc8280cbda20cdd0f9d8e884cf014dd18600877343fa20cb10bad87d6c13360b9b0f4d82eec2b760d0527689fb463bb20940af68c260cba420a02a768c5a6410a20b78ab68c26243dc60be50bf2876d2b5a32b1d05985ab463b765a11054a831443ef162d18fcd876ea85a308890644820043d120c7105388c5c2a9a308010f4482bc45b6178d186748785ab1a308010f4294544424277512b28975443fea17f504ba834841b017751841a8f05412361f1b049982acc10e60bcb0ef9834c42fea09910b488de82baa36951193285bcc13e609330f9982f2c15d6166b3ea05a546af220930a4a8d6b0413fa6500a8a8d940417fa16e30b9995f04c2021f33048193402aca31fed0b7182f2c2f967601049987ccc18d6091b0f7590946128615fd05fe8cffad8a316b52628c26d45802084705238266c3f3609fb3428cc274139a7051840e95b8412fa15dd04865fe463f3626e13c889f8429f230bfd25f08304aaf2308730539879cc5d2a09330f9982acc18d617cb0af5954028723432126505f646b7c22c00aec8c24cc12363c14a6c8da584469a6d611c405964610e60a730f39824cc3e660ab3063582c2c2bd620cca0c8c7fb415d6689115f05ba4616ca1f650b175da463fda0a9d34488250c3c8617fd0f4487fb42dc60a9d0481830f41272090b0585824cc3e66091b0f658304c3dca09e5061a5a24610020aeb0f75824cc3e661e330585824e41a720d5915aa5dc463bfa161918f059c4612861e430efe8bf02b62309890ee692c4617da0b6d0bb698c46fc2216c8a188c25a471997d118f44831ac2cd609330f9982b2c13e6335117b45e446469a3d1526b05a446ba021642a488c2f34142d711194888fb52a22379a10f5c584463bb20bd938d05f846643a1ee2af08c251418896e118b79827cc12661f33048585ccc2cd65410ad08c262418761fbb0b648255417a21f04a108c296c59ca0b9cae08c33c42db16c11863d879ec3c8a0bc4aa08c7fb494c24411849c88bfc100209391ed296582e02316f332f0824cc2bfa2a1cbff0c36443ffa6d40b7f0c5e142bcd4fe18fed830ec13361f9b0b9d8261cd7c15be18ee68dfdad7c308873e6052f863ce624f505598240c2bd61e42bef0c3614108a1de6b6f0c2004e9022dcd1eb682762cbc31fed0b79827cc12661f330575859ac43fd51e184b483422c3c31fad0b64507863fda0cc506ae85b12ddc309cd347053b86110608d1050255b861802081d0bcd822ec3bf6088705ce8a1b414fa1e0d0afa822f4128217c10b5c5338617aa4b60ba70c2c243baa1f08b270c3044d1c144e18afa82502f1c36a6105715638686c268e184c48a734469a4d610b4482a243f360c3b06838b98417da1e2905d485b228ec31ef504fa96d86173a177504a052d86106a3c15048d89a246e7d4361860082b843bc2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e38bc9cdc4c4121609330b799b8e2e27308010f4482c841b020cc12e18858c2dc7308010f4483224111268390499878cc9f920d0b058582ccc3e660d730539950e4189216710454823042c615439840087a24139208711d1c858c2d07308010f44821cc12e6090b27e4834e412720d33056082c84166616710fd98362467195bd9840087a24f8e24b992cec8322411120c710538907241b0239210f19822a4195209331b06567662ee60cf30499822cc3c66170b3c90507661802081d206c91b6418ea0a7528f88e794b66146d9adcc92b62f5b316e3369893e445d294ad9aa589fe44996152d9840087a2410e617730698824c41912088904e4823043c4208a91c90563662ee608f3049987ccc2de60a7336985036686b2675920ac57d6615d615eb049982acc3ce65870b3acd8d642f0a084f34cc82b342c3d4b5984668234460220930b1acd6e64a9614359a0ac85e14df320acd0b0f8edd4469a0d7d26b0919643f367c58b4acc3004103a0c75053a83032c2b30d850b67505661b0a09cebf2cc5e141b0a1ecf04c782b343ffa0d913e18519661802234d0486878342f826f00b92cc35f413f61dfb114682feaf8b30d0705238b98417da585906be8ea342d71445993908c044f2615859adcc85ce46dca09870bc38266c18b61f0705fd91e62df336999105089c8460226d31062751e66121a48190f0656e6614b6398d123a52e6618320d39115b8813412160a71049999b243c6642d0baccd07241b01559985e2898542d861fb1364482d8ad33330111ec65266614621df5298c8365c2bee1e0f0f878323c179a7a99234c9af24c7514699840494122f5330a39040082044d7921e8f042285f4cfd021f9b045d88a5411ca0d650bb282adc3dee0af7173b9cc642faa1f5522649406414420c213ef495c6416c62cbd06b155c6610361e1b049982acc12960af321f492c02e63345490ffb54c661802081d2a8c831d414ea6d19a48882114102235e4aa8cd7ba4196a0bcd348c5e46611ca5919867287ddad23341e9248cdfa04537e1f9b0bcd904663bf65e18bf0cd10443fd95e198600826243dc67ab1388085db416da08930fd685b243fb6099b0f2d85d6c15620cb111bf9fa22d833090d0f06910642f8215dd28d85106618024019055c87a8412814819860091fa410395019840085d044ae94019840e99fa4121a1e0d055c85dd4117a0b9cb3f4d9104103947e9857a91582f7d30c01040e9ef24d4c20af50b7a96d84121943e985a285c22fbd30c6b0535824cc1666321306a592c02cbd30c852024517a62e6632a135d4567a6ee224190b4f4c5e6c3f364331137083554583941e9a4189aac2fdd34a6117ea57ba6179a6ee9842282044d9623a80ab74c7a6c2f360a5b04cd87e6c2cb6098705238321c74820ae331308338ab9d30801040d8306c12660b330b058252c14161e4b2b5085abc2eca0a990f8a91da458022ddd052a825bc74ea1f25059085b628ed3084705238266c3f36173b0bcd8221c53ba6c30a1b4c2bac3dd609330f99878ccff9175698baa87e942cca1ff93cb4cfe943db159698600820741b3209992504545a63f3661698bcd905a6117608872c34579a6103a1ee3067182b8c18a6626104499a9a4c9615a69bee49cf22d4d3081d0b4e8277418720cb8b134c274c3ec60a831f1a571a618e20c88b634c26242ed20d690b64551a6180215d1048288fb4128158698f5c9ef441371486984c485e6c565a1f9b05248f7b2ff53179b045d8221ccb0279a11fbf55ea6131208db061d8e7daf7530a551a0a56ea6472244c8b5d4d3aa42dc54ba9bbe8826e2e75324ff1bbf8e202c7530ab70f3287a3afb530c0104c4829042c820b110b888239c1162175b046d8336c13361f9b062d87c1c108e0b8705838e90458e94ea98f19832cc12660ab3040d825ac16c630bf188452aa618020a8937c082a84187142a985598340c69a95ca9927f87efad95308450672876d44bba5bc8b254c7a243c660d33049982ccc12e6090b05b9824e41a722621062c859643de245c106c4859c2ce536b290ff6832cc6ee22cd4b594c7fb43c660cb3049982acc15d6081b04b58358c16c62273052e8e6c2ca5316f10592514a6d0620a42bc94c3254fb81592992d28773ad25370292f14524a62dc60c35048a82c542b7226acbf14c7f6417395e298f4487fb444223b350f99827cc3d961eeb19a882224191208f12a68831243c660cb30ae4824cc15660c350485825ac12720d390b2c877e47fed48298f5087832e05345c90f6a859a4fa223634bfe4c5bcc11e60b0b27e4ccd44e26177c98bb283594165e45490bd75ef262e5a5560ade4c3394dd816bc98408833944b1973c99d9a8a8d44f1163c98bef99724139d7dc98635859ac12661f330bb9827cc4f1165c98be98bc928b9308010f448ecd411120c89047882b0410e25670a0e4c20043d120b210bb8824e418922495048559b2610021fed0bb9833cc126608b30f19831ac2e160d81069c824e42c325e60a664c26243dc60b2d11bd59326c5a20b78a264c5b8c86927c7105b18de0c13860c131f2782c6c3e3609330f9982acc2ee617330ef990b428e931fed044e8327412ce09372fe090d2416ed6349aaa082d8a8693081b0f0d8fa7412660ab30634878cc15e6361ea2a4c5b8c66e62e730f4485b8c10360c1b050d8786c12660b330f9982acc2de61f8b04a58326c3d960af319a89512418260b950691830d42c2a0c490fb885c24e8935e110f92551263d1209c30f0a82ff42f2609ad2dc0521262ff6165b055d5412618027389040e501266f5a34d110b78270c3c2a0b63040d8306c14360933059987ccc2de628eeb9c4c2fa458c95389860885b1ac71309890f71830ec1a0e3b41055685ab43dd955898fe88c5b2cb131fed0b718206c143609330f99831ac12361eeb21288790afd13164d0b288570418194e89860082074121a47610f0651a263c061f04bd44c2bcce2615a89980889c84e41249711ab654a264142301113908f844da115c89865082502d913) (ReplayFast.packedGroup 6 0x1e330b998d6d412661f330fb885dcc13e65c6911a05dc5619ca17650bdf85abc2fa60b6323a49d224103573158400968542d0a1e850bea87f543eaa1fe7067385b9c1a2e1f1706b2833942eca17e70b4b82f9cbd4a45e9173b96ea4899250190610828842e125719046282d8ab42b67e5290a85b9c159a0876a90addf94b82a0ce7056687b5ab82b4c150ff390792982b09690566940547c2217330f9982c6c11de6c650b2f93992a02b165f047797f942fa66fe4aff2d3f94dfcb0ce52f2053f96ce526564bbf2c7c5c159a0d5eb3f2c7fb42dc64de50bbe87df4186e1f1704bb8290cff4a096905758d5c4de494de5b8f28355c3fce1db704b49a79419ca6924b4f2c2b2ce9124324b8f2d5194d5ca16e720f2c345cf5ca0ce50b4b835942eca17e705f3915242c2d7ae58be9833942d2d6ae5a672829dcc5ca17d32c8c58b96b232176504db98d24cb120876a672c25a4a4ca59652eb28783c2e3e74652c949b084139a61b1060083594a962086f15e687f7c3cda5f3105f6820c4120e0d0704a08266c3f3616990f83822ec3bf64018aeb2d4b64f54a09330f199e594cacb44c92ed28c32af2cb0ce5046f565967c221e330659824cc15660aeb040d825ac128656652732d9ca419ca4f84ab32c7fb41aca0ce50b2f821bc3e7e15fd185e8358aa4cb17d32e328f844712a6c64ae32dd194cd496c658be98f054e8cb0ce50f9f5519610021e890f58826c410920ce70f4b9338412d24425224050196139a5124bfd2c7fb42dc6177d0fbe87c5c12ee1e8522948f842f74b1e890b71830d41b2a0b9506248304c135a4f20bed2d9a8410015da5840087a24bd4a0c890444833c43ee20d810438831242de60933040d8358c16c6172311ed57a9615e60ab30f0d8358cb30a0b62b352cf05460e252d8bd52c5b8ca2a24ca50499821cc15d66d3104a1877cce0220bfd1718532962de6091b3d6c552961966610124a890aa2f14b32650b79827cc3be609330f9982acc15d6166b0f8d8d7fade4b1eeb0af587ccc156608f30f399e492f64b50890f2156c96130e178704cd8316c3e0e0cbb2c3450c9615961ecb04e5824cc3e6608b30f19823cc2ce67925844493894191169258f4485b8c13ca342ca892c303c15de0adf3d125f8963f365e25844382e1cf1c14e258400834c4126208c11d1c5189610a67b30bd12c20043d1258250f58826c419ae0c37049b8339c3d2e4ce10f42825a4884a48c50f9b510963cca4c790b84560968c8a15d50eea82f54a38a0c76b012c200410ee0acd21e285e141b0a65c50b5b87adca6420d913e1087ff41aa215f917bc85d047ad143c5b6e29f7163f36179b2e225b7163ef60d0717309e71417d965c58bc29be64fcb179c584c487b8c866226e10f698ffb2a38b1e650bd2943143bbe0c01040e9eb1418ea0a75042f9c964a3e17ac584c49a314918a1dbf06b7993143f361f7b173094014fcb20a2f1370829547fd964c58bcd952c4996250053f2c5a3162d2e48c5adcc952c4de8950c584d085824fa8a0a1732c285a5ade8b57b111a6835f4121a1e0d0fcd8341c148e2e6105f68db94130e099b0f8392062fa8b3e110f19834cc12660b33057587aac6f4a714537c28217ce4b26958b8a2c7fb42dc617430fa182e7c2f7e0d7d11a699ec43c1a6ca1061f519163bbe7c44bd22c206c2c361e1b0499822cc15661e330b859ea22f88b09df362257116a9624cb0b622d511418ed4c458b359f862e88b3265369855116f30a09a10f0b87a147c2217330f9982c6c782a672937c29a564bf0b45850efd5be16cb0a4f85846f97904a2a15785b83c87e6c3bf6088729c295b84cfd21775048654e161802179b045d877ec110e705104a099fa4905216b8b2c2d5ec48b0b1f9b383c5e6164ada6984acc2c5c8c798d69858400921e48a0a0a010f0b825a48d0a17deaf42c7a2418920c9112a0858c4119a1ed0a342c20043d1217d31792931e489920c89044482b04118208712182824cc2de61f0b0635831243b7208a90b18831cc14e616730f3982ccc3e6608b3055987a2c3e960beb050d8272c2bd60b6306b18a3dc44e617151f638ea22860b1e89043994b642c6208cd045487b44cf820c48a282c2004cc0a0a17042f825a42fa62f253394931e489920d810644822242ee20cf13f7c598163c2e09693102928142fa67204a502dc014800972059e0a9f5e4123562058400831ac2cd6096b3ee4824cc3e660ab3043985dcc13e60cb30444997e41b017005979294016bc824459046f5001610026d7931bc83604b3f217730479931e412661f3305178246c3dd60d8534f496cc43f361dfb044397904ffe2174f2a5888d72cbf31e890bb8950e4189159f986448222415e2177106789b3e489927ef9ab7c824cc10e609732a1c859c2adf31e890b7185bcc11960c490ae4950e414e616730f99822cc143609cb1a8e5b3e63d120a2f051f835bc1b0a0a552ebc824cc2de61f0b2168831243b721eaf0f64827242b9254391a6e831cc3b6a0b330f8a87a2c2e9e0979053c877f4501163798f1999ca4faf309332ebcd7904a5b16d79840090da4d2f25a7906c0878cc12666fb9296c5a5e62ee61f730479833cccd920933059987ccc11666fb90f198582c14160a730b85924c2b4f308010f448322411121e21059090724127209c924dc82c2a98f317730579883dc12660ab30f0d82d8c56ee353aa43cd7ee43c2d707984c4830ec1a0e4b10a03cdecc42eda61e0afdcc25a483b16fb9846682b34b7b251b934948ecd4b4d208892edc888443e660a73325482004a8727598aedcc20043d120ac10460821c41a72204d062482c2c115249b98f99829cc2c6151b9840087a243fda16e33a9c85dcc3ee608f30679824cc16661f330459878cc2f66160b0635833ac17660a0b0475829cc3d96170b2a08834e412727139339c8280419823da5050c827642c620c3d0f688310c2d52080306c9830d2ce7308010ff685b8ccd920d81064c8356412421e5d0b188310c2f220c8304698b832ea7379390b9987ccc13e6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f304f9877cc12661f33055982bac2cd61f1b1e5f9ffc29c5b1fed0bce831741af1662d8600824343c1a0bc13b805a8b6180217fb24848596c3b820abb04dc5f0b6d4aa0c34ae16c20045a8209311fa08354484e1642db9ea9af545b99782da8168317ab05b1dd305e982f54106a4e54a816dcb3460aa0c6b0b35825ac12661f330559821cc13e60cb310909d112b79b16e3046a82e54a8920c12a9e6c246c16367595049987ccc119e090b0b99859ac5fa965cd861d8341c148e4cc8ace6c3004121a17c104dc5c736145216c8a8e6c3004121a1e0d0ae097222bd9b1fd10ae6832c29d9b1f2d063b5db3613121ee30fff82ab42d5a1e3f058b82f3413d972cda46a94544424162cd9c6a99c42859b6ccd0ff65f3363ffa59e904a15b3363c6661011bfa824cc187a2ab4a266c34242d8a1f710b0a88d02919b418d3ba692d342f7d60cd8575857ac12660ab30b79879ccd041774da3a692d343b7d674d85e69cd328e9b6b4d3ca692d34103d6b4d8f9f92d362c66534cb9a6c3394ddd1534d84e693532c69b515116e692352fa9b25612ef8575361a7265f5049c53536e0f261b10fcd877ec110e7be8bca6db144e71a5e4d04e69f934196a0ce5248c85a5afc9b6ee93462579363d0a0acd28a899234b71a62b106c285e14c09a1f37062b87e5c1afa30111c6a83644ce220aeb0499820aca09a4f01046882c34139a7fe111a6879d41219504db77087a5ac09b1e89246a8c9947c2209cd30d885f7cb1c260250b5b97e543d6d5b8d86729e4643e6e700cb9c6c237c3dae0ce53158822141b0a08450bc287b3c2c2e0c4f2cc682d34cb09598dacaa8828460223e1121885463619ca0d6506b7506362f46668d044282734e9194e8d8b5a8b0046a2a5aa0b346c2734951a750d04729bba4e1414a8d862f93234a91a750d04729bba4c0e25a5521c853236bfa2748da4449d432a91b6e0d224659236f6aa16e2a246dd43411ca488937748575c1b0a178504ef945443c2e575521868c9942de609f30ef989c8412661f3305598263c15d6166b0f8d9ffc2861b08010f448273c149e27212a2a5d4361312510d0fcd830ec1a0e0a47160082fb4a7627ba0a886c5e6c3bf6088733f493a24f7416e0d8ff685b8c17c609370b0e8578cbf82780d040d8286c12661f330f1985bcc3dd6094322068cd44c81a6bf5064b590367c227194a206d222416ed780dafe08286c2f0a1f3320605c0367c2248d4a806c7a242dc60b550bca87e54189244b106095dfd6a22209b8abfac22ec110e309d33f494442b7eb2dcd3a225afd63ffa0b4f0fc296f84fd022c010fcd986c482316df584a1881042bfa0bfd3210597d6100261610ff65e7d6136a7d90acfadd204952a0d38a4fad34d42ba60d35045a85ad4136a2c010b19820cc14663b1904238311c148e1e4704cd82e6c3f36165b0aed85cec13f61687059d85e6c110e163b293a82d34f4ea1e85287a9a564452a4994a87ac3004103a09a12eba952c43bd21fe906cb857dc3c1e1f0f064787a3ce6ea0c1131d45cdd6c6ea0c11055b58dd612d25599226482bdabaeb0c01040e831d414ea0cd705b785c7c3d3e0b9f0f4e8217cdb2a080d0fdb87ce43cca0969263c9132419120d2f0fd88288c2f897a75ba5a982d4e4ea29dd0f0b5c9d6b7c21e16a93ac7fb42dc653b505a185d0c17c617e30ff1824dc191e0b9f0b0e8578c2f7e1663040d824cc3c6616f337da97ba4192d6fb58f428c994e32a09a11f0882ddccfd216892c3487ae44b024aa8a9dac575c876963b584b491092876b0adf0ff685b8ce56a177d0fbe8204c3e1e1e9f0edf8210c15d61eeb049987ccc3c6616f3050d92ad43d0a32652d5a825dc86c2482137c093a82b56b1e651f089bc92956b5ee90f8b5cad6c96a0c850f429d2d4996a09e7040888a52996b54b12f9a5d2d6180268b5040e592d61802081d239a942d4d16b0c75053a9b464142d50b5bf9a982d613ce08112a045fcd6a9624c50af9ad81c4de6b0bcd184e99fa43d727bd10ef351cd615de4335246a94cd4123e1ff72a5854cd62c3e5409262850cd613425409262882734d2b14d35a4cc90a5410121ddf2dca920d497aa0d970afb8783c3e1e09e70f429a0d413421ff72c68945445b9a08e504e6968d2f46b0a5105bc568d610021e8912c687a3c2fa6583506c285e1419ee08f7180889c843ffa0d91193290d54128558359e7f9b712d06b48d50ffb520d61802081d063a829d419ae0b6f0b8f87a7c142e1e850b0f92354134209cd2fc283032d7ab54a50ff652f56139a7154b9eadeb54a2aa78a5040087fb496b2093105a887d44cce276d5049982bac3c862eff06818346c3e360a9d059982acc92a21fb30ef99a352edab08010f1985ecc2de668d4bd6ac200417a608351e0a96b0496b2091b068d87c6c12660b330559821cc3f661df3049882d443ea268d5af428360291ab51512baa820d4782a091b0f8d824cc156608730ef99b4c2aeab16e33d528c994f6ab16f30ef99c04412660ab3057587c6c41fd43558f1885bac10421751059997fc480aa0c48b2aac2884bfe1455586058592c5ad95955bcf88237ad2ab08730f18525563ffa1e78b8aadb954f4a951558439879cc12660ab30af59ec92dcab61b121b0539562dc664f12d448304cf1e26af0bd2ac2394af095a558bc29dc82d4ab0acb04e5824cc11660c6b04f599c42f8ab1ffd06c89f08412f215f90521551563ffa0d913e108250c104217510b758360418920b33202ac5d04122a60c0afcadf084122a3faca7cac57e41b0217413fc059e5680f20988a3cadea94a2a22dccadcac2d34e0f21f9b0bcd877ec110e5d94a1cac31d414ea51f0aecad3654db2b0c1134ac53656181e6994bacac246c163609330f998242c2e664c44b4cacd874932b67e923cc5c65610360c1b050d824cc16661f330f1985bcc11d60a730f759b4c4b0e26294ad4ac220c2f2a0c04a54ac20041a624089049858a5610060942a14ac7fb42dc6406506d2832d4e62a0b430bf187f8c126e0c973b8a82dda912b) (ReplayFast.packedGroup 6 0x1f9b377e5b80e1802081d1f089f9f4cafa4c032001831d414ea085f06978213c2e5a0d7d054c826e49092160ca601c20743dc60cfd0b7e82efc155e0d4f06be82a643e2a09b9139685de280070c0104c482074dbfa1de90bf485e0415ee08f7114a87c543e760b9b04ad856ec2cf60b79130a828a414a16dfd8f71903f4e3fa16330419828cc117e0c1f06b793af4112571fdbb7e85cb4c3fb7ec1276087e6cada26efd868382734b93976fd84c487b8c117e1eaf060f835bc2e9e7e9d0f8a82a6452ba1f9b286e85aec3b761f7b05dc876d488ba17790b2a87e4c2d9250050514832f4975217c4a07ec56d43e6a677d045f87abc183e757d0ba759df613121ee30b969fb043f361dbb0543935f43fca08150b09878bcd7a21f8ea6bec2734c711757d94ae8ed02aafb0d7d343e595f61802098905d885ec4116e1657042b835f415324ba936c05f9f65f2a3d8d240e99a74beb2509d0439831cc197a0933059987acc2de61ff306c58246c2fe617ab064d996f42b6a1f350fb482da4139a09d7343ec577c18020cef27de9aef4121e178104208993415ed4fbd86008207418ea0a750f8f828344f6a3b40b5dedcef43cbe3b40b9dec7f6c1876099b0fcd827ec130e08872ade9bd741add55bd8b969b982cb7b553d05ef8577c2d4e0cef0f2f9daf42c662c01042f87a3c116e0d6f275ed0674148d76bd840087a243fda1fff2a5e831243d224e2d17e09b5742c8617dd0bfe828141aa20d8104388b882a97b08010ff685b8c2e521751219e8304c2ffa164317e08273418ba1f9d2716859e42f260a910b7c87ab41b021fc10bb8826a43e420c6d047a8f752867b1fed0f818a4042c8617dd0bce82a72aa7b1fff04af594f6172a0d950609831243d226560a49ecf844b859713d84c48573415625a3d04948d192bc7b73d535ea8f8429c7b769d06c4827249d3a76d4a31ec2b3412d2761cad1ec300413120cb1055885f443ba230e4a11ec2b34c6997c3db01e930f2b87b165b064399fa2987b1e2d3d22931e4ce520b6306b19c4c412460b230485824cc6a75603d99a8878b42de60933040d82d8c1ac6092305918f38a8fbb1e2d1f0899684fb9254391b6a5cf7681ba0d80a9eecb8d415c563dd840087a2414e20c7106c0831243cb22e4d05a2858e28bbb1f833c8e5e776197a619caceec35f4183d69dd8466990b293bb5ea104b55c77613da15b50f7658776bdba0906a0eec30443d2d7edd860882edabdbb099b0f4d952c29dbb309533f45db76103a1dfb04438c274cfd21e9918d28783295bb68dd061d5cb763e5a7cdd04b4831da85bb0acd04eb5f3762c5a1f2d263c99ca43d4e0c773bae8200289bb09cd1af1952c4ea1968dd8fcd96a8291bb0a470fcd9bd72a1bb1ee329c09bd7281bb1e8906c482544d7396f5d8bcd952c4afe9775db2d0834b47c220cdf057891a141b016b5db0b487e6c11b65ecca9aec2344110660cd0b215f5762f3629dd25765b5763fda0a9d0fde9c2c418d5655db30e992728abb0c0104c482ec42d120996a4aec78cc1a661733049982ccc3e6617730b258352c13e632b52266599762dc60c13048d85c6ca79a75950499822cc15f2162f05c782ebc2d160c8b060c87ff47f7d645d8fc2833e288bb1785054c87c54c992309ca42ec3664fc521eb8a82ec2b34c91a6feca02ed063493e97f9d9d5485db440596f9d8fcd98e24e0f1779d8400836042f2209210b185ee762c320a193f305ae762f221630a5cec7c1c110e0c8704cd87e6c2cb6175b061d8296c4dd9759db35898e22ab3b0ce92f74596762de2326ca2cecd78ccb9a6ab10fcd877ec110e6a61274458676919a49f4a0cec7e6cfd3b179b2bfa57a76100209211e8653a763c4251e0bb4ec2004a53a1e88b34ed7d64ffe267f104989dbc41a614a9d8b9d832e2e53b3b810b9d54a7618921791045482304a3c15c9d84c487b8cc7126dc5055685fb2c93b481d284e8f8443c660933043982bacfd59509d8ff6920743ffa0d912fac8590c1a620bdd0439831cc153a09330599831749c5a1f0b04158246c3c5625951846876e2da3b1fed0ffe83644fd5a6cecb28ed9874797e761cbc8ec335413aa0bd51e0a8d43416361f1b0f9982acc2e661df31f0893dc2ec3b51511f089ea92cc3b0c6b0b35825ac12661f330559821cc13e60cb3340e5087619aa09d505ea8f0546a1a0b1b0f8d87ccc156617330ef99a0767c226d30a40ec5a2c3d1609330599878cc18e63e112c385bfb63ffa0d913ef691fb4177a4794a3f6d07b412660c6b048d8f2fc5d2a44ed20569dab4f8597ded840082b542cca41ed0499878cc3e160c6b048d8f2fcf5b253213e10820849f2a1db8a0f6c21ccd2da44ecaf76c30042bb60bdb04cd8316c3d360cbb05fd87ae4b39a7ed0a576cd1fc180172ed8f4d8296c1336165b0b9d8321cca596ced8edc8590c92aa0bdd062e87ef289db08010f18834c410425ff10ba087d0496da09330b45858ac15d649553c588590c3b721f8d054582c3415660a2aa5b6c7c2c10561db924aa87a2c13160b33055985bac125616433c5887e341619796d8ffe83644d2db0801043985a2c15d63d8d0f188590c1aa215f92ff885d0492a9566d8f4485b8c98da7dad058685e543f2a0c4906098264417fa09ad04c6571b6139a6c6db03890f1298db080104688220c3c62093104c885a44bfe20a210b109aeb412660acb05758590c111a0bfd2a4092ac42e560b55055985e2c9dc16bad8f4485bcc3e160d8b0624856e4b5297dad840087a24186a71ad0ba8823441aa20c490586836043f921f4132405c6b610021e311c8085a44caa97ead8ffe836442c8670090f185dab63d1216e305aa85e543f2a0c49060987a442ffa4cad0f1887be417f2097913bc8590a995b0c730f3982ccc15661e8b0af59958413f21642a456c7ff41b22164327168bf02815b1e890b7183454122a0c13062487c0c2ea21e310fdc831e47ede26490b215ccb62dc60a15061a87e54132a0c131a7b85ff4138639f10b62594b6103a7fc118b7826e2b25b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f87046d876ec1a0e0a8704cd82e6c18b6165b0f6d87c1c2db6167b0b7d832ec17f617db209985b1c11d20c110b4482a2417da090d0f06835c4185a1ff123a185cd43eea15dd0b5c85a9417894133840e968cc3d6a5cd30486878343d7209b9045e9e8ce2bba0b9cad19cb984a4661f47040885cc2a46709690b5387b8c15be661d210e918f4f6620a530b29920cca13a17c70bc29ad029067081d04d08f844121a1e330b9987dd412661f330aee821cc2d16176b05758222c11f26d1d0be35cf4e15be0cb31ce69454287a76ed3055a9f894c7116dd384f99c444dc2175d38635829ac2cd6096b049982ccc3e660ab30bb98242c1b560d4b04f9832ccf5a56ed3a9a683394c6b176d3ac3185a9aada708e9067485b9a8da708452c295eb4e3ffe0adf3e3898f741a1216f1049658b4e12d20d6138a95f34e76825852ae69c269c3dc61fff2469858cc18661fd30af78224cd1a766b105235234ef70216ef30695434eeb3a6358b069d7d4c81a73b413fa9d9ac418755f5384e698d62dea70c110f3b53d4eb4a669dd382955d4e2f363515392951d4e2c764fe10b2d8791c87614b538aed82f6c13360c5b0f4d87c1c197667e93bfa5354e2bb60bdb04cd8316c3d361f0705fd99fa4a3994953a1d895ec2e2a70adf32789a5c494254153840087a2415be0c7105389cf741891565385729f4c2cca70adf0f0a8270c66dd5a53856f9214ad4a70adf24ae92252e4a7081d0f7187a6c14b6798104cd8596c2d460aa304c38321c173a64c104495614e123e0c0f31585214e159a6162b829c20043d121fed056f8335413aa1f831e0a8d43412360d1b058d824cc16661f330ed985dcc12161fb30b99859ac12720d3930c99c4e4a3c20ac106c0824841ab21631054e827242c32779cb0c9c20043d121eb104d894782dd2708090bd28219487c556938ff685b8c15be0969210e998748c7a649d27899a78c7c221e33069985ccc12660b330f9982b2c2c560aeb044d82e2c13e6088b061582c6cebc615b917e09378cdab94f138ff682b7c10e60c730b39879cc12660b33045982acc2de61f0b04158246c3c560c9b04e5857ac2b7275e317e09b5742c8617dd05fe8e572e2270adf35515444e15be0cd504ea8f0546a1a0d1b0b8d878c4166608b306c882e2c191615b938d65284e3d120adf30b183584c9e20d3104989e3c4d5e23c152ff18fb5418d6166b049987ccc3b66177304f99da744a8209c936d857f8e10021e89056f97c24859a59f504858342c2e1609330599822cc17660cf3271e50f8e15be0af921a182684f9454de38bee97b8aebc71fed056f85e743f3a308d2806830d2d3c70adf0698824c45a82169104c88354472415ee398769a442ddc71e890b7182b7cca7a0c34b371c2b7ca512420926049b42493ba3cbeb971dbfb43d120adf055e826f4797e0c6b0535859ac12d60933059987ccc15660acb0b158226c3c160b8b0445830ac16360cb30adc959b42eaa0ad53ab48298ce35a394906c185d442f2609ad062450d8eab3a2410beb1d5674192d5d638efd8221c8f314d6386008207418ea0a75050b924446bc95963856f87a14159a0969328e5458e18e24554b0b1d08f47daa0c6b0b35825ac12661f330559821cc13e60cb32dfa5698e13e63264b531d3904c8ba1f9b0add822ec173608b90fad85dec166209050eda5518e3be6648d055987c6c782958638f42940b2d0c71e850b669e0b2e0c71fd12bd15418eb7461ed0b031c5e9410ca162ebfd1c219485a15fa3b29485bdadf471e8906988b504666957a38ee6832c2cf471e992e9085de2f747502d0faf56e8e3c420d08b5d1d7f0410363571320654e8e131275a30eda943742caa16c90fd69568aeb470811389e5568e179a08110ef6832c41562164d062887e44b47a1dd10f4d8296c4eca099b0b2d8308c15f609fb064387dd4cfd20a0cb551c36443ffa535cb951d95748c7952a3b1da8f2fc6d121708be51c7b8c3ffe70a30b19830cc3fa608370587857bc3c7e0a6f246e8224ae14709890f7187ffc944608370587857bc3c7e0a6f045791e0cdeba54b105f087e6c3d360d5b061d85aec3b761f7b052382d1c13360bb9053d9f88c146a1f15044a83254129e16c9044990a0c11da5f82bf11c26243ffe095f231e99874a13a094f054c82de4d5060c2905285288e98461657057b87cbc3c5e162f0b9695ba4a9614c238f719b70c3dee09570637826bc2e5a54b106be85b843d360d9b0bcd8296cf302099b05cd87e6c2cb6173b05bd8261c16760c3b05238321c15c63b412f3487f0c84421db4b6e1c3004103a1ee30b969db0c3bd20be90efb8243c1afa0cb90b9d832ec13360c5b042385e1ca7ba0ce2bb61d77c43f360d5b0b5d876ec1a0e0be10b709330c5f2a669d284e8273419de09d72e4e5330e13121ee3346182f94102a094933a187e3ad187098905dc9030c1a9257430f275030e180209892b74825042c9208572ba1c7c54ce870a993d1a51d0e103a09870bc38266c18b61f07065d92174137143438ff685b8c3dc61fff2e4182afc106e0b0f0af78327c3c7e09bf0537822bcff520d7d0fcd8356c18761e3b0b5d876ec3ef60a4705a382ee487627d8304a792074850662cd23c19a10c11260953060985ff42c860bdd36ae938b41b22095eb421c5b8c3ffe0c93060987c0c2c861ffd04af57e0e2dc6095305518304c13a617fd2d5851e0e12360b1b0f8d824cc3e660ab3043985ccc3be6493cbec1c2624103a1ee30f8a82a6416f209b90b9d87cec1976099b05cd8316c3e0e167b0bc39aa0c126a0c290574836a4f50608930551989a2f5070c011a7f9e4a2d5070989286e876d4f252165538e650a0e15d674892fac5720edc061e3306598828412660ab3065e85a2c15d6096b3041995f4915a09d6b041c577c8a066b03045f87a3c183e0d6f3f4e87e6c18763b411d5f971b2d60716330b969f40c3bee22952f01822eafa0761fd0f9a87da416d240fd245682734aaf9450386008207418ea0a750fb78217c2c66172d0b06877ecbc07) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59630fcd9fa74175d4f9bbef094e6cab3a58530ef38574c5802619d0523832f4a2d1539b8672835942fbe17d3202e9852c197a7a1b0bf35566e110a0a850f4287f54fd36619d065e9852c3bce15e727469992afd370ab506748ed0486c64add0af355a6e1b0a0bceb34dd52c43d36179b04cd87e6c120e0a4704e69526cb9362c01383c5726e13121ee3055685ab4e3b9549b8ada98e22c9370adf056690874cc3a5963231e8307cb3ba1633067297704fd825b250fcd82b8c1ab61dbb0fdd82a1ccee6451b0fc787ff41b224283284e8590c7c221e030f1987c1412661e5134aa5146e3ef217790b4c82942d237163336545246e15be5bcd25e55446e3e4a5c110b925046e10220bcd04229c774120e0d0704cd87e6c3d366a4abd0dc7a2415be6f2b0b1685f7c177a3cbf055e826f418c608630635829ac2cd61e6b04b5824cc16661f33045982acc2d661db3043985dcc1816168b05658572c11361fb30f0582e2c1a96169b04f98222c16360a4b06598cd44bed61db925759bbac19e21f711e8683124fdd67ba50aef8585c19d20bdf0b0f9852afdd70b550b0a8b0b2ddd70801357582d543e4a0ca52f0885b6414420d08b575c2b7c80554aeb8f4482b7cb2c63e1138759478491d60c3537718365482a60c49062282724ae025e9d0b18523ae16aa7f6ab875c200415be0cf10fb89a352fed7744928f057dae10021e89056f82654f2d60c353d55831142e4a25a105ac878243ee20c0906c083124122a0bc9042285c643d820d752cb19bf82f2d708010f44820742dc61ee30fff82b7c797e09bd0f168218c18d60a6b0b35879ac12d60933059987ccc11660ab30b598302c159615cb0b1582e2c1a96086b0b4d827cc11160b1b0525832cc186a0c153d55831142e4a25a105ac878243ee20c0906c083124122a0b1505e487f249252171906098e5243d820cd30f3a835d414da0b8d0bc69658c131a74ab0f7e833a4ad5616fd06a782abc179a0811054c824342ef236210afd55aae17be081126b19852af5571e890b7182b7c6a021615050a8304c72920c490adc8334c3d520c04ba55c245c112e0a97050b91374156a3b410fed830ec13361f9b04fd85e6ca9626850b795c20043d120adf0bef8f2fc137a0c6b0535859ac3cd6096b049982ccc3e6608b3055985dcc17e60acb0ef58206c11360d4b04f982c6c14960cb319a8908ac19e21f7106c0831248c560c3525e582c54fd95462b8b7182b7c16aa0b950492899cc1826169304b1508ae10021e89056f822242e120b4106c082884cf960b5506ca8312418e20c452b8087e8c80577ba5062f5ff2e103a1ee3057e85bf4105e5589044b59f2e979622b4a3e5c20043c6639171f5a5af2e10226b5ca5e5c7a242dc60adf1e5f831ac14d6166b049982ccc3e66177305658206c1a9609f3058d830d46a02161506098b2fc18917ecb8b7182b7c18260bc306918258aad9716f10f91896828d970989040e835bca31a6f5d0fcd8236c18761f7b068382a1c148e0947065882ac4580253a339a5831441a521f910ef68b43caf52164d0f4d8296c1336165b049d827ec190e67e904dc939cc14196b4bbed28f434557d734b84c485b242caa75a30eda5f52ea96267e936a5c2734d4954d4bb0d89c1e43f361dfb044392652f2971fed056f97d64a1621643042e8bf02c2970bcd042282044ab3a724b06d29e772ec9761b12b25c7e6cbac5664b84e69c1e43f36179b3525c3004b716081cb925c3004af16081cb125c2b7c2ba60cd504ea82f54106a3c151a868246c16361f1b049987ccc15661db30bb98242c2d160aeb0b99859ac3be6538b0bef55e2e10223a810fcd85e6cb71708bb0efd8221cd831738ba90598e2aa71715df21c558e2e7c224c8aa1c5c2f7cdb157d8b9f6a9fba4ad156d8bb08594c2cd5164a613f7495044ba9a0d39049c9ba449616468b2b458aed4142e17e705f39f34c67da5df0ab45c2b7c9ea6582ca345c33a47b6a5852ad45c33948be56a8bbf8582734e0f21f9b0efd83004103a0ce521ca92312991708010f4482b7cbc7a421d3c8e834c41262769d3b398362413925062a045c3394a2e57f0b860082074156a3b410fed8266c13f66e0b063a829d4139a51f0a585c2004f73a1feca985c28e419ca4d0b0f5a823a4f0163b40a685c2b7cb0a61785288582734f3e6615904278587c159a7c54a885c2734a2e5610b865e87e0c7daa305527055b82e139a79f2a705c33948be6680b2c299f34c11d2780b29058285cb9a64fe0a905c20043d120adf22ee908747c220d3104989da741392254138d85e02e3f6e40d327f05a02e1802081d056f87ad42f0a09cd3cf9831d414ea1675050b8213cc2b2080d3c8e9be8c13f61dfb0b0f9444c13361f9b0f2887f6c100e2e6133ca87932abe70cb9394e9f34a8be70ce923695e7ce1802098938b9915cc14220b110b8887c44198e15c706938229c2cce0b810fc08792416924b730434824d43e6a1eb5047485b1cc6e61df526599734c15be57b10fcd876ec3f760a870b5399874843a463d33b987de42f8e649d214187ff4104e46890b2159dce103a1ee304c187e4c19ba0a02a5b9d55cc469a437331b9c2b342d4d4373b7399734c3dc64d610fcd918945cc15573856f85b34eda54573a46287ad492e63b40b4b9c2b7cd0c54973a86991d4ae2e778d128b9df9ccc2e708450f0b505ce108a1f46bf39d614cfb521f46b739c775cb4e54e738aee87e62ece708010f4482b7c5a820d513138569ce94e60cc721e9529ce180209890f7182b7c87a61f110b3382e043f021e4905a4932ccb5660a65316987d1c19d256b3065a82cd416ca1f6504588789c144e175b0fad8236c19b66dd304cd82e6c3f360c5b19a887c1c108e15bb05c382c1cd4c2176305f685fb415a6089306498294c3ef216a70be39cf4c142a4a613ae98fb54f99a1dd3332e55acebc4a5cd30fcd8236c2e615ab38b6382b9411d25e250fcd8236cd9661f470ff085cc2d9675a532bf8532ce103a0ce506be9789415c61f9b04c38361c2f0e) (ReplayFast.packedGroup 6 0xc5b04438c274cfd251a0a6b3d019cf7017567856f87ff41b22592d193291fb2b2cf09cd3dc05a59e3dce0c170ba38339c192e1f1720335f99e15be0cd504ea82f54782a350d048d8346c16361f1b049982ccc3e660ab30ed985dcc3f6617330ef99ce2a98cf1fff056f908741b0a17850be79b01c129d68678bad8236c13361f9b04239254a80cf45a73ed382734b936090706838266c3f361e9b0f83877ecd74f67e9352582434196a53850bba95b82fb4f6d0705e682c5c3cbe5a5306089a11c2ced45a78b779691af34f0adf051c9a71c183e17d336938333c1b0a5d2705db9fb7411d208e506779fc9ca8c609cd265887e6c1ab608db0edd82a1c894e6ca738318205ad94f0adf05188c9948a366fed0fc75129e103a09832f688280c1576175d056e8596c2ff6090cbf93c2074197a09cd2f76962242d126a2d0486998b43d360a5b04cd8596c2e760c8704dc9ff04f4655d278f329d11ada4f0adf260490824b84e0bb73f6e823a411ca0cef056f9b89cbc4e081719329cb8cf2615e27bc1383002dc4f0adf28a89b7d415d616eb04f5824cc166608b30f858362c1056091b0f158272cd84d5c27840497e1ad84f0c0105db9fb7411ca57c7040b9e09e179a0845265887e6c1ab608db0edd82ac419624d530b4482704bd0e1650abe3c2b7c146232653c98941743f1e15b90bc2959b4139a0c650fd29db743c5e09af0fcd9117496a60d5b0edd98c842d1169c78b19833949a8e1dd505ea82b54c98e081731639341c176e7edd3404823a4898e5bc90bc287e3c3ffa0d91272358b1e199e0d852663823a4dcf60bb6a663d6f249ce26e7b3f6e5931e19d26ca8a263c2b7c9a0e0bb73f6e823a4b792178504e687e3caf621ffd3cb683644e2261f9b28a3824cc1a0e1e33041585fb4161a1ead3ca582634d48e092b1940922b29a8f74472e6982edc11d209cd2bd887e6c3c0e0d07043685fb2a28f0adf0635859ac12661f332d319a5b29c8f0adf2a3194544aeaa62cd19329a91ab48f09cd22235a91e100216eb0af582ccc15661e8b0f39835e43c62174125005d11e10125f87205d5911e197a7a1aa223d211c10125847851c9a11ebf0e6e7aa423d141ce08f6e072823c239418ed6047850b833a4da317f878b199e7cabf0f09890f719801cde0e588736c39f61c17ca17e5040b833a4d2360c1f214385f4ceb0d7d87b92d90a1ceb0d6d878ef79636c3e2d75878b779161c139a5606a2c3c2734d30e7f9d2a585a61ec0e25187204585f7aa30f1e65202e832f4ec967078af43c207446fe1e9b052d8266c2cb6173b04fd8321ccf4667e905ce87ae4117a1e0ca143c3694156a0ce50b779921c2fa61dbf392d5921ec2961f17334d94e6ab10f09890f7182ab42d5a0b17067482f348236535b04f65bc1e15be0a3104b49341c127e1e5f056699b8c843a5693045f9b01c1b4a1755056a9701c3c9d6d07b0ee9726a9a0f74070b779241cf20e0d5ea283c2ad4ac0d7907856f82b34cdb63354a483d481ccdc60b4d2f0382ad42d6a4606af03d581cdc0f460716009a34cc0e156078f5a9f714a9354607b83c87e6cc3621dfb0443952c4932952078bef858cc19ca09cd22b95701e2f0a6e92b603c2b7c159a72a2ba03c2b7c2ba617d32403877bc19de0acd210e5201ec4961dbf06729b82ac00f1fed0b7182b7c16861743046182f8c2fde0b3f0b0e8578c83f67d632bbd825a43d6a09b50bc282d3c2ebe1ffd056690a0cb3f617d30bdf82734918959fb84e68250c197a61b1383c952c4ac9541fb86d282ad419ca176506b285efc2d5e096f0baf85f4c132a614b064b825a4159a78fb1f08878cc1a66093305998206c1a9609630f0487c92f1f70adf35299a78cb1b208730639824cc166616f304a58792c899a32b53fd155deefac6096931bd8574c2fa658530bdf8ed04fea64752b1bdc2b7cc2f63b412c29858cc5802175f0bdf8291c159a1e6535d187e6c197a179b2a589b52ac2f70c3b0fcd85e6c110e7d4ab73dd02ec1b4a15d50eea821942f4a1e65235d9b1ec2fde0b3f061785efc1b0a1633275d9614ad8f71ee3243d87c4cad3608bf0f97831bc2c665e032ef8521eedf761def0fe7876fc1b0a1633275d98ac2df7709890f7197aec17ca17e50ff2820541292174906678307c3c5e09af2cee836142c665df10aec9f5343f360ce90fdd8205c160a51bb0b709926c19dd51bb904a85a0c13365969254e57aee2fbe1633370553aee3d6a3b41061d99ac49fc146bb860087dbc3e3e0c4130ac85b3c1a5e1daf042f829542bb2163306be9f34cb0a655f30fed830ec16d2099b0fcd8dc54130e15c50571502ee123e7f3b8ff685b8c9bb60b430ba18230c17c617ef059f85874163a0c2f06c29d4eca5b6713b0ae985f4cb0a60ce50bdf5d4eea962179b0fcd830ec148e3b41160082734c361713b856f94b6cc33a614b0baf832f4192e0acd0f42825a4bbb60ce50bb2835942f7e16af04b793f6c88760931069885a44132209cd11669d434126652d8a21dcf84418c20da10f19834cc581a093305998206c1a9609630f0495c029fb708730639824cc1666160b0f858252c14161e8b0f25876e4a2360b55146695a82bbb758532be8985a29bb71fed0b7182b7c2dde669b306d85df43efa093f0fe783614b1b61f170f42825a4e9b60d5f05668590ccdb70aeb0af5824cc15661e330b79879ccd03952db855a8ed0418761f9b0bcd8221ccfd24168ba6dc574c2fa61dbf067293f84f9a558db867482f34c296734d0be9876fac1b709890f719956c155a16ad05e795a6caab67d5b045f85f4c86b60b173b669046ca6b7090731add7c04cfd1435bacb18797afab7163306be833942bda316130b45556e139a6488b2add566ce4b64a5b0ada82ad43d6a3b410fed830ec13361f9b0b9d85e6c110e665b379a932c2ccb77ec133f485f7cc2d259630f675296ea4b64f9ab92dc5f4cc495525bb0ce832f4b0b66c5b29a685f7ad8b717a32cb19e86c3d9e0baf06c283594b8d9585b8b5a826d42c662c010bef9e86c148e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6236b8a7d383cd9ed514f843482f7c2dbe74370b1685bbc10021e890fff82b7cc89e1e810f58826c43f121fd7267087a5cb41e0ce90b968295c19ce1f37043294a8ac89f0aef24279ee02f09f08730bb9832cc8fb9484f84009683c76820ce9296d85cb41a5a1fdb061d8266c3f36173b04439bd74cfd21eb9042c9c63cc0c66d8f054087d9c2fa6518eb6c7cc83c10021fed20c787ed410ea0acf0fcf8347c961e15aeb8c7c2b1cd91d518fb03187a9c831f17df25079911cc8c217e6a747c20743d360a5b04cd8596c2e760c8704dc87ae43d327e28a947c2e9c17ae1eef2b075f23e2eb6635b12bf5b23ef11e1f2d048f95c3ce86e0b1f35875e23e2cee1fb727669d0da911f5389300796c3cee1e5f0f37879e83abe1f0c110bdb5bc3e123e4ecd20335dc3e18220d76ab87c2624159216c70f969d0dab61f0c110bbb5ac3e2e7e560ea587c26542de2659d0b5587aac13560933059982acc2ee60acb042582d2c2e120c352f0895b2a921f1f833f335c43e2ede57b7060f5843e19ca1df50b969e4dabc1f0acd273b5b83e18227436a707c26d4f9ee2c00ab07c7ffc2fae75b70f1f5e83e3ffe6f52ad07c7ad4e6ce3b40a507c799483ed720f840e858cc2e5a500f06ce9d7dcb9516c0f840e85f7c2c66172d280783674b95217773a1b8261c66024360a807c247caf6d600f86088265a801f1df50f538575c103a1ee30fff8303ccbee0d9d066182b0c3c2609130b9b87afc3f7e0d7d0672858cc2e5a1f633afbdd0dcbdba0986b2fbc577cd3ed45f78fff878fcaf6e08beb4fbc775c3ffe1edf1d5f987de123e4066a0fbc5e8c2fa61df53dc082f7c123e45a7056f96bdce5ba1e16ad7bc28c419d20bcd0b7785f4c3cca6577267b5f3de148e63670b235b3def2ee6f5ca67bc2b7c4e7e08450408980f418be3b0f3cfa903dc973a67e93be49ad7281ef0801056f8273cc79265e9059785d94e6ce7d770bd78e5b42de20995040d9109412660b4123e55f5dedeba1f9b046d87dece2ed7577a5ce99fa4d7956577856f9f0f44e7d79778fcd8236c3ef60d0738bbc2a1c128e53a2b0bbc30ec1a0e3b410ef6579ded2e61e16b73bc2734e06d4e7784c482b7c816e65893c3b823243c6e5c7704cb87cb4e86e09a10ff09235415cd5c77856f918f415ce44770b96982dc116d447784089d0daf0ef63b70aef8262415be4fb7056499adc2e5a7437231e820443e8d4fb7b3db85cfcaf6f172d203359ede15be53b7351b9691ce86e09a1246a942daa76f162d289b58ede2fbe5cb7335b996dc1a7e173f3adbc59dc3e5a4066b2dbd3b34d46e41b706bb938dc15be09a10ff092354112d41b7856f9691ce86e177704d087f8491aa0a96b35bc262415be0ac90f3385d9c2d8e1f2d2a1b826843fc248d50fa3572de13120adf231e982dc916e0ac90f3385d9c3e8e08112a1b522de17be15df2033542de10220a96b05bc58b4826d40b78be99dcdc116e08e71d5f994daee6f0989056f98cdc11921e370b969d0dc134248d5040882b9ac66f09890b96994dc15921e670bb39d0dc19ca5cd2b29bda8dcf46e725abc9bd734ce86d5937856f85734b47a3301120a544de9d9a3abf209bc799415be0d632c4089cfa9c6f15df3a1b5d8de3ffe0abf0f5f878fca86d7a37869f85cfc80cd6a378fff857bc17de1fef210b588de18020989046d830ec4efd6c37846d830ec4dd9743785ef950de3ffe5967281b85b941a4e17572deb827bae06f0ce53b0b540de3ffe4fd705b382cdc2fde5bd70b5f53f5e3ffe4bd70b33858dc3bde0cbf2debd41c4df3a7216a5ebc7ffc15be5b970ae98774c17a617d3066a8275417aa1fd5041a8f0546a1a091b068d82c6c3e360933059987ccc15661db30bb98242c2d16164b0575877ac3f660d4b0b99859ac3be66cd7049382c9c3eae42170af75b35e10021fed3dc09915c3bae6b5704c085ba43dd215e90ae385a3caca60cb729ab858e43c720d613a30833a49b22459d05b297e8c141d6b57b32b98d5c2fbe535786729e7cac6af76571f6a87a9c2fbe08010f449455c3d6215b106639614c3eca0a573a90907843b85515786008262487160b1130989a19c15627856bb2bc229ca69a1f9eb32bc2ad411d20ce93a2b8787c2fbe57b10fcd9526c14220cc70b6387d1c94c27d8aba2bdd85c11ce5606b22bc7ad4196a6856bc2bc7d1cb4a616a6b42bc28e4108a45e733cb97e5c172e79f30b4757e5ef72e16b104639fd9c85ba738ab3cbc2b5cf3e61f9ebdcbde7cc2fbd5b978fff9b05ce22e0c85054285a143d0a15d530cb8219c106e15ef0b8b8253c2f9e72170fcd8236c18766c69243491502c32f0c0104c493c5c162217110f888332417021f81041385f1c3e8e1f312746833a42eb61f5b046d8336c13360b9b0fcd8316c1a760bbb0f8385bec11761dfb2d5082c1cf75267e90f06824342c6a511705f653c5eda2e4717067482b9cfd3547178eeb92c5ce62e52170f7352c5ea42e0c16b98bd485c2e8e0ce736368239481765046b68bc26243dc60be50bf2820543eae0817066787e3c19d24dd0b88bc269cac2d5117840e8293415ea1f752ac4830e42bba0ab8bb0bc5e8cff0d56178f539ee043bae421722839b1b42d6a4d4ab90bc5e6cb7cd52179d4093b74e495421785ab827dc2ede4066b60bc22143d6a09b50f1a85cd4196a1fff051c821142f0a45e70f5393f9c2d620cc705ab9352c3fad4fe78fff92f9c2b8e0b9704fb9352c1a1d5be78efd8221cd74d4be78f0f8775c87ce16a726b350f9e159a49e725738202412d2596326339039cb08d45e78fff82b9c82e669670b8b5279e15be4ce72f7396b9c2f8e76e70fa357b9e15be0ae7042b9db9e3ffa0d913ab3964b43baa7decad73d2b9ce08e7b80a573c26243dc61fff040a82c9c2bde09490b099e69a99cf09890f7187ffcfece50e70593857bc1292161334e38307aa1cf7b8138239039ef3e608e6bfb3c26243ffe1f49041b91574539a08b6b3b3c3004152a0c5133e896b42d6cf0a5b2e1e9cbb2e6cf0c3b051d98d9e3f36) (ReplayFast.packedGroup 6 0x68ff0bd385f5c121e1f1f0f1f85cfcb73e1e852c435a3fe181e0c0127bf8790415ae0b373dbf877d4c01e7436a7bfc7ffce6fe16bf044f8327cb6fd7b7f84049aefab6ff1df53b1b985fcf41d737fb33f8269cdafe0d9f060b87a14c33d6d7f840e82b7c82fe0d9d06a1856fc152e717f0b669618c3ebd717fba1b96c3cc2ff0c1135df505fec33e1e85064b8285cacfe1df53707559fea0fe16e6b33fc30041462627f0b2082d9ca4fe1df53b37549fea0fe16c6b13fc3004103a62df269f571fe3ffe0a1104638271c3e4e0ba70fd38299c1ace619f0f42934fc2e8d507f8fff9aefc176a08a7056b85fdc163e089f0b4f8367cdd3e1e85269f8305ad77f753f06d2832d4156a163506078775c134e1ee30fff932fc9d7e0b7d058985c4c157e08970f429107ce4b60cbd0672835943cde1df53d0d53afec57e46bf2dcf87a14162d46bfb55f856fcd97e0a96b55fdba7c3d0a0a170efa992fac57f1fff065f878fc2e2e6cbf8f429d2fa997f0a312c5f5d2fe883e0ce529af592fe833e0c850b429fceab17f1fff0672902fc3e3e1e3f069f9bb7a817f0c01040e87ffcf67e0c75053a87dbc193e099f2e6f5ecfe8dbe4d3f05be82efc2fa6081105e69b4fc105e0c8527b75b4fe15f27fcaa69fc77d488ed753faa6f82214190a0a850b4287a14181e081d0f7187ffce3be099d067e82bf42dfa0b130b898799c3c6e0abf044b820bc1a9e6ad1067487e6c2f3608bb3eae8a774179a25bf1b8e85d6c3eb6099b05cd87f6c177615bb2fef834d4116a0b05059c85de2bfbf67df15df87c14152a2f011fb059f7e13120a3504aa951a4abbe099b0bad826eccece17790b6482ce4107625ff05cd85eeaabbf09890fed82eec2d9225ff062882ce4d4c571df8fff93b7c2f4e17d70f8f878fcddbf173f2c4353b7e3ffe5adf064f85c5c8dbf1df504089d8dab5bf1dd704d383004103a6cdf316fc31d414ea1f6f2e6fc5e7cc08d6cdf8efa9d0dca16e6e7aaa6fc303cb1be09df346f9107ab1bf0d3f2dcf5a37e3bae15df0f7187ffca6be695f0b19830cc3fa61ebf0433857bc193e0893052387e6c2f361df52a589d8daa6bf1fff3aaf8219c137e17d30efa8799484dd755f8bef85f4c3bea1e6505de8269cd8dd695f8bd19f17c169a1dd70aef96e7c13be0c0104c487ffc883e725f0b208332410ce1767381b85ef4f26d725fbdc09867ce41e0ccd0faf5f17e2bbe081d0f7187ffcb73e679f06ce8344c2ece17370f5f972a4130e099b0f4d87f6c7682639f054b8211453ba1dcd39d459e7e3bae7b8104d39867ab73f1fff0bd385f5c3c7e173f30cf58e7e3ffe759f065385b5c193e179f2f4f5d67e3ffe719f0bb385cdc2b7e1ebf390782b7cf745719f8efa8775cf26d619f8b6f9067e101e1ddf2f4fc7a9cdd3f09df264f82d5c2ede1f6f220f9f27c10121df538879403c2fa60bbd0f329d1baf93f0bb70efa87cb4d46d4c9f8efa820043d12611f0f4087ac413620cd70f0085c04883e6f1f0f4b87cb483ba7436b78fdcc7c1b4a1e650bd287cdc3cae16330b9695d4ca9627436b98fc28e49a3e093306358f2fc3e6e172d373b5347e13661773248f858b4e86e09a104089864cd2cd491fba7085c2412d20b60b08fc247cc83e1e1f22d395edc3e5a666f360f8c83c94de1697067482f34f83e64ef322382114102246cabe0fc369494de541eb60fc25a4921e4a6f0bef5507ec88e518cb20fc787c883f09a735f78775c101e15df3dc08575ccfde1ea72f3b82074c3ee0d9d054b9783c3ebd67ef8f539efba8fdf17d325375efbe757e17d326b75afbecdde17d30eeb877d4f7020ce92af782fdc2c1e170f0447985baabdf51ef049387c9c174e0a6706b387d9c2e5a674ca8f7c2074ddde099d051b98cdc177d6eef8aeb8eafcca6e179f30fb59bbeb5de16b105eb93dbab5df1dd70aef87ffc9ede0ba70b0787c7c3c7e173f0efa9a9bcaf6e4a6f22fb593bef1de1fef38875e3bed81e08650bd29c83c1ade1eaf0fdf8211410224e0f39de9b3da9edf576f0407975baaedf08010fff83204124e1f270fd38299ceade17a30efa929bcecde0ac6aeb7d003c2bae4d6f8bd1905baeadf7b813cb782ed417ee400ebcb7c2f7ca2de1f9f0b1985cb4b515516fa007985bec21e168ea0b7c787c3bea15df0eeb929bc8cdd766f8f9687f84e86d666fa4479b23a8cdf1fff24479b23c3dbd6a6f8b9f94a3a94df08090f3285b7c13be426f84079ee0414726c6f8f5382f7ce8df0adf30fb858b4a59e166b0f99827cc66a25baf2ed7856d4156a1eb5067485bb415da0ced040b8285cc2ee66b128a756ebe15be162d2967831ac12d6093305599e13c4e7d5daf8b778247c15be45a70b169283ca59e64470635859ac12d609330f9982acc2ee609f306598cd44cd5e6173395791abacd5f0d650bd751abec55e0adf05f39fe8c134242aeb957c5d943c2e62af840890abeee5e1e1f056f94b3c18d6166b04b5824cc3e660ab3043985dcc13e60cb319a89ee041a5a1e17056f9658c8fba0a5ebb97c5b8c3ffe0adf05189873c3c3e4a0f2967832f4157a09bd0635829ac2cd61e6b04b5824cc16661f33045982acc13661db30bb985a2c2c960acb05d58206c11361fb30f0582e2c2d3609f30445830ac16360a4b0555832cc66a27dcf04579fe8c805e0a6f37ae87e6c11b65ecd0be79ccb4cca615b906098e52461da1f953cb4500be10021e890b7182b7c92364bcb05aa82654172a0d95172f876e418260c490ba08270c523e5162bee7c2f34c88e17af056f9bd743f363b3f046d830ecaf526b5d0fa7964dc9d1e0d8eb0e7c7ffc15be73673a678cd443de609f3059987ccc3d56166b29678227c1a5a714f316754b3e797e4a0eb167c20043fda1fb5043a8347ccb3a15aeba67c20043fda1fff37a787ed410ea089f069682f34e29e7577068f856bc961e0aceb7a7d283c197a3cbf0635829ac2cd60933059987ccc2d160b8b058d9753cf70264470bd75753edeba1f9b046d9c53cbd9a1fff0be79a53cb26e094eb4a7d3a3c2b9a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1ea70b77b5803ec037c8f35b38dc73ac031f2d0efaae804c33e17770b9691fbc3f7dba01844283214150a16850f4285f543faa1f550aea85cb41a5ab4012b6985ddc3d6e16b70b7382f3410224b9d3abbb3006cfd20b3506b29fffb68031e17067482f34102209df05ef8eafdb002757704e7760062d6a0b3506b285d949bfe0cbd1e5f829ac16661e0b06a598ffc973a0a4f3fffc3004103a69ff243485a643d326c3704a082e743f3615f50f7d877ec3eea0a0cb1ffc2b7c3e9e08cf0ae794bfcf8e14dff856f8b9dc10320a4f04e792e74cfd269ff86008207490d26c371b8e87e6c3eb608bb05cd82ae42b760bd90eec82e7412824ed133e885814180631f6a97fc7c8cd69562ffae3f8577c3ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa850f428315c3f2e0ce70efa833a488ee0bcd0696820453a02172d25ceb3003c6030aef317f858b4181e09a70eeb85b7d5a019d0185e682045ec01ad01848f87fb42dc61fff0aefbb8041a860b430ba18230c2fde161d058e85afcc33e0885064282a142d0a1e850fea87d542daa15d5061782d3c192e0ce92e7485cb412c617bef700dee043c3e) (ReplayFast.packedGroup 1 0x101e1e890fffb8c042d621f8906638365c16ae0cd705eb87f5c146e0d3730cf82214190a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 56 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 56 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 56 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 103 ||| pos 106)) (b32 : f 32 = true) (b42 : f 42 = false) (b56 : f 56 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b102 : f 102 = false) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 113, 169, 193, 201, 204, 207, 212] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 56 ||| neg 84 ||| neg 96 ||| neg 100 ||| pos 102 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 113 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 204 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h113, h169, h193, h201, h204, h207, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b56 b84 b96 b100 b102 b103 b106


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x192c03cd0ee6837301734339b04e600e687b341d980d9b86b302b34059a1ccc1ffd0666c1ff8319a08cd00660bfef0fa603fe83d3437f817fa174d81d306d34169a034c1d4dc1a980a9a194d04a600a6c3c981c9a064d0d260526f87130113407fa1dfc0dfd02fec33f813fa01fd0f7e077ee16fc06fd0c268213001361f8c0f8d0d7e86e302e3780e3076341b1a198c0afd04c6c03183d1a0e8d0346017ee1cfc1a8d054680a3072360cfc0c8d0246862302237e04fc18fd0f8683c305c340e1b047e007e86c341618061b87df074341efa0d0c190d0486c02183c1a0e0d03060d06f0bbe0106870340ef8181a1b7d810302034001a1ff40b7dc2fe806fa1bf505fa0ebec07e83bea0d7d06fa02faf867d027d43dea0ef416f5037ac0af835ea0af5017a0cbee1cf40cf5027a825f063d608f4017d007a83dd05dd781dd079f41cfa03741d7506bac0ae832ea097500ba033ee0a7402750e3a821d001d61a7c0a7d07da81ed06ed7f013e01da876d438f80b6a19b5826d006d43d6a0eb406b5c3568156a0c7d0e5a065a811f604b418b5045a802d07cd785cd06cd4066a1d340d35029ac3268126a01350f1a071ae06341a35051a808d070d6187c087d061a810d060d7c00f83f7a00350fea07ea85f5607d41bd505ea8375017570cea07de8275403a81dab0d6a056a80b5439a819abc09a831aa08d5006a0faa83d56175407550daa85ef02d5701aa0eaa835540aa832ab04aa00aa879541ca80cabf0d2a052a8095438a818aa045586150215400aa1f940f95c2f280f2a1b9505ca01cac0f783b2a0d9502ca0ccaf04ca0dde82ef403283d2a0e9581a502a54052a0c941895c1128012a1f15078a0b8ac0e28362a0b15018a0e8af834501454322a0914011501dec3c281c2a1dbd06de030ae1a140a15010a87050305604141815040a8005016f787f9066f4137a0fe417e500dec3d780fca1be5075e05f2e03e41de506f281790679606bc1abd04f282af00797f80af072f43dca0cbc0ee5025ec2dc811ca00e50fb207b2e176418bd045e802f07cf41e7b03b20b9e86d9416c806cbc3ac80e7a0d6502b20cb28259601641e6507328199029970d9e0e328319408c830cb059e019e874f41a780a7be193c093d0bd281e906e94174b01d20ed2836940b48027b8669026943c7a01a41ea583a901a94354a0aa402a5e0ca404a5071e818f068f4114b00520f9283c942e480e4b86c902c94064a1d240d25814906494024a1e240e25f818906894144a02241c250612c0848304a082500120fe2e0fc417c503e286f102f160a3c1dc50ce282710071787b103b140d8a1ac402c50e62c0988318a08c5006207a2e17440b4501a2835101516023c094500a2879103917c38780c8a0c3d0d220122871160c4404450c228211001170fc207c2810f42f080f0b0dc205c280e143b080b0bc1308030a0e850342054280a161c840c8502428221060f700420f8283c142e08107b03820d8282c143a081a0bf814106414120a01041e050702c0c08340a003d01020e02e0c0404050c028201000143fbb0ffc07fc85fe40ff037f3c17f01fba1df906fc02fc867e609f801f90f7c83be05be7037c0d7c82be405f039f3067c027c863e411f001f3e1f780f790bee85de01de40fbb0dbc05bc80de43af01af3815e065e412f201781e79819e069e414f202781c79e0c7804790c3c821e001e43f730bdc03dc86ee417701b73816e06f7433720bdc09b9806e07ae41d7206b81ab9f82ae00ae439720cb804b90c5cc07b83bba00b90f9c06eee1738073902ee834e06776093809dd009c878e00777838e07b740c721a380edd036ec35b815ba02dd0e6e051ce02381c39061c810e060e608380cdd001c87f603f67c2fb00fb21bd901ec0eec8376605d804dd0c6e86760276700ec0f6c83b640db035b3056c016c8736419b009b3c31b001b208dd0bac03ac82d6603581d5906ac81560656704ac00ac879641cb00cb30d2c052c8096438b018b3fe04581859042c801607e641f330bcc03cc86e64173001bb8166006640d321a981f5d054cc053039320c99024c0c4cf044c0f8c83c641eb82e32175d81d706c64163203181d19c1a300a321919048c008cc3c300c320a190e0c020cf86060206436ba00181fe907f4c2fd00fd21be905f40ef4e0b5c0de901ae817a0757619e80d5d02ae865702577807a07ba42dd2015c1e5d0374c35d005d21ce906740274e18e808e9007487da03da6176807690db480da03977e096801690f34839a019a434d3032e0534809a434b814bb8097071a418d2046818690434c00d03f520fa90e2e0bd4f03d40dd483174175008ba185d8217036a400ba1f9c09a9c1f382f3a01a90f5403cec3738173a039d07540ecef81aa036740b3a199c099d0554c3950315208a900540f94e0f281729039486ca02ca60328019d0f4e83a701a7786a7064a4153a029c09290e4ec1c500c520c9d0d140514e1c28049d0614860a06276089c009d0414800a07f27f0ee406e4817243e381e3a171d81c706c74163a031c1d1dc1a380a3a191d0564048e83326011c18c90f0e823200327838701d2436920b4803490ea4c1a900a92194904a40f24e0e481a490524809203126044818490424801207e27c1f102f1207890dc405c480e261d880d8902c486620262700c4030e868743d101d1303440d4482a2405103913c1910091218890444004487c260a1c0f09010e85c201c270d84058480c243a101a1302840c848242402103c13f03040d0482824041038120c09810206024101200081ff1c1fe0383a17f103f80df8c17e007e21df102f80cf8f060e04f8807c43de01de2041d8607020742de206f0001dc3fd81fda1af10bf603f6c15e005e21cf106780278f863c023c401e21f700f710bb8c0ee016e203710df605f6e1d700d710cb8825c005c61e700e710338869c029c780fb071c418e21dec04710c38c10e000e21fb107d80bd8e07b01bb105d880ec076c60db005b10cd8837b026c7f806c07ac41d6206b01ab10158c3960196204b10c580f98e1b300b310e98817b034c40a630cf604f6807b43dd83263c126002621e3107180d18808c61c300eed0618810c060c70418001883f442fa02ddb037605e886bb407a03ba3e0aec19d104e880bb073b403a30f68076881b4435a015a380b40734419a204d018d18234003443ea20f501751e07501b5101a883540154412a300a80f28839440ca034a382940094438a20cec079186e402e4407221d900d91f81640664413221e900e910276c0d2031da0a9104760e48e0c9004910c4882240024600ec1f11078885c407db783db06c442eda0b101d110688c0a200eda1b6d0c880488e0b6c01110f088184068460a101c110608810402047c00203fc2036d0eb607f085f861be00be101f0835b007870f700770815b432d812db0b700370805b435c015c3c05c039c20ce102700c70879b60e6c08e1007087d803d870bb003b086d843ac00ac30cb004b0819b402c03cc3f83980198434da0a6c026d0e36c18d814c202610e300630e0460186104308018011b43f430c36043683e842f4000dbc0f4037420ba101d00fd68368619a009a100d087a803a8703500d50872841f582f5b03d60650812843140375be08a000a10b9081c806c8416430190069082eb40a4032438248004843c420e200621868802884384203ac0c21e1dac04210c108208000841b5b02d60cd683f042f800f8386f002f0407821dc00dc1817006704138201c01ec1f83b001b04135a1cc018c10060c03582e821b410f5601a0e0eac06ad0d5682ab035060540194104a0805000ab78790039040c821a400a410120c395838820c4102200656e04ac18ad0456802b07e060f80178103c086e002e07c07003b020d8102c00f96806060f2c0e810b9681cb01a070d960d4082a04165805030e4006408120431001103c065801021f010e96078085c060d2c052d068081400640704800080838040c00140301000e008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x176b0459826cc17e615cb1eb8858d2565317e30f458562c116609b304b58306c716139298bf185e4c122a21298571832e43dd63629845987a2a4c5315c30f894e8a62fc60bf30605822cc3b66096b0f758286c10860ae3054185e4c3e253fc98fb885d225f932c010ada4df262f720b1493e4c2b541ad23d710bf982acc3ce61f8b06688c6024b930a73050582e2c2c520bb904c84fb26171217950faa85d2410520a529564c34742fc60ce30571832f4124616f90bc587e2c11660ab31b2487fac44e137498bf187ccc2d6608b30f5987bac6c92081b1d384d52611661f3292a4ce3c4191139499eb882a2252931f13049187b4a429309a90b1a4f926150217710ba44d9261a3a096b0f758210c167a0ce29124c34742fc62f89042182cf42e060ce31824c7c4c3dd63f89845985faa5f1317e304b582dac11661eb30bf5857ac3e26092306714d6263d521ef892c4c2a0411e2298985d885d22631317e30f9985acc11661eb304b587bac103608431144c338c3ea61f129644c5f8c5a1208b305f985fac7ae21f130544827cc3be61eb30ed982dac17d608430fa98338a5a1317e30b79825ac3dd60a8904218338c7ae21f530605898263e261db3050d4a8263f2a0a831c04488267d020b230bac4b0261a3a34b10bf1490263b860c709c04c34743df2178b0fc5822cc1566096b0f7582eac108633f1857185b742f393df18fca82a0c10861ef904b5822cc2f1531f18ff587c4a43e30d1d0bf182fcc3fe60c0b045987acc3b66096b0f7585eac14363cb09278c56e4197138f19e388220c61e317e30b79827cc3be608b30f59876cc2fd60b6b05f5899c27ae30b890bb4835a42e9125718bf182fcc181608b30ed9825ac3dd60a1b1338c210c74e30ce305718248c44e31d930f894f1c61a3a16f312e8834743be630b10ed985b7417d60ae297d8c2e242fc61fc90414858d43f2a1f1304e18b9425b6308010fd082584150139b1868e85f8c3e6616b30ad9822cc3d661db304b587bac1036086b1e58c2b8c2f3a34b18b6e8270c71630843054187c4a61630d1d0bf185bcc13e61df3045987acc3b661dab0bf582dac17d6179d042182b8c1506313184e187c4a426308010ad083184150136318af9826cc18553a318bc08328417f13231858e822e42b7a0d389618c20042d660a8b137082a025063160506828785a40630acd17e84ff463b56179c97e8ca18462c22b611de8c55cc3ee608b30ed9876ac2fd61f6b16f0497462f3a39d18459876aa53a3084318e8cfd442bd521d18b9185e727da308e905b082b34146126d184d985a2a75a308b30f754ab461166094a9968c5c1c123922d18f908562279a30c9b0aed8272269a30c9b066d493462fea38d185b587acc105530d18bce85ff43c853f518f5982daa5ea33dc104e44dd462f121fe30aed833ec160e17471bc8827243c3a16690ff6856d462a30d5304c9485462f221f8e9f28c33ec2b692e5185fe8294a6ca317890ff18216c2cb60b1b0b4d87b6c1a8e170704e48264c3fda1e1c9828c326c14b5205186aa8264a7f2317d304c94be4619360cfa9bc8c2c1c2e8e2c01048e4ae46163a0a870b2385d745b2315e304de82f8a4b230c01058e83064124e0957060782c3c2f6e0a850ef08fd041a720c9b059d4f24610020b89054085d242c420b6905184c2462d061f750bac82be25e230ae104f085e024e230a7504464ec4610020b890ff08204410613d118bf18c4845ec21e429288cc4843e253911855987e2c15f131118bd587acc10353e11858d8341a5c230c0106838f884163616e10af08eb8244230bed04c1825325823159304c94d0461a3a17e30f998df8462c13011868e85f8c17e628611bf0c22cc19fa0afd1bc04af86163a1fdd061e82f8a7bc31f95057c4b786624232e09af0c7fc416aa1e689cf0c200468020b8898f0c7acc2d6521e1840082e8440412ee195908778a6dc31e0d040649b86173208389d70c346c2f012ae1867685ea265c30d1d0bf18e38415fa37611c9087c4a71c30d1d0bf18310c2c860cfd17b0c28cc3e253761868e85f8c15fa29a095b0c200417122c6105408794417420a311a5087da42e913161868e85f8c3e6616b30ad9822cc3d661db304b58206c10d63da09630c2e242cc238a11a5085d2250c30d1d0bf182fcc3fe60c0b045987acc3b66096b0bd58286c7b4331210f89828cc7242164314d0c220c2f3931a1959082ce2434309ed0f0e4fa862f120ae90f74827224d431edb0aed82c6c19360c4705438ac8417c534a185b483544146138a18fb482c442c6130a18fad8336c16360c9b06a382c1c76432c010f0e4ac86163a1f7d0bbe85d727a430b890bf1859243c921f129c90c28cc17fa1e429890c30cc150616429f10c2c741a0e0b07058d8326c1a360887066d82cec2eba1d890bbe887043e7128218b30879d43fe920218b3082a027f830801067a82f342f8217f49de0c2acc1ad52bc1865c82be2678309c9042d8f70616361eda96e0c5e741502086b1ce0c76cc2b6529c1845987bac19c521c1860082c7413b215bd0bc08270411712ac18bfe87c3265830d29048e48b0616360c9b068d8336c2f020c090ac44a3063d9a23409860c5ff42f3920c1864d8fd062e8e2c0111a04dd061802089b066d85e041012158891a0c296c2bb60b071aa0c22c43e6217890f0e8247414d20b2904e44b9062f121715044c89a04193615db045d85aec19f617470f5c8b00412f215b50bc88595413912f81858d8346a6f03096b062149e0614ca1d7d061c4ae062c2a1da50b1a48e061802089b066d856243b12080914c0c79c42f0131818b02833e243031f951f40c2a0c13f12e8186018245410f12681860082c7411360b3b05dd831ec150e0d39045c856f42eba083d056287d143ce215850b6c85e02760315db0f988cc063ba209c89180c565411aa1e850b224d4062f121fe30aed820ec19f617471600856d412aa0d5504e48264c2f2216710eb687ca2580330010ff14d006150217490b5987acc3fe53001849982ccc1325) (ReplayFast.packedGroup 6 0xbf8919ac26cc2be53d358fba82a025a6b08fd0f9c4d4d63cc217a116ec8dd24150131358fbd82bec2df60b1b0b4d8266c3db6165b0f838d502446b0afb0ada4f0d62bda0992961ac280c3c8534358ff182f8c3bc61e53181ac574c132520358f59857ac19c52fd585b6858726fab1d891a688fd0277ab1e990bae4af561336168699eac30042f120d1b0f6d8d7562f021d9104e44e7562e8a08c50f4c8288a43ab0c010b8d821ec2f021ec10b6085d1255ab1dd904fa87a8245ab15b50f2a8264a59ab1d6d04c94d3562f1215d1052a827243e2a15b4906aca5a43c853f55860082c743b06089b066d82cec18f61e870bc085a643ce208b91918834e43d1208fd0592820f41989365585c487da416d21748952ac23944b2132558fad82c6c14f53c558bc48346c11360b1b064d8216c7601305598508562240ab0801068e85f8c2f161dab0bce8dd842dfa32a90f7c4f6561a3a17e3067e82bf4108539958bc682d3410193195861c87acc15153e95991885d725d2b0beb0ed9877ca4d2b24d10f214ea562d361706954ac5b643d320d38914accb9411d20ad506b48e79418ce3094944acc12415c53095868e8f5c417e617f30ff98202c181608b3055987acc13661db304b587bac3ce61f8b0bd58562c14360ce305718a8543e3a2c08950ac20041a3a17e316f2833f43b261f13049182a0c6242179d058088f943df20cd105a68327a57cb1e1d0ef68272247cb0cb905018327a5bcb08430b4f8dd824bcb0bed0f0e4e79610020d1d0bf487fa4144e0d0113e48f5c42d0639110bf94cb9610020d1d1472858041a020a9d04ce8d2e251cb0d1d0bf18ba9470ca2e65115282bf42dfa1f1d0b4e8210c6a0a096b05b5822cc3d6609f3054485a2417622cf89732c200417120811060887d9c1402090113ac8d2e4110629d115644e19610020b89068e85f8c19fa22a50408830441402090113ac8d2e411062ac90f75822cc2fd635690fca87c4c10061fa69752c20041a3a1e010580832743d3a3e389152c2004171238f1054485a24578a0bb10bd885f243f9227591a828220c6e920a810f108248418422ba904918b0947c4a08b30bc58e8942df13e258bf187bac15c61d931c6c4e8962fc61e8b0bf5832e4784b0c030f894b0966c9208430459835ac16d6178b055987acc2df20b0b161885c644d892bc5840085f8c4d0a2e451a628ece449521f131fbc8270c72721e4105a08ebe44d8b1e8b0ed5832e46ec222c5843c8210c598b3bc105c54d31610020b89068e87d5472523a2911248c624565217491acc832e43d521f71047882a0413721741118c8cda42f3a084314b4876aa5c8b17e31b748a11410a615b9127887a2c11661f4b0f7582c54708b0c4505714a11617120d1d0bf18ece4690a08b305f987a2c2f161dab0f0d85d241972179d1bb085e543d5215a90601827e43e260cbd0f6949a16540a3f051d9c8d21411662cf905fe89412690b17e30b6587bac2c6a0ae30fca889c27e0b0d1d0bf18214c4a0a08b3047587bac15c60c450b6e82f0a6a0b257916ec4941617120d1d0bf182fcc2fd62cf90ba487c4c2e3a1ea915044a81610020b89068e8a7e4745217490bb887aa43ee208f11ef888fe411661f33167c82a042e3a1741134c48fe62fc61eeb1b248338c15c61793190c4a7e62fc63b39125487c4c7ef209c3167c8ebe6116616cb1b24858d42f2a2ae8967cc2e2417e6178b0ed585d246ec217951ac44fde615c61eeb04f5857ac11660ab30f5982fcc2c3609cb1f64858d24af30801068e85f8c1a020b01183c833f415fa0a130421825ac16d608b30f5982bac13e615eb0544896a419c530798400834742f3a38f10ed582eac151208b305598788415e20cf1061087bac3f1616eb10c08e6a243731f130401855d25d7317e3057187bac13d608b3055985fac2c360a530f894d2e6121e3e38925cc7eec10f60b1b0f8d87b6c1a8e08fb1f508bf224e730b5304c94ece6171217eb050d822cc3b6616cb06058d3624a7317950ba44e4e62fc617930ae189b6418e13e39840082e241a3a17e31eec85c0410220c110fb3821242f3a38f11504876ac2f561689045987acc11e61eeb040d82b8c3e2615c306384f7662d3e2dd98400834742fc60a810f998e6c411660cfd057e825ac108526d985c4823cc19e608b3055982fcc3d9634d98ba485e542c6938d98b79823ac2d1217b105e14fd661002341105404dd663d9a1dc693acc34742e3a1f1d044e83274153a3a69059f8f1c473620a890b448f66410020b89048082bc419e235990fe48de6415c61eeb04f5857ac11660ab30f5985fac2c3609cb17d84de661a3a09c30b6e8bfa44952321906714f66610022d99863382a026b330801048085dc455d12999868d8226c16360c9b068385d1c76412699840082e241a3a17e31e3882a242d120bb105a08aba42f2a1ea90fb8823c4463216dd05fe8dba415c62a09182448c66483209c317f48338c64320a830421825ac16d608b30f5985c2c2f160a8b061c88822643317e30f898768c3fd63419855985baa48330801057188fa417d60b410ed98b3a25fd31eeb0af5822cc3d6617eb05b58b02247d30ae30bee827ac15660c6a92f4c76cc3ed539e985c485f8c149217950fa8888243e2536e9868e85b743ffa21289574c2e2443e217489174c7fd471a21e429674c77cc2d1134e98559834aa49d31ef506964e3a619f20af90b418334241d308f30f758902415c537698fff831c412da161505294cda62fc60a831bb08b5a662221f129ab4c5e2c3b5637610f7c4a5a61166096a98b4c7bac17d608b30ed982fcc3be620689d34c200417121f01055885ac42c921e490f9b85adc4a912869845982fcc7ae120699eb885a227f530d1d0aee87b744f530ae31dd4cc7443c852ba9867185af43dd608b305354b6a62e361f1b05ad496a619e229a89cd4c768c19c529a985788768a63530801068e82bd41242179d0544876ac555308b30b794caa614420af89154c34742f3a3761055e82be249531f9505418210c12d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb05dd82a1c118e32310ac28264c2eba0c230fa24a10e163a15b5125c87dec19f60b1b064d876ec110e0b3b069c8c8c4117208d90bae85614107a1f4498c1c2e243dd63169045985ec4779926838bf187c4c2fd61feb045982acc2d960acb062a858d271070b1d0f6d8276c2bb60b1b0f8d8326c127609bb0b3d82eec150e0d3904c282a6418f20aa50bae876f42ff121038459855cc14612e03844c8cd726c070c010f988927454071ed10bc04c80e12aa15d10ada8b5743e6134038fe98264a48072bbd0b8a8a00e193635009801c2a541325200384b587bac3c861d93057149ff6180215e10b7085e0267fb096b0f2148ff62e8e3dfd966a8de425bfb0c990bc04d7f62e5215b492fec790c15c60ce30fa9889c243fb17e304a585fac104a26fd859187c4a75fb17890ff185ca42d2a3cfd9e1a8287259fb0a710bc04d3f618021fe30f568a8742f020a710ec48e2743eb630a10eb682c6c2bda22b491bec32641a713d7d86008226c19b617810f3887a2252fb15c31fde8d9f415c53e7d8571835146cfb09eb05598792a74fb0c010bc487cc411621ed10ae88d75268fb0c010f98822c43e4216c10bc0481f61166164a9fdec31942b8616150f2249ef63e260a831ef04aef62e2a0899134048ef62cb63a95048e4b6f618021ecd0f98822c413a21d910bc0486f6180215890ec482fc4530126bd8ef78bdd2757b0b3d0bce4aaf610021eeb0af5877ac11661eb304d98e772717b080104b582dac3ed608b30f59876cc3e660bf3041587dcc7db9233d8f898c4442f392d3d866c87ce26a7b1dc10bc0494f615b2175c9c9ec34142d2d293d8faf8c4f62d2e0acd191e87cba5c7b0b1d0bf885a94194a17bd0b314c8f618ca0b3f0ef7834fc7fba32dd0671831bc3c4617f10b524ff763dd615eb0ef5822cc3d6609b30f99876ac2fd60b6b061588784589939dd8f9982fcc16e60c2b1f6ec2a0443c236550bfa8588414612add8abe87d7a65bb17a504518338a79bb162315c84b376192e172d0f4b493762f123751064d8336c2b120c690434878742b6a3b5d8f838266c2df5335d9918822e44aba157896aec2bec2d36165a92aec7f742eb9395d86348787252bb2c010bc48351c118e0b1b04cd87d6c2fb60bdb04e487e4414e21f29040e8762248bb0b890bf187bac2bd608b30f5982fcc3d16178b0bf58272c6caa1749065c8ae041aa21f13054187be2533b1789068d8226c16360c9b0fad8341c2bb61d8915e682472453b09790f94822642ae1349d851e8240a493b0b9104584e2763b1234d11bc84c276110a178e904ec7f8c3db609db058d87c6c3ef60d070ebd856d43c3a17d30baa4d476159a2ff4928ec7c6c1a75391d8bc48346c11360b1b064d8216c2bb608b10bc882722543b17890ff18226c53320c9b0af68576c2e8e3791166a82722403b353504004ffb610020d6114164dfb619c61eeb04598212c1296168504124f7b62afa2fd096f6c5bc411460a89174a8338a53db08010ed08298415013eed9fa88790a5ddb080105c487ccc17e62aed9fba82a0265db1f710eca87f1279db0acd0f8f4b3b617e61ff3045987acc191617ab1ba6830e27edb0c0305dc4bdb662da15730eb987dcc11660ab30ed98c33417161f6b0b888a9343baa1fb898b6c58c411222bf49f36c206c4e692e6d84cd85a1c5641266d849d82cec2e760b1b064d85a6c1a8e0b071bc88791c4799286d868e85f8c11ba0cdd052182a0c2d061f1306068314c558123ad868e834f416b12dad8ab985dcc116609b30bf58572c4e6a16349f56c32cc5d5b0ab30f854dab62b9209c89356c20041a3a272d0b1887c4415022cad8f9985acc2b6608b30f59876cc12d6081b043589cd461a1272d868e855cc52ea08b30bfe8ff427a5b0801068e85f8c2b3a0cfd057e8310c12d60b6b0fb5822cc3d661db30f9982a2c3ee60a81061c825042c61242d9368830e2705b0ab306a54a0b610c20a809816c20043e6624cd0be082a026f9b1f33045987eca779b0bf30ba44af361a5209c899e6c2474479b34350f0e4f7361a36089b14cc82c6c19360c470ba38d0d46f213ecd93668585c160a1e169366c7c14190a1e8e9566c7ccc2d6608b30f5985bcc3fe639489266c212c129616850fe24c3367e9a08009066c7cb41a7d3f4d8f99881541501374d868e829f475693b4d85c4876ac2f5608b30f5985bcc3fe6238c92a6c21ac2f39394d8bf1876ac2f5608b30f59825ac103631211e128f442549b0d1d0bf1833f415fa0a429626c347479ea27350ffa85fd43c861edd117a4fe362b6a1f7b057d82c6c2d3633d50b2d822c2471b17491eb8823c41511358d8b4588cd41511398d8b8287b3a531b16f318c6ce74479e9218d840082e2411d22f0d0459855cc11e616f30be58fb442c621ff50bfa858841a8239e10f54831c43e112f0d85c4834743e660bf30ed585fac2e922735190682dcc3ee629750f59876cc10561f6b0ffa85fd42c863a0d8f6e85cf42f39320d840082e247da216310b2887aa415020d410f2087fd46c621f0897fac209c14ae27f597e88efd678ea3cf495fac28c42c6234a10f2885c4473c135f585c485f8c602217491a50855cc3ee629750459876cc180617eb0fb58944245eb08f50bce4f3d61a3a1e7d063e85e7249eb0a030548858c42f7237b50eb94fdd62ca2174897bac30dc18ce15cf17e885a5a56eb0b6104b087e84182e1f170bf38771c7eb21e1694bac55cc3ee608b30ed985fac3ed62ab4933ac3004163a0c19050c834e244eb0b5105184f1d63b5617ab0435822cc3d661db30ab987fcc2b662b6097dacc784103537b5855982e2a4f6b1fe3068d8226c16360c9b066385d1c4e7135b5853d8fcd414c60aa494dac5734145931b584f682872436b175b0f3d83294154a0a630b044ead612fa179c955ac9cd43c8532b5864d85d1a456b0d4704c94f2d62e8e0993058389792496b16b305404e2d62f1617eb10c087c4a416b2cd50f944fcd61ab60a7b0b04832924e6b17e306198bd82566b08b30f0d4ccd611b2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8b0b358272c16d6179d0f9e82af444921ed30b2188b6c2c6a0d6912ed8b76e15621eb10b224976e10020b890fff827347ae21fe10608876e42c060b4d057685bc43f9922db8fff85e14182a0c250b0187dc42de230db85a682bb241b71f670f9b8f65412ca096b05b585dac2ade08b30f59826cc17e609f30af58572c7ae20ce30ee285f146cb7163506228222274b716050482820d419aa09d514d5822fc4f35245b840087bac17d608b30ed985c2c3be6246b05ac49e6e10020b89068e85f8c623615c304e182e4c7c563e1b138d8338c3dd609eb05f5822cc15661db30f9982fcc1096094b0ed58282c3be616850bce830943cb21f7105408c0ac2e91271b840083474197a17c50bce876ac175608b3055985bcc3e162fea988dc9bac6c363e1b84b282d943c5d361b8400834742fc627eb0f8985fac3fd608b3055985bcc3dd61f0b0671832f42f8a2feb85ac87f04151127eb868e82c8c19c61eeb04f5822cc1566170b04258252c19d616850612833c416b2171d05e149bae2fc62bab13b587c4c6ed60b23067182fac3b661df31fb587b14108a08889fb5c59143f62256a9bb5ca5ac1a39276b868e87fac5c560ab3133587c2c19c60cbd06ac495ae1a3a286b14b5c99ac19c62f93065e82eac5d5a0d589335c20043dd60beb0459876cc2e161df304ac891ae3f821e2105444a1ae10020b23067187bac636608b30f2c87ccc5b312bab8bf18592c3c9608b30559876ac2fd609eb12154a6ae10020b89055885ac43d62088905b287bcc3eae0ab30f25859127957080105c4884ac11021eb10f9b8e4ac62560965066b8b24c5c563d209d95c5f8c1916168b0459826cc3b5617eb0ef5890aa7257297d18954a4ae7cfa312b85b287d5a42570c6710154f8ae16ca08a69715c34742fd6081b045987acc3dd617ab05718ce8c19c5342b84b28329a48572f930f894e0ae3c3a3e110f6d4c0ae75e608009015c34742fc617d904b282d9453e608bf1165878bc165e168504258312c149608b30f59826cc3dd6081b0fd582b8c19c61f230591883ca45970b8914058f5c47a96178505c28285415c617490f7582fac11661db30425877cc3d0a1f7104444f52e50962a4b05918882c172a0ce3045987ccc129616250fb88c60c2d3e260a9525c5ebc3d0a084b0525822cc13661eeb0fd58be4a509717e311c587a1410960c4b045987acc3dd6081b131482b8a4717080105c4834742fc6220b045987ccc2fd61f130ae182b8c13d615eb0ef582fac15661eb304d9876cc19e61e4b04d58586c139608730615877cc168a17b10fd885d243b2a1f7115c082a241a0a260b05da85ed4160208e105fa823342f0637689305cb6c43ebd3a0b8ff18351c3d8e34029105c5bcc3dd60ae3067182114138a08889405c5f8c17e61ff30605822cc3d661db30f758312c14360ae3067187a142b8626fc92f9ca8743bda299894f9c98cc106a0cd504ea822fc5ce63f730f974ebce17621629042085a2245e70d1d0bf187fcc18161eb30ed985eac143620f3989885e727ee70b890bf18a5f43e2617eb0ff58286c11660ab30ed98592c1a960c0b0b2285ec42e9232ed06374b9ce10020b890bf18204c592617af0f1788acc11a6092318d98be4c3b560bab0bd5821ac11660ab30f59876cc2de6164b0f0587fcc2b6616450bd887ec450a6174898d9c34743dd609eb045982acc3b561e4b0bce8770c3c8922b3840082e241a3a0ce30f75827ac17d608b30559876cc3e660bf30ed5829ac3c961df30f22859143b8617b10fd885e742e920a810b8185dc42d7a08210544498ce171217e31c4988c4c10262c930bd7878bc672608b30f9982fcc2c161dab05358786c7ae22f9304f5857ac17d60ab30f59876cc3c9609cb05b5877cc42a62ad30b22858d42f6208550ba44ab4e17120d1d0faa828542e922f531f3e822243b8615a90bce85c0c3da52f538400834742fc61fb1054085dc41512082105e085ea415a608430b5e8c30410dd2153840082e241a3a17e306698234c124616350bce828543b8617491f3e87ec450a70a810bb882a24178217a897c9c347415c60ce30ee18248c2f393393868e85f8c2de616cb0f7582b8c19c61dc306698248c2f3a17ab043587acc3b661ff30ad98f5c4494616349649c2e54164629c110fe4e24e7b2a156f0b57825ac1ad608b305598828c3c960a150bd88591246270801068e85f8c55c608b30f9982fcc12961dab0bf58f5c43e26297d0f1782cbc41460d1515f185e743e460ce3051282fac19e21db30540877cc1762168916d885cba57c7080105c48270c17fa0ae311f48bae413d63fa90586820a4156631690ee58b6c42c8209749571c5bcc2c9616cb0f7582b8c19c628e314be87cba51c70b890bf187c4c3fd6081b060d8286c15661eb304d9876cc3ce61f8b06a585acc1896158b06058f5c4754617491e31878bc6d460a150bd888c042c693c6385c48ae8c2c6a1fc5109187f243c2a0cf1059785a24197221311c748f68a574715951ed14ce8e3b861f230bce4f68e17123aa30ba48da8c5d46163505e2822242f621f2e9751c848c3e5d36a39341828543c5d3aa3997685ebc3c5e1dc31251858d4514632c29251c31142d1228a396d887eba61471d6d05a94828e17120bf304a58cbb42e9127238fbd8be0456472f1106004cc8e3fc60cfb0ba38c00c2b69352385dd879ec130a0aa49491c2c6c3ef615b49091c2e243eaa0a1510fe85d2411661f710b7987bac708a08889611c28542e9134238bc487dec2df60b1b04cd87b6c3e0e2be497e1cbd443ef537c384668580a4f8717e305f98302c11661db304b587bac143622890b214e70e400617e294e1c5f8c10a6179313d44fb0e2b9a1e2c9761c5f8c19a616d306718c7442c8532c385c48e364151209a90ba44d30e2ea609929261ced743c3938c3986185f8a51871eb91fa14c30e2f1617eb13de4fd0e5c060b1c97a1c5fac6e8729690b2149d0e2f120b1d0ff185c541132284304aa8355414aa09c90f6d8576c17b60b1b064d8266c1276) (ReplayFast.packedGroup 6 0x17e311d78320c3b8628949f37c341c2e0e0b1b0b4d87b6c2cb63a7c9937c264c58de08751dd74b1be3fc6099305068eeba70df0ae30efe87b0c675d206f8bc487f8c3ada0d53190182722775f0bed0ac187932675f1695185148ebe1a3a17e31b5787c4c2fd6081b045987acc3dd617ab1d5e8338a6d5f0d1d0bf185c0c3ea6179d13178338a795f080105c482ac43d6209449c57c5c1c665e169b04e88fcbe2cb61f309797c2cec745e0c9b0ee88296c3e61332f868385c1c1636169b0b2d87cc411621dd119ea4c4be1a5223bd04584f8be2c661ebe9717c319419c5362f9c5a85f8a4c5f3ad10ed54e8be2f12093b059d82c6c19360d1b0f6d8296c5b7a09c89417c5e241a8e1747046382c6c1936099b042d8226c17b61f3116de8cc025b9f1f7905e88236414aa0c050f5d82c6c10b61f310ef0879dc759f1fb70bdb8c33a659f0b890fff87bb42d520ba90b1a4933e5a9e09f09c67c7a3c5c821fb69867c295417a208d9060287aec13760b1b0f8d8216c2e362b230f984b53e17120ca910a44953e10020d1d0bf18f2ac6aee1ea704eb8217c3c020b01064e87a74631e0ad5041a823a41ad23d7105f985fcc181608b30559876cc3dd61f0b050d82b8c19c6298f059187c4c2b860b6505974a63e612a1f5898c7cfa3c12ca17ae9f47c5f8c51ee360f057187bac13d615eb0ef5822cc15661eb304d985c2c2fd6166b04e582dac10e617d905ac82d942b2a3e390597858d457020a15060a87c4c48ba0a831890823846f8608429b07c5f642fc60b6505978570c65ee159518fb8338c3dd609eb0af5822cc15661eb304a5856ac2fd61e1b0b358272c16d61f130b1a82a0c62421ed3116d8210a63ef17e3059185f143e2617eb045985bcc2d96365a997bc5f8c16b2245b0f858338c15660b2318f84a3de2fc61605048282d6448b61f0b05b282b8c19c60ab3059782c8c3fd626289abbc347453ce0ae30f75827ac2bd61deb05f5822cc15661eb304d9876cc3e66167305f985c2c3d16084b051582cac2b561dab0bf58786c14161e4b04d5831ac2cd609cb0f9582dac10e61df3155b87d9c3e6e169d1eca8f5c42c0a0905122d4aade6c6e3537199b87a14496e342b145b492de2c0a090513354a2de10022b371f0d899ac7cfa1fb111528ecde3f820a80959bcc99c6ecd3337840082e24156216b104444d4de2baa2137139d8335c3cca1f56909bc7a147ae21e4510334d8de1a3a2de7164b85c743e7a1f99065e82af414b21e5916ab8210c2c862fd706338f5c25faf080105c485f8c3ffe3ad705408ce5c188208890ae287dc42de216350ba48214c3c2a1f130b018c36c3da53ad7840082e242fc61fff0500831247c5623570f8982e543da61635060a8580c199a08cd05a6823845bda0aec91abcae042d8a297c96abc3414106a0cd504ea8319c10020b890bf187ffc1502339706208b6c411121f710b7885d2411a2302b13cb87c4c2dda1f930b3687e0c732a16cc93cbc5f8c102635970f694ce5e17123169054482ec47f913597840082e243ffe0c41044487dc42de21749046882bb460561e6d05a687e0c1a1a158c964bc34742f3a20970b0282414106a245a904bc20042fc617d9160b8f5c448b60c5916ec85654454a16410630858d4188217dd044482ff449e217c50fb887c4c54120a831890833443d1a1ed2960bc2004171217e304088304412023e2b05ac8a8242b2a22950f898ae042c2a0b0905a24f79e3ffa17b896f3c200417120ab10f588a4aa53cf3a5b12c3830dc100220a711738f6547f0e0b6b0fe08c65245cf080117d38819c64ce37671eb887fcc59da1eb30fe08798449693767840088d9c3f821e211ac6830e246cf08011f33822cc191627810f308807415023ead0fac4f99e10021f330b8582a043eb21e6114724c99e10020d1d065e8dd2410b20ce30540877ac3cc2242c9033c329c3cca08a697d3c20042b861dc31d9589e043f821e611ad38dd245b3135a7840082e241a3a17e30bce82eac2f56086b055987acc3b661f0b040d856cc3eb21f1305408cda43f2a081106088e022414f17990fcc8fe1c664e15c30ee18aeac567533279c1382b542ed20d691f13822cc191627810f308b09c73c13e2784258252c708e168505918338c184a1deb0684890b2584f0c8b13c085d84174d3827840082e241a3a17e31da387f8418220a0104248db1c19c617c5059187714708e08b30b7985b2c11121635107485e4c467936c7868e85f8c3dd609eb0af5822cc15661eb30ed58e11c171608cb04e585e7410260b950b1a85b746f913b4784008a51c19c61eeb0ef5822cc13661f330b458b61a528f08010bf185f1416461dc51c23822cc2de616cb0544858d43cc2179305408911e5f6a1f129c23c34742fc61dab0bf5883ca7f0f08010fb38f65412d60b6b045987acc3e660a8b16c3c2a043cc2278092c3ce7ec7c563e1b18958ba1c16ca16ae9743c3474690e3d7105f9822cc3dd60ce3065e82c8c45e534878400834746c0e0cbd0be282c8c660e38f1062c8a3945bb20c4104444cc1e10020d1d0bf189c6c138616dd0f898b2243fd61fc1055987c2c16b13607868e85f8c19c61eeb04f5857ac11660ab30f5985fac19d609cb05b58cfec172a15950f898916c3b261f3d04214cfee2fc616350bc987c4c4fd62c0905e14e7ee10020b89068e85f8c2b861dc3106d8aeac567623bb183d87cf4197a2f8912b88892461e21643067187bac13d615eb0ef5899ac11660ab30f59826cc2cb217eb0f0d859ac139608730f8987e542c6a1ed3050a83054188a16030b4482224199a08cd0b58856a411c20a010ba44c1ee10020d1d0bce82eac15661f0b06ac85d643f82257891ddc20041a3a0ad50aea89cec697608b30f758338c197a179d05d585eac15661eb30f8587fcc2eb209011eb84d2ee10020b8905f985c2c7ae208110608824046ad20958939dc20045bb60b88959dc200417120d1d0bf18b8ac3e260b9505918338c3dd609eb0af5822cc15661eb305f98252c11560cab0ad5876ac3c36)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e6d0f2157f863d9a38af0f0e53f863e665e610b5955f8610020b89068e85f8c3ffe16330f2189a5445d2096b06b582dac11660ab30f5987ccc2ce60af305f98582c3d16178b0455832ac2b561dab0575833cc14160b8b04d5833ac2c36082b0af582734eec2179d05ee8577414ea1e751fd485d8c150217d5046a87b542cca0c650bd2824841a4216210fba833d410e271010ed1879b46c5e08d3055c9a402eec30801068e82bd4117a0a8106718b8bc1a8217410fa085f5411aa1ed50b3285e9410f20cb92940555861a3a0bfd0f6e85b743fea60812530525862fc61f1311d787d4c18ca0bc30bb15798611661eb304b58206cb8c15661855987acc19d615eb0bb18b8bcb6014a618be5820ac11661eb30bf582dacb8c327350b215b186100217fd053a8310c17ea098d04108223410820a80a430c20049f4215f5041085dd415020c0d0420822329f43080105c482fd42c820a810be082f043f8216bd28d08568c179a32cf368087db4121a160d0ba48ba043f720a530b8c82ae4148a09f9056a858a2a34366a104fc8c0b43f8a0ab91ff787ee43f0a170d052959a8617121d950aca85d24157216910fdc5ca8610020d1d0bf1858ccc782171d1ba48ffb4a782081314e18e70c11660bf30f4585e2c19960a2b0595856acba42173d059e8338c13d615eb0ef582acc3d6609b30ee582dac18561e4305fa8200c2c821574ae90c200417120d1d0bf18590c1ad60b6b0bb582acc3d6609b3053982c2c17161dcb0695820ac2bd615cb067182b8c117a1723065e87c8c3b2615c305c982fd42c821575054085c6417825fc13c108ba047fde1691129c5e08617120cb90b7c831543f120ba90f4882e34181a0c8cafe0c2e243ffe163504fc8ffbc97820c8d060682e342d5216eca5e0c2e243b921e90a9e0cbe24783d63c1868e85f8ced02698104098bb0c4f8659c132e0c5e74475e37430ed55670610020d1d0bf18fea4fa8216dd0ffe8277415c61eeb04f5857ac3bd6347f045982acc3d6609b30f9982bcc2e16084b05e5822ac19561e4b04658272c16d60c2b16d88ffb4139a1643189082fd415a61f53041082a042dea0b59062085f34f68224cf05a28dfb2f6830b8939a08dfb43de22c22b9a0c2e243d0a09f106a296e02fa830801068e85f8c3c86318904b5835ac16d6176b1ff6822cc15661eb304d9859cc2e161e8b0bc582f2c14560b2b0ed582e2c11960d2b04d5820ac2bd615cb147782fd419c60ae3041087d4c11a60d23059187774150216f50bac82104a7026b810546820343b1a57811c618e7a455d21e15065c55e0617120ab904688f79cb7031f89058a5ae0617121fff0514855b2a7030b890fff858d4458a0cb918489e6043b1a080d054682f242ad9798185c482aa411a16981868e85f8c3e2639c30459876ac708e179d05718c74472417681868e85fac103608b30f59825ac3dd617ab19f88790aa5030b89068e85f8c3ffe171d0bba823d4117a22a90ef885d8c15a20bc305c98204c2c520ced2480582062fc617cb0615822cc136617eb0ef587c4c3ea61762a380c22f4f60317632d80c764c17856b01868e85f8c2e3a0bfd0b6e85bd43e260d230bb15b4061002164304b5822cc3e660b2b054082f042b19690192e4924062f521748b880c2e242fc61fff04098294c3b46096d1fe087e243dd9560185c4834742fc61fff0bce855d42d7a0b63049185c8c3e2608030529859b42c1a17490ac68ab82c8030a553800510061a3a1ff51d0685fd2d003179d0b8187c4ae0031715044c8a10ac0030801068e87fd42fea282106a085e742c62173d0fb9897a42c852dff973f8598443fe08b305f98d9544dfd21ff8be5825ac738628211e0f49bfe1a3a17e30ed589dfc3fea082b061587acc13660b6b0ef58590c19c60ae30fa982cf4708d277f8400834747f520d410bce858c416e61f730f59876cc10561f6b0bfa85cf42c852e7f868e85f8c557a38bd05718790c2c861d930b6e88eba68ff1eeb0af5822cc3d661dab0bf582dac5f7f2f3f0b214defe163a1fe304fe857f43ff133bf868e85f8c457e1f1305518dafc737f179d05d582acc3e160d4b175fc2d642c4936bf8bfe829d43c8622e90b308e2f2457f0d1d0bf58206c11661eb304b585eac61a130bf8bf682872417f179d0b818590a5e7f0d1d0bf18320c3e061f131c9085e72467f1f39064c832842f01353f864d82cec4ce9393f858e8f0fc3fc5313f8bc48311c687e2f50971fc2c743fc60be30af1826f4198615d304b14f0fe11860cc30af14d0fe2f12164704a38326c13360b070b6d8787418d2158893efc9a7c3e253bdf9590822e257bf32c10ec44cf7e1936164691efc5e24163a1e5d04ae877fc19ee173304d688d041936089b066d856243b12347d162f8216c2cb60b1b0b4d87b6c2e0e395d04e44c37e1a1e1e9f1baf8bd7e2e661ebe9bafc7afc64be3f41064d8226c1676084f06008997c192a2c9f0f98822c4493a16790bc0822841a71265f912f8b17c6faa1d76992fc26b43aed225f8ebb826b4473d2c5f8bc4878a4625d245f85c485f8c17ea17cb045982fcc195617eb0ba487c4c3de20aa3041648e7e2f123f411bea89374193609c91c8e8336c3db61589174fc2c6c10b6347c934fc200c3c853a9f8bc48df542b1209291a3e8b27e3fc6165b1b2885a6c1aa632d0984fc326c150e2b209f8fc3004163a085b052d82c6c19360d1b044382cec3e7208b9054c832642eba09d90bc04847e11360b3b0f9c822e419b22dfc9d0fc32b42e5a0b76990fc2ed42f6a0bf49e0fc8ebc2c852c1f868e85f8c1a860b4305ff8238c2c663ba89ff7c20041712087905dc87f8415712bef9901856d47f1a0afb0f6885a6c7e5d25ef86838be047cdd29ef8f8d85c6a63df1e43055c8d8a412d52eef8b118578a6ddf3e6f1b018247455df085b1ee0881ba45df0d1d1c7782b8c19c61dc310e84e3be41de0d1c9477c34745f2620ef8b3e821f42f392f6f999b8295a6edf0c01058e87f8c17a21f31042d82c6c3df615fb06a38c9ba72df) (ReplayFast.packedGroup 6 0x1f18b494c5f8c2e4609230f898564c3fc61faf046f828242b121f5b066d82c6c1936080706a382c1c132615ed0f2a878741a5a1f8d1d05570a62efe172304df827b4bfc20cdf2a248265af0530d63059f85f8cfd126d492a8487c4c2b2668c937a490724a59267c939a485622cf930c010bc48328417e209c90694824a4db920c9b059d82a1cbb932b210f9c5b7263fc60cfb058385d1c2b6a3f91050e5e72610020d1d059e822f494c20bf50b2085fd283931fff3364878f42d46638923c497d243b7d66c98fff99024cd12083ead64c216c7e3e0b1b04438ac82a5930c01058e918243bc615e3041e85df456426389044385e0416361d873ba45a3263db615db058d8326c188e40c9a7a499fc2fe931d892fa4d8a242b116f49b9a4876229e93177d0ef15dd263ce21622aba4c30042f1209c90f04829c416b629ef0bc05cd263eb616db058d8266c110e094717705b52618020d1d2ac4878f4167a08bd33f88590c94c20c9b052d8576c19f60907058398e248f121d890ac49912494921781040487ebc194e5448a524c5e243f020a7104e485fc43f5e0ca71c5e5b1263ffe0b670b6f9512643c217f4b224c30042f121fff202485e0414e24c8904e485fc412dd4049860085e243e420bf10404827241a2e1e29059851e26163a1f5b0b6d82c6c1336088704a396fc2c7130b1d068d87a6c1636099b062385a1cb7e15589868e85f8c2f3a1dab05d5822cc1566096b0b758590c3ea609a2bf44c34742b664fe10ed982cf44a9956898bf899822cd130d1d0bf1954242d461f130bce8200c41aa1daab144c30042f120c093b0457226cc121780b644cb0443e254c898bc487f8c3b12158905388272410d20c690ada82874a1130d5305b6582261a3a17eb040d822cc3d66096b0bd58eaf42c85670985c485e242fc61fe30f898d9542b26085304c9858d4132a1d950fe985d243fda36acaa84c2a8c19466408a284c30042f120d470ba38231c16360c9b04cd87d6c11360bdb0ec485624ec1317810ff89982614e209c8a304c3004188e1e4704a382c6c2d36099b068d8221c2e7616db0bc08ef7c13821d88aa04ca7b410716409868e85f8c2f3a70090ed587d4c6e857009868e85e743d46341905d55ffc63e460b3f37f8d6bc42fc54ff18b918348ce0e157f1860485e02cfe30b1d05438591cb7e3175d0ef1820f42bc573f18bae82c6c110d63f184f69a7c287e30b1d059d82a1c2c8e6ef1159085d7418c61de2a2f8c789411aa0a24acf8c2c6c3eb569f19c1585e2413da3055060487fc469fa09c8af78c5a8c3f996ef1858e8ef7c5642163d05f159bc613da5fe0a378c2d8411d21f08ad78dc1c410265370a578c5e241a3a1fe3363882f942fca1fe505538303c15de0a1f0b0f8347c2e3e15b50b1987dec19f60b1b064d829ec110e0b3b31b895dc42e3a6970abb8c5f8ce0e2081329b89cdc4c8226a713a385cdc62ffa15eea9b8d97041a396371858e859942f4a0c652538829dc175e0d2f0bae8fd543db2080906525a5c6163a1e3d0bae929c46e9253c137388200c2bdd6e71868e8790c16d61eb30af58338c117a26953538c8784e5414a718b3285e9418ca0a7705d7834bc552a3f54b638c319c98e31e9f30385d1c652ea1e431174825acafc208b305f9901c290e308030f895c1c6ed026980a838c206c3e256071845f93ec280e308011b2a8e2f41a821630a7d8c34743d7e163326489ae44956217eb040d822cc3d66096b047587bac2d6617ab0b218b6c443c20b03335885e74ed021ffd0bd283194197e16bf0687875dc2d2e084f063787cbc3d9a2dcf172059ac61a3a17e30b8e9b2c4167a7b00a558c3474e6a2171d2fa8924c4d9627a312a585b2c618ca76311ba488782a9630801068e85f8cb262173d0f9e82cf42e061f130ec98300c2ec61eeb0ef5822cc13661f3304258252c185621e10b4282fd4142e08570bcb8245c3c2e16170b209c00415020995052a85f043c4a0d16ac98d3f8443c21696a498c5f44ec627a312b18857dc17a21ecd0f988d4fc14b5763186329ca82ac637a313ae885e94e5417a31840085f8c6822088325308590c12d60d6b05b5822cc15661eb30f4585e2c2b560a6b0f0d833ac2bd673d1060187c4c12461f950f6995f4417ea16bd0b208ecdaafa30b89068e87ffc157a08f51b17876a415d973d18bf1832e4b6020d1d0bb182b8c197a08d5057c5d7461a3a17e32d6882cf42e061f130ac98200c3b260c030f6685d8ce0a21eeb045987ccc5b620a3f1bb785d3c719e1f4ead68d29849fc2164304b5835ac16d608b3055987acc14d61dcb0675857acb1a20d1d238085f8ab1a308010bf182fd42c820a810fe085af4124621b8afa8c20042eea1f0325308590c17ea096b0b20822ccda020a2b1b705cd4610020d1d0bf19be4494c24fe10b218ffb412d60b6b045987acc2e161e8b0bc582f2c3b5615eb0bce87b7417fa16dd0ffe82fd43e2617630571832e410420b23066983194d6023091065f85afc1a1e084f063787cbcc80215ceaa28ce2bc12396451850b8215c2f2e09170f0b89d0c2c2d7051851782dbc1a9e09af052a85c5457dd6f91bbc885ff42fbd7791868e85e743b5608b3047587bacab216b91868e95584952245910bce876ac1166096b047587bac2c865591a4b08200c2fbd4591868e85f8cfd224a610b2185fd41ad60b6b045e95982fd230d1d0bf185cf4167a17030bfa87c4c18561d9304d9877ac2ec54a918bf58206c11661eb30be5825ac2f566c91a2008590a992364110f21825ac1ad60b6b045982acc3d660bf30b0582cac2b561dab053585fac17161dcb0b0d820acd62257e11b2a9800471796b118400920445b621d77065f85afc1a1e1697395085f5411aa1ed50bd28319418de1f2f3b0882084150208410520821e4109e2bbd0b8a8a00c5c81761184008347417ea1641054082f042f821fc1210885e7414ea17dea108c34742e3a560105818dd842b9e1ecd16e7590463e6616b3045987acc12d67fe0a408c87842cc216b31c5e87accffc3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f57045792bc42e5d4385a2c282f5418ca092f0fab822bc2e5e08a7263851616bd0a0b3f0ef78e4f4aef20c37203c8564c95e258f936e457a16167e393d3342830dc3bde6c70b342c5cbc2ebe1dc30bfe89ea2d50b0801060082e241a3a17e306a69a5e4533a091d1bc88b17c2b6a1781068385c1c1936099536bc877041636169b05438dd042b121edb0abd857ec2cb60b71060487c841542610526fc977e42f4a08a3196e87bac1166094b0655876ac184a16250bce857943d620abd2f7882eb4727a5c04b082c3474163a171d0fae85d749bf25df90bd28228c65ba1eeb045985c2c12961625110885d543ef217d905ac57016e80a0ba705668771ae80b0b89068e85f8c9bf217a52efc8228c65ba1eeb0af5822cc3d660bf304258252c19561dab0bf58272c2e920c250b1285e742d0a0abd041685aa411da2b810f89577e611be0acd0f4b537e63f5e0acd2024557e63b6e0b1f05ff82a3c1abe41f906a68b17c18ae0ccd049f507e6d9520d05062b9bbe63d9a2c5ea77cc296c2d760cfb0598825e42bf215b4ad7cd8be4139249b910de85614527962f98ff187b6c17b60b1b04cd8341c118e1e1d048e82fb462a178f9a57887d7ab1f30c9b365485d7cbef20ce32bbc857ac10063eecafbcc5e9418ca74a911c085cbaaef353c137f859de62c2e0a03054b5ede618020809065087fe42ea9737986008346c1ab6178104049f1e42ea96d798ff187d6c19b630a1058d8326c2fa60d471efe5a5e62f120cfb0b7d8326c13360cdb0f838af7abcf31789049485ca4713976798bc4936e419366dc9069494ee43b116a798bc499fc48f120c9b0ec4834a4db917c798600876242b1262892ba4911e43e421ff8a23cc300419421e08ac3cc590c3da62b3504b55c1e61a361edb10de8272280f31e23047298224197e65b8a7dcc5e242b121f5b058d87b6c17f6080704e4857343bda1e2ca9dcc236c2db61f1b04cd82e1c128e2eeea6dcc5e1c2c8e2eeeaadcc7b3447bd65b9aacc82cd4116a6859059f946e293731d89399c85622a373173f060082c743ffe52b9050c878643e1e1733160085a3c168e58a90f8d85fdc2cf60aa4a95cdeb64e272173304998b0041a8e0b470ba38231c16361f1b064d8266c3eb6167b04238226c17760bdb0ec485624c51273392d9c831fcc952176ea39cc86f42ce209c8ad9cd62a4a672172305375cce68bb21788a99cc34742fc6179d37f8876ac18ca08b304b58790c2c861f530f898300ce4b22381212c5c4e61a3a17e30fff980e43dfe58a904b7948e42f3a1dab0459825ac3c8616430fa987c4c1006083ea91cc5f8c3fc61fff0b918248c3b7e1f1305048564c2b121f5b058d82fec100e0d4704c98274c7d8560398bc487f8c3ffe0d630699878cc13260d470ba38231c16360c9b04cd87d6c1276089b054382f6c3b1215893144876fcf3b216a304b791766ad123740bcecc34742fc61fff0bce956243b565509045987c4c12d61e4306018293cadb30c011def8ac84467d7ad98fff92b645ebe1f3ea56cc34742fc60d632c549cd64167a08bd0b918248c2c864a610f899d46412662c010f5682d1c2e8e08df0b33829bc3e360c9b3ce485fd49922167b04238226c177638bd3b188300cc4b17359868e85f8c3ffe179d37f8876ac17560c65045982acc12d616eb0f218590c3ea61f130ed18300c10061dcd041f824cc58020b470ba387c6c1936167b04238226c17766259392cc563c577a1e2eb12cd916484b30c0104c28263c6a462e3d0b6c8a5742f016459bc2c820247ea9785984d285b647af96859858e85f8c3fc61fff0b618324c3dce157f0b7f85ccc2ffe58a905b794e643d5a1ddf043f932441a465a98a9ccd36642e46087f05048562464aa16a4a6ccc3474dd3217e2aaccc3474163a17e30ff187ffcb6320b5d05618324c2afe16ff238c92a64dd33179d0ed5822cc12d61e430b2187d4cb5331f130401878fa953378991c9f85ffcb152172305b7821fc141215890fad82c6c100e09ed0f165e2661802178906238251c1636099b068d87b6c2db61d890ac498a2410fe16a3225482dba8e3309ad25788777ab6331fff310c85cfc167e6d190b1387c3c135a60710f075b4663ffe55190f9f5d4663ffe1f3eaa8cc34742fc61fe30f56826b4d9524af12c5487ebc11be0d230b9191fa43e26179d0b978564c3b5608b304b58790c1806178f0b8a90aa4577962198bc487f8c3ffe6be90ad687eb410da0b0f0b3f82874160e0c9b066d8591c2b127be90f3782824470215bf065791fa43efe55890f1e99fc28fd30c6527f85efa6b15240c90fbf5afa61a1e1fff3c14956a416ce0a7f0f7f9fa24b152096f22f487ffccdd216dea2f4c5e243ffe17f10504876fc2e464ff1063282abc47020c9b0aed833ec2e8e40e904e459ba610020c010bc4856243eb608db066d82c6c3e360c9b068d87b6c3b760a7b04438351c2b360cfb27348272481d279c921b482a0414e2353ca074c34742fc61fe30fff85e74dfe21dab0632822cc155e096b0f8a8590c2b6a1f530f2a9b22286d30801060083474163a1fff0f1e82cf4117a79c90bae9298417ea6c490540831d43b2e1dc119ea85e04133215c0a734c20041a3a17e30ff187ffc115216550b52826942b6a09850ecc82054112a171504c98293c2ea61f1306018790c12d60d6b05b5822cc15661eb3057982fcc2c160b2b0ad5876ac14d61dcb0b0d820ac2f3a0b3d045e85c8cdce279c905fa85fd42be217d5046a82a0417825600aad4c34742fc668a90bce876ac1166096b0f218590c3ea66ca92c549d2a4167e17e30ff192bc43e266ff10ac98300c18ca178f0b9785c54470242a9864d833ec2e8e22d4b654c5dfc95e20bdeba54c7ebc2cde4af0b254d9a24127d44a98bf882024b91158a98bd29ffc2d1530d1d059e822f42c86096b05b5822cc3d661f3304159aca4b8524af1299487c8c17bd5b2984cc85e02d6530b8906a492bc4174d5329ae1492bc4d2520bdebe94c2004a81229ed0fd2858c43fb20a3104a08bbb41122) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb0f4d876242b1215b5050e98a242f021db10b38878a416e21f210404826542eda2e3f062687704166217550f618594cf6f21f790b5c85de42fb20919223a991d42fd2081905fb877dc3b4a0d450fe2951d655a2164ab23ac22fc9f694475868e85f8c168617430fa1875bc3d5e1fbf0be68769419566fb5903e835129f6b0c67061b820041a3a43b505da85ed43ede159f0bd787c7c48be099ea1dac2cfc3bde5db58f9785a5cab6a1da50637556d62fc61f5f0637834fc2fbe33bf0b51906d43e2617032c3c506d61a3a17eb0ff5822cc1566096b05558590c2e7a082cbd5ac34742fc622bf0f8982a8cf3aa1eb305b58790c2ffa39beb65ac2c743f3a4e35346a85f0c3ada71350ada94cd42bc6478933f88311c2b120c9b058d8576c117615bb05bd82c1c2d8e0a1d19d7831343c0616b939bc54cd69daa2be105a989ed4198e0ac70b6382c6c3e360c9b0f6d87e1c11b649b92f6a87622e26b08fb067d87c6c19360ac70b238af84675d4e358bc487f8c11266a790ee98574c2b6a0cfb0b7d8326c13360cdb0f83876241a520a1cb61ac5e24d2f215b536bc876241a523791064d9a0d616760a8738ea5c0d62b6a50358fbd833ec16360c9b044392752dfab0d1b0f4d82c6c1336093b23eac5a1ccaa97bd586008311c2c8e0947058d8326c13360d1b052d85b6c2f0222d105985d75615b616db0b4d8266ceaa979d5844582d2c5d7d69d5a8ea85f8a93ab0b3b38eac591ccaa951d58b5993f843d660c83283857b562b12628904b153b5618020c4704a382c6c13360d1b0fc385b6c2f02158906048202412c542d5858e87f8c132668d506a385d1c3f3a0b1b064d8761c79b958d58f9082cc2d1ab0c010ff18264c1a8e0b470ba382c6c3e360c9b0fad8211c1136374133f885624afe20962b5aac7ffcf08a16deb9aac7624a6ab1f5b056d85b6c1636169b04cd8221ceaab173b04a399556163a2b2137788778c3e7217bd0bae5c55610020c01068e82c743ffe68450ec487d6c11b60cdb056d82c6c3e360c9b0b4d8346c3e761dbb04438351c2f361fdb055d821ec130e0b8705638296c19f60b070b9d856d4132a57e505ea87b54c52a17a506329ca5411fe0aff05b382cdc2e1e081f0bcf829fc12de0aaf052a87ae42f9e3f43052796a54729a4695048c87a642d32175d0bc0878f43b82179d1fac87ff43c8616df06b59d1c41566084105c5821e28d2b0d39049285d12b52b1fff06a69b114107d7295b6bc835348529629585479c192852b0d1d0bf185e9418ca42150f94834448e2a571506a182d0c3ade1eaf0bb1829542bd61eb90f598fd0c2c7e0b6b161a8253aae2b090f3a8a9b8528e2b0b890bf1877943b5e092f052a87ae47e861d8f04f79745614061e43166287ee2ea2b0b890bf1876b42f5a166f0457829543d723f43062787f7c822b0a030f219e69419196e15840083474a82a0bb50fda85ebc165e0a55064f87ae4cb4a3f43050182e3a842b1fe30eb68264c3caa15851cea878baa82b1f29061b92bc4c02a5b8516de83144e9520a55146158056180216810f6085cbc43aa15850492834e2afcb090f383290f94ea317be5858e87f8c3b060b7904bc8254c693963e58afc87ae287cb6d7906a69e5942c0a1e05068299314884a4c25211293594ddca1f293f729eb94162e17910ec75fb961a4e17910ee35bb963fc61d6d04c9835543d7257a50f475eb96163a1d830f9482874db920d110bb68564cc1ca0ae30f6182d4c91ca1e8f0b0b8340c67aa0a3d066c834e291cb0b1d0f3c8780c7d2960e58bf187ffc3dd609eb0af5822cc15661eb3051585fac1a5609ab05b587c4cbaca1f830641830342ada0c8caeb2c5ff417064bc4a6b2c2b3c3e2e0b8f1a8093694165d79658b4f834742fc6586506a187d0c3c2609130b7385adc18262c1f0571877f43dd609eb0af5822cc15661eb30f9982fcc11960b733c3287ca4854a094f0bc89f2943f2e0b153d225e196814a62a4ac32c77bc167e5e24a432db2443c8570658fff876dc163e0bff0f7f8357cdaf20d4d39d29b2a2af4b1789058e8760c3ada0b2920528d27412f173a58ff1858143c0a0d050b1782d3c904a0c56a6d2d0914a18a169f2cd2596963c86088d3cd2cd3a41ad559a5868e85f8cdc4a672506a187d0c3c2609130b7385adc583e0ae30efe87bac2bd608b30f5987ccc17e60b733e5298a96129e42a58501858faf94b08010600902943e520d110fc885e442f021f970ee08d954150216310620829047cf940a58bc487f8c3ada0b2904c982de41aaa1eb8b392c5f8cfc4a17130f33878dc3cfe56450f75857ac3bd608b30f59826cc3e661dab05b5830ac3c8616430fef85ff414063761066f9309443c24400bf12c77bcbc4b0c373c7c5b8963fc616050f028341413aa64c5221293094844a5025058b8763c904a08cea112c7f8c185e094f241287e5a984b1fe304cb8313c904a0bcea212c7f8c2c9e1fcf05cb920961aaa1791105a540962f1265c52ee282ca4143a6dc90bb68564c475e4bc50459825ac3dd6386f0fc152f161a3a17e30ed585fac3c3629490bce577163fc61f290eb68264c1aaa15ceb2e2c7f8c3b8617fd057187bac13d615eb045982acc3d660a2b0695826ac16d61f83356287ca414da1d6d1a618bae2d58b080105c485e243ffe0d1105949b7242b26396f0ab68323414220c0cb262d63143e522151054b563163fc61d6d04c983554139d50c58ff187ffc11fe0aff059b8207c2f3e0a7f26a2858143c0a0d050be78293c3b2e0d550bc882cc413261f290afc8254c16f14d458fff959143dd615eb045987acc3b560b6b0f218590c828a17fd041f505163fc61fff2bbc8dd842b2620510be75591615c60ce30ee1901e2f48b1eeb0af5822cc3d660bf304e58d9542c6942458fff83534daf21f3eb622c7ffc199a1d97045887cc413a233d4bc22c7ffc119a083eb422c5e243ffe0a710b38834a4bf0a1f3ebfc2c326c9df15f85aafc8243c117e0abf0b4f9aa14ddf24384bdc2c24641a715b8585ea83194125e) (ReplayFast.packedGroup 6 0x443d05a287cba887b164b045985fac3bde0b3f139a5c0f62f121fe30b9485a54606a0a1cafeed79e4d8696fdd86a695f74d6a977dd8fe18264aafbb5e7934bc9b0d42b6a6d790ec48b17c18ae0acd05ef58f762f121fe330ee824a42e5216950ec487d6c19b60b1b064d8351c160e09933a8c82fb4143961ddacd691274edba5edd869f9bb763d7e172d0faf5db76d4ba46dd216e856d28dbb0cfb29ce8326c14e20cdb0ec45cb762fc61f1319b48bd0a85bb17890ff19797411260d5525ce87e0414e21d890fad8236c19b60b1b0f8d8326c3e760abb04c387ae4ea326d7936e48353414da0b293df2877bc117e0abf059f8573c2c0a4acd0f668243c2d3e080118088bdd42ebe0c970beb85e3c152235f51b2a8fd6414060bc114ba830c2bcbb1fe30fff8264c84ba0a710ec48336c19360b07342e5a9761a8e4509058d83024c4bb1f5b0ac4509763fc6485d0ac487d6c19b60b1b064d8351c160e09930fff9a176ec1a1f3ea42ec30042f121fff060485e041a360b1b0fad8341c3b120d2918da87cfa8f3b0d1d0bf18350c16861f62a5cec7f8c3ba67d9ca9cec30043ef622c1067d5f67618021fe330ce856243eb60cdb058d8326c1a360807067d85e042b6a17d3127458676180217890fff830242f020d1b058d9ca743eb60d070616876241a520a1d0f9f5ca7618021fe3304e82c6c3eb61f7b0ac4856d4181217d33c4e85e02893b4d1d3a8c5e2762e360a9b0f8d85a6c180e1ffb14da5827618020d1b05fd8201c2f0215cd0604824b2ae3b0887054385a1c16360c9b04cd87d6c2bb61e9b3fa458c763fc60cdb23c48326c3ba63e50a68edb0d41a9a6acd388e59476157e1def045f85a5c18ce20310ae75c4763fc66cb53266830049b5a15930eb69b9b416e2588d0f669c7b4d43a0d05064b5a8762fb20c970f8f8583c2fae0cdf0aef85bbcccda0d1d058e85f8c2d3a1e3d0bae8221c163608df0fad87dec1a0e706d0ec4856d4143a08090b38826542eda1faf0b97876942d4675ed0459825ac2c8617030f9e87c4c2c4a382d0ff55d7b61a3a17e304a585fac3c3616250f8987cf43da571ed8b4b834142fb20c370b4f82afc3bde0b3f045f85a5c18ce090f060082c74ccda20310f1e8573c2eba4fad04438321c150e1dc104048328416361f1b064d85f7cac1a0c6f0fad824ec1a0e084704e38576c2e8e1f2f0ed287624143a09630ed883134f70a08013cb682a0443c21f110b3a82304176617b3045982acc17e61d732a065e5b63e6616b3320893f8411661eb30b8185b2c3fe6081b33845b9b6163a158932069cfc43eb5666d85b885a3494da15df0b77911b294db0abf0ef785f7c117e0c6710189d1b42b9e1dc127d65d1b6c8da21e13dd6591b6595a0d1ca236c7b7ce0da08092036958342e5d706d860085e048c126fd4a036c770410121faf0ed29f4329f5b0c010bc09b0341a360a5514915eeb610020a81139687c444d5a083105b48d9542da217f336d6c2acc3ce54dad8ff18264c85aa17472b068326c6e8159ad8bc482c743fc671553a8c96b342c0a1e05048283414106a0cd504ea82f54d86a6acd365a962b4188e164704a382c6c1936099b044385b6c2eba1d890f1e834a4db9208933e16562b63d9a0c0105c482c74506216170ee38265c2fce0b1717089bf542f021dc1066c988b4a45a175d346a8221c190e0a870eb682c6c3e360c9b050e87d6c127608470aed8cc8c2eda1d890ac4834e414aa1db10b3898a2416e20919171f8245c3d86168d05a28592c1166167305f98582cfd99522d8f1e980b2c45b4e3505d193d22f85b602d06238791c128e0b1b0b4d8266c3d9a0d1b044385cec2db616172b6c85622c05b0c0105c485e24bd9a640d05b887b34182e1dc704cb85f9c162e2e110bbe9bf54ddea1de30bc085a6c3c460c630ee082b6c1a2e1d893cea834a43d660a1d0b46825cc3fe6090b0bb69fb3615a24900af66c29c43b121f5b056d82c6c2d3608870b9d99552b59b5ccd3566c29c4e6a94acd840082e243fc20a110fd3904541a4d5ccd8ff19b0d41a9a6cb524669933611264e3505d19d9e42ce27354a466d33d43c7a640d05b894fd4167e0c670bc4834742fc6764d05a185d0c3e862e110bbe9bbd42d360adb0eed82bec3c8e1d890ada9bf543bc61671069482654c5120c630f57828743f7e1d6f0bb687694184a17cd0ba5876cc2d55764d8600919341012510ca326c300417120d1d0bf19583485aa15930eb69c6342b3a0b130f9b87c747b2a156f0b57825ac1ad60b6b0fb58769411660ab30f59876cc3e660bf3058582a2c3ee617490eca996342efa6ef50b4d85dec15f61e470ada9bf543bc617550bc08788c3ef21dc13cea59636f31a1ecd05cb5e6366caa7d2914f685e647a59718d861b82e242fc64c8d0f72827942bca1daf0497876942efa6ef50b4d82b6c3c8e1d892a468778c3b621ec30f1182514a8ea0c24a646c5a7c2fb2648caa46cb6441639648d860087b34c11a588d8604827b42f020a1d1f088346ac11b6c0d0ee085df4ddea570d0b4d826544469570d970885df4ddea0a1d0b4d85db42ef60afb0ada85d543ef25db4be86c5f8c2ebe08df0fd788afc5c221f13050e82e541546176d3d5a82a0cb0f1510d8bc0984361a361e9b058d8266c12760c4723ea5d8363ada31b4ab06c7f8c2ce21d890fad8236c16361f1b0edd8351c10f6158504c987f0c11896c0d860085e045b521e08aa06cd9542c61640d860087f8c2b121f5b066d82c6c19360d1b0ecd855ec1a8e0cfb058385e04132615b50eb68287413ea0a4d0f508ab542bb21754a9fac20041a3a0be90bf482064abea0b7129aa85622abeb177d377a85a6c15b60afb0f23876242b1215b50ef1876c43e4a46f505fb5bbd618020a9b0b9d85e0413b21f38a37ac2b6c3c8e1d890ef182f8c2ce21e230f61877dc8be21da537da8252a99eb0801060085e241a3a0b1d0ff185d74d1aa0887064382a1c2d0e15930eb682c6c3e360c9b04cd8216c3eb60cbb0fbd8341c188e09bb0ebd8211c2bb6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x441386008226c16760a870bc08326477bd5013858e87b6c2bb60b1b064d824ec150e77e395908ef7c3e720a99129e5ef8e56422d3cadf1c30042f1279e306aa856d4192a09c90ae885fb43cd20b313d51829e4746165e395909ad8a8bc767fd27215e78e2f121fe304c98cc8c152a095530318272283c715ed06aa85e8c3fa56ee385f8932242f0176e3840196c8c3e2566e38ab982dcc3ee62975045987acc3b661dab041587dacd9217ce3868e9138c94c216430bfa82dac117a2034a271c3474fd22173d134a5a38e2de20a88a471c7c0c2eea158ca871d9c8c580160e385c885e0281c70c01067087b842f016f6386b287d943c5d77638bc487b343c3a0bed0bf69ae8c13916b638ef182f8c163a1fe30bd18218cf7857d63844d89ff4d0696d638bae82e8c1325756392f98ac8aaac73dcd32b1cac8c41826834bcb1d258c56461ecd1ee65258ed06a0c9b14605458e2fc61fbd1e7a8778c3b5617ab06238791c11661eb3058d85a6c3b16098b040d8221c2e760ab90f898ef7c12323f6cb631c32542b694c63b5e187ce2e8c7086b1da69918e3b6644638ad98b6c2f0c708351eb887fccd9461eb30bd58f3d2c0c70c010bc893be416620c99150153e8e2fc60c83056982b442f5147a3866c82b64c7855ba39e7687c5ad74723fd0ff152e8e2c0a1e050682857dc13ee2675050b832542f227f85059d5568e3b060b3b0f438b4d2f34717890aed856ec139209550ae882012c3470c4704a382c6c13360d1b0f6d85b6cfe9156a3b52e8b002cd471e9b15ea85d72f5475ac905c882cc2d547492304aa8cc8ae547095504e454a8e10021ef10b1285ea414420ad0b651c2fccda4608b30bfe8cff2c9471fe30aed82f6c1936099b15c88231cefb950a3ab9187622c1471edb0aed82c6c1936093b06239ec8aee47209d04e455c8e8e721788b391c7b34505d4723859d9ec8e150e6554ad91c7dcc4e5a1db30b8187dac2c8563238b8282a143c2d7d23a9aa9d88c2b116d23868e82fcc3fe608b30f59825ac2f5620beac91c23a42e116923852a83292924717890ff18576c160e174704e48b35414396e23858d8311a9c471d6d04e45d88e2f1217f11e6890fc28c471ecd186f5e88e1a3a17e3067182b8c2dba38470fa987e0a84470a5726119508c3faa7fc2a611c7c242faa0c88aa11c5bcc13e615f3045987acc13661dab05b5830ac90c9602384e482fc42f017fc3851a89cd42fd62aa917b75df0e163a1fe3063187e8cf787175d0be18264ad7870c01058e87b642db263c3ad9485d7287870b1d0b4c87a64db876ef50bae5370ef2860d4d1ba88326c11360cdb05dd879ec3b12158932a1858ccbd867f433b6157b0ea6860acd066685d7aed8717893d61856d449ba2fc2bd61cea7cc7e217892f6e9330c2c1e1edf0f8f8577c2fae0ba72d7c5330e2f120acd05cb87e5c3e2e1dc70bf38305cc5f209c924dc886f42b0a313cbfa1c58143c0a0d0530c194d0c8e863a9f0b4b51d0e2b6a24dd189a8d08c3c2e59430b0b54d0e2f12086904e487b6c1636085b1a3e8325c119a0a96b2a1c2f7c8a8708cd049f5e50e9c861ebeaca1c5e2413921edb058d87d6c3ef61d890ac4856d4d4066202a721c58ccf08576438400834742fc60bb50bda87dbc2b3e085f0f8f82fd494c217cb0415830ac11661eb304d985fac16d61deb12fe5e10e186e0abf048797a0c2c0a1e05068285a5c109e15cf0f668f1546dde376eabc1c2dd4e70567838bf182b8c19c622ef0ae18348c5ad173838400834743dd61deb0459826cc3b560873061582fd42fea1675053a87d842f3a1fc10b9187c0c575161838ec29680c5d3e6450af41c77bcf5065edd0b4f91a0c167e6c70a341c337cf1f17a83b52e98fc418021789268182c6c3eb60cbb0b038341c3b1215890ff883024139215db064d8226c2f021e710b60827042d3e08bf059f87d7c18ce1f2f0bef9180cf60647038f6685a5af6071fe31ef6827b4143a580304a985de4109e0c1505018c7bcbff94d038bc487b6c187609c9058e87fc43bda158927dc87d6c16360bfb040387e1c2b9a162d05de821343cd235e124015180e3fc60b6d1e7e5680ee0f21788b501c5e242fe208d91c4182722c4070c010bc4827243db609db058d87c6c3cb60b5b0eb885a043c1158038b038341c800548038b2a8798ae00709550bf6856d480070a1d3ffed42243fc55ffd854897452dffb0c013df2855e43d820850b3fec5e242fc61f490ae498f7418660a330b19877543faa0c35051a9bf74ea325afd0edb82c7c17fe15ff05478779c1abe177f0f8985fac11661eab05ef93ec43ffe5edd0ee682ab2cdfb0b1d0fee828f411715afdafee99cf4e57a5b7d287e9f3f42dce767cbe7ec2004171217e33b3e87f841022094906a487c4c2fd608b30ab9830c46eb150fd840087c04110216b71e9087d5c2fd6081b045987acc2c9617ab35be56df62ce2567cb5bec5e241a3a0b1d139d8f2bc3d861ddd0bce878f42eba797d0ec4829c412526cb4bcbec7d6c11b60cdb0b6d82c6c3e360c9b04cd8351c158e0b0704a3999f2ecfb427d2b3edd7543b11667d858e87f8ca91a15e30bae9c0f457c2631d19d78264a84fb1789058e876c414e216710694824a4d96a175d0f1e82cfc3bde0c010bf187f8c157e1f130bf587fac103608b3055987acc2c96096b0f3585acc2f561f2f275e87b0c5722548d064d8311c16f60cfb0b639b724163615b5044982d4c1a366e6d0efe85e042d1a0c43040487a0c3ef21754a75ec20041a3a0b4505f485a7c2f3a0d19054087704e0d972bd868e85f8c2b3a1d9d067e82bf41a260b130fb387cdc3dbe0c4304b587dac11661db30f9987dcc817960bd90f0889d2817b1ecd05cb830fc43c21631051887c445dd9673d860085e243fc60887064382a1c2d0e571d058d87c6c1936099b0fad832ec3ef60d070623826ec3af60847045d87a6c3b1215890ed8829c42ce20d290494878a42f020a1d36e4856d410121f210be98b8fc3d86165306269ede42d721779048c82afc117e) (ReplayFast.packedGroup 6 0x752abe95c223417ea6d2b842082084f515752bbdc59a4ac161e097f05bf97e2c3efd692b860082c74d8e209ad2adc9b8ac14320c8f38a55b8aebc964792a715c20041a3a6c610bce85dd43e060bf50621859d43c1a7a8b05e09238a8457702b0472833943d7e482b0ebb5d0aeb056175d056c87fe43d7a1f38ac15c2a64cdfa1d78a415c5994ad15702bb6c5824243d3e4d4b06b18299c9f956fcb8b8a8fd0a9f9748cb0b9f85afc197e50e339e55ef2e19320b910bbc5af2e93260bd523e95cf2e171217890bf192bc48bc616050f02820d419aa0bd50f568573c109e0d3f120187cbccf061eeb2bc1822cc2ce60bf30b058252c2fd61ecd05e88ddbc4bde1f310ac982a5410b61f1319018afbc16360d23052a87b6c18de206f04e4858742b92176d295185d2291970c010bc482c7418320a190b0c82c3c111e0c8f062e85974ab460c9b0aed856ec2e8e2c01257885814974615f704e4825542ba20bf8a6a5c3004163a7b8b28a582864111e0c8f0b47826b4e2971ecd12c85452e3fc65e4b382585a4cab715e4b8bc487f8c192617ff0b99826b4727e0c4705238591c128e0b1b0f8d8326c13360d1b0f6d8256c3c0e0cfb058385b6c99121d893dea95c8c3c521d70b825d7e2c3efe50e33654878148c455f8b8b99826b4fac65035305198434e9e64032bdc5c30042f1209810b088784415ce15e705f385ccc135a7372b6c5c299c3aee2db12029858143c0a0bd5254587a7c1a1e0cbf0b5f8573c3d7e173f042785cccee254e8b860091e8c1639568b96d892a2c3c0a4052bd45c20043ec237cd054052a2e5b6209610f9985accdea608b30f59829d492a60c730495858ac181a6fd2bc45d05cc140a16050f02820d4186a0bd530d99c82c156a09330b9982ccc17de7e0b0b4b830042f121fe33285826c42b6216c9055b856dc2cae09930ef08351cb3e21e88b285c75dc3bc2173f065f8299c3fc616bf06878264c3d3e6722bf05c2424e7e67c0b0eff85ffc17ce1f7f05af85a3c18ae2c01399985d1ae4176c0b04728339497e61d76be05c2edce7e61656b605d4fcc97e61d770400828dc3d7e173f053385afc1a1e1e9f05f7832fc2d2e47d30ef087fd42fea45e3053a859d43d5a6f530540833d41a7d4bf38f5f9cfce8fa67bd2a9f9c28dc1a1e1e9f0b4b832fc17de173f053385afcd3e62b230ae79dc4c109d69f3868d85c6c11360b1b0f8d8326c10b61dfb0aed827ec141a17890ae78213c3d9a0bd11dd785cc466461791395158bce160e7762a179c27b42c597cf38bc487f8c17ca17e50ada5d3ce2f121fe30fd6821b41ace0b0f05cf825fc16fe1597050e8341c160e0b1b064d8346c56466834abb9ca80c166167738b5d9e68c192a179105bc5adce151243730b445cdce16623051341a58dce11b26922a1b9c2004171217b10fd88f9229ae71de129aa82622aae71fe335518287411260d55363182db292e7080105c482bc44b11617394c482a0282e70801068e9014ce0665c73139a85fac103608b30f5985f2c2f561ff50bfa829d42cea179d057a82a02b8e70801068e85f8c93261ff50bfa829d42cea1d7505408588412420cf5069082bd42f3a22bf0ed582eac2f5608b3055987acc12d608eb0f758782c1a961e6b0ff98790c2c860a03040182c0c66d249610f418fb34c81216d30569828dccd6641b330d9c77a42d2d41b385339aacc2e661dff0bff87dfc2e3e5732b359c569411ca0ce536e987bdad56768b3215985e5c10ae15972b9950ace3d9a0cbf265985afc86654cb38bc487f8c3f5a086d063685874ba66164cb459c5e243fc60be50bf287fbc2e2e171f0ada827b42d5a1ecd126155cce86662c010b9985d1c16be168f062b9ccce193667233199c226c56454333868787a7cda655d339f08857eada6750330f5f82e24826617d50bd485d242b92169728999c4ce2d5a0d3ea899cdd44613e5562a099db74c2c4a169723c98eb3c10ed763384008341480a621e121199264cada61ff50bfa859d42c420a80a119c28d44e6a17eb050d822cc3b6615730be58302c2c6217f5064887c4479217033a6a99614aa0671ecd2ce985a5a80670c9b048382c1c97a56fd385c485ff455822711061487a428fa77a93068e5ef4e3fea5893053a9bd4a97a70c010bc489ff4f0a667fd0ac493224c0456dd38bf19624c5b6245933c318200c95221f12ace9c3414186e64d32b698268416c221e12029855dc11ca62d3041b92bc2ada75f531b2a82fcc3fe608b30f5985f2c12d617ab243258b4e1802178904d69e14ce9a609b10ec45d34e18024b930bc45934e146a27350bf58206c11661eb30ab985acc43c20a30a069c311c2d0e65e2afa9d9b8c14616f53868e87ccc2d6615b3045987acc3b66096b0f758206c10d60ce33a4985e7286a76d533ea9da75417fa6410b6a9cb6c4e8a54d538be5820ac94c208b30f59876ac2fd60b6b179f5254e1a3a17e30b8e9294c116617cb04b587bac15c609c30b6e857743f061ff506418911c5b614a538f998b6c4e8a6082b061587acc13660b6b0ef59e88ae8a708010ffa85fd43cea3d34bc29c26b4a6a958538400834743fea17f5053a859d4be254053b2088200c2fc616b3323693f843d661703283851e4e180217890ef0981c4972709ad3eb19828ca06a5355308699ff42b120c9b04e48241c160e6ee2a2c9c790cc822096b14349624a93270d1d0bf185f2c10564a61045987acc3b5617eb05b58790c2ffa080334005ea4e2f96082b0615822cc3d6609b30ed585fac16d61deb06719fc4ce9270d1d0bf182cf4124648710fc15624e10022db10ffa85fd414ea167518d482a02fe277a230bce57c4e3eea4f12b789d9ff49b854f138bba8b702ee2771132d649404c2ba20955059890c4c19360b3b05439ef8c88254313851d856ec19f617472df1856d41a361e9b0b3c82c6c1336093b0b438ef7ae22717892d649404c13920c950bc882cc43da24413064d820ec117616bb067d8561c2e8e6063277c856d41a36610d064c98f94ddca0b1b04d68796c4539)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db30ab98302cdc3570078bf1919ec6caa400785f98302cd94608b30ed9825ac143627deb3fdc55cc3ee608b30ed987dacbf754bfbae9d89ff2e7f71d89159082f8c3bc654fb364d8208c174664a3298d557ee6f221e1d215d85e22f3f71789068d8a67453320b1b063498972c3f70d1d0bf1833f415fa1f3705cb8310c12d60b6b0fb58e2f411661eb30ed98598417e6082b0fb9901c43fe95cfb8b8287a3ad9f7163316ff533eeafc24a91381d553ee18020b1d23918221456426c9b0ef187e742f7a173904e085662fef71eeb04f5857ac11660ab30f5987ccc17e6166b05b982dacdc36629b0b018790ac6f70d1d0bf1833f415fa0b97047b83414e6b62130b2bdc84c416c240530baf565ee5b624053054b525ee10ca671b268d9adcac2f727351fc49d2eafcf71f330ad9822cc3b6617cb04b5821ac90c9467b8bf19014cd8f608b30ab9825acdc361e4306059b28c10062608b63dc2fcc2fd65cbaba3dc56cc9fc27d533c6d511ee6caa0bf30ff98302c11661eb30ed9825ac2f560a1b17df57eeec7361642b7ddc311c3c8e0b1b0b4d8221c2e7663dabdddc5bbcd43609eeb5ddc3004198267dab9ddc2b34a7d553bb867d82c1c6f221e1d0bc487f8cbc3637510be98d7f2cb77080105c482b34ada6203133719508c431a16310fc48e2842f9240db237883084150216d136d6832caf5773655370d56aee1712174905888e2843fa21f4d0b6850aee823617ed2711572ee2fc66e1b3b718a5d2e977080105c4855cc2de61631051885a24151217c90f20830843d5239e0bf9dc5bcc13e608b30f5982fcc16e66e1ab39dc208c8e771fc336b15ecee12d61f6b0459876cc3ee6629aa99dc7d342ea23bd105185f4ee2e0a16ceae9dc7a6c5cda3dcca69dc239419ca1ef6aa9dc5e243fc6631b2ff099bc42fda0bed0ee782f4413261f310eb68cf02bc77725b3d0d5b8ee3d9a0bd11bb798c6c55de1f30a31dc7b34f2b57a3b868d8226c3d360b1b064d8266c188e17470b438ac8417c677c30ef15d0ee3bfa0c42aa1dc2a24e0360c24a21dc2ee4a8b61718ac1dc2a1412121de12fc55c0eef9c674712ab09bfc280770c01058e87a642d327d9aa7edc226c16760a8731ed59f6e15820ac4a3edd3c6c2b697bdb851c831e417f16bdb860087b443bf2237d0bc058f6e3e724e8b045c5f76e11360b3b054397724d7863bdeaaedc2954666965db84d6935ca8bb7393f19ef88d02b3b70c01059085c84134971db860085e24130215810b088784417ce4adb0b985db6e3d4a0ca50b7187b8c3c6a0b393df587d1295b7085b052d8596c16360c9b0b4d8221c1a8e16470b838ac84679964db86729955289b70ca105ec5e36e3b661f0312a65a36e727e17fea46dc2a1419ca15b513919b96a81b70801068e85d349aa6555b21a993c4c2fe9675b8413826b43bcd7b5b8edb826b414ad6b5bbead855da96b708bf29ad5cd6e80360c42a9adc319c157e455aa1adc2334193d7d5b846699faabab71f3b0f5d97e6a9ab71e99041183312aab7174d26a99316a8ab75a5b0faf5e56e150a0ce52ab18ac84150e1687064d8266c7e821e9b15915b96e19ca7034a72dc76ac2f5608b30f5985bcc3fe62068ad2dc5f7c119a7c1aa52dc5d1ce4b70c9b31995496e11360b3b05438ef7c56424e8b0f9c5316e2e9a1f750bfa5516e10021fb904a082ee2f0b716ad10d05616e92e60a88b42dc2cb4195a3a1f067b85bdc2eee17b73ab157e6e2d720bf8b7cdc3004163a0a19152a55e6e2f121fe30aed82c1c7d421fad043683072e73715e9047285622c7371dab0bf58bcfafb3766a30bc05766e1a3a3761047c82b747bcd559b8b18828c48b37080105c4822442e222aeca4cdc2004171217ab043587acc3b661ff30ad985d2471420a80ab4dc76ac2f56086b045987acc3b6616f30ff9856ccd6e5629b8b18828c41122171117765b26e18020b1d066d878ec16760a870b2391c8ccfe215890bae82f8c2e0a163d0b9c83284114a0bd8a78dc7f8c1a661e3304c959c6e10021689054490dcc1842210305f95cc6e19820970a98dc5d94a145631b8f669514286370d5f0abe9178aba3716650abe9d90a9a370b8905f985fcc11660ab30ab985bcc3ce60a31240d82a22a23708990b8a9b06a82373cb50ff15f86e192a09c8af0ddae8c6ea16e1b840082e24146216310f888324455d97a1b8aed98bcab43730bf04e45a86e17121fff05a487fdc3ede67eb040f5f06e2d3e090f280d5b06e11b20a550ada87dec19f60b1b064d8221c167631a0a40dc7aa42da1701b956885bcaa0377519059f99faa8037354904b55ffae1a36089b058d8326c1a0e15db3bb159fae2fb21def39f55efae4a3a087aadf5ccad458016beb8b9983394ee2573eb861b90faaa7d70d0505b09088a87d708013b199e22c13420bef27d582814150a1705044298c8c80a62b750b0b99de46022394d3935933ac4e6a17eb0ff58306c11660ab304d985f2c1256096b0b95878ac18864e2b1bb08303414ea7d2aa675d264c3c86096b06b585dac11660ab304d987a2c2f16094b0515822ac195615ab053582bac14160b0b05c5834ac1356161b0ae59b9ac1a3a09cd32b5829d494d637610bce87d543f2a4861396e595ae10020bf53fd582084181a098d3d458210414820a8d17409ae0445896e6b8400823543daa4a6b05fa82084f51608410520821e294d7586b04005c9ae1002163335e58790c12d608b30bc5828ace54208d50b4683034ff56586b853a859d4619a37613d4585964178209f8bfd5c200417ea6d2b32d253eae2d2e0c010bc482c743bd2472b0ec082e04136215b1066485b24156e15b70f4082324f5562db12029858143c0a0c3505ea85d5c1aae4a8b05db87b3417a20ce50f988216c14b60b1b064d8221c167677e2bd55c595c11ca1e890fad8236c19b60adb058d87c6c1936169b0f9d8221c1a8e179b055d8296c2e762c013c2982edc3d9a1f31045882f4414a217570f5c85814df967631046b51cae845608330b19830d480a62db10ebb823943d3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d1047485d7c8f8e7dc704f6828748dae1eb90f679549c2f1e56d705b69fff412a66ffcab6bcebf4af4a15b4a36bc7f8cad0e6c87166a5ab5e157e47030682822fcf9ae16773f0b5f35e16c208e90b4f8f3d44fea47c70ed585eac10d608b30f59876cc2ae61ff30ad9858c4b22e459b04e787e3c13da5572ababc200417121701040887d9c2dce0ba704138f3d43b5608b30ab99645c6eb16d57840082e24140a0a850b8282214f0ae1e7d063e9595c2e0208110fb385b9c104e1dc71f688f3d473a21572ab2bc2afc2d3e1697252b87edc11ee351ca52bc34742fc60b6104749915c19fa16fd0b2787f3cf676674717b65915ec08e3bf504e75e15e174e1f1f0aef87b7c192e09771cc68c27411d264270baf91f1caa4d77978ed9856cc43c26646a3cbc5e243fc60c6726cb85b9417ca17e50f6b90e5e19de091f0f779b65e91b65e16a6cbc28dcbd2e0a050b02878141a0a61970fcb8325c162e1f17288b5865e56422b232e138ef7abd2f0abf0b4f90a5c13426ea70f6698dece52e511704bb98c5c192d72978b779d69c16c20b16a14bc22fc3bde1ecd288b9b61a992f0a8515918ef7c5642588721e1878bab12f1fe3230b9145c3dde0ba70f8f8577c3dbe16ef3c539ba9c12ee431704c987b343fc60c97068298c5c3f7a5c1705f158c5ecaf67aa6a18bc5e8c3bc61fbd3d0d9b21c2ebe0c9714189321a8a2f169f06339a45ab22f0d051f685a45e3bde0abf0f669445e117e393d3da385a5afc2f60470abb5785e143e17173e79834142e0a27f506675185e2f8e16d70eeb832dc136e1fd7210b9885e3d9a1fe6a10bc3414f82f6047041b5705e3ca631b4b60bd8f9c10d54c17844d8336c3c760b3b0bfd8281c150e1647200b83414146e6017bb5385a5a802f0b1d3d3387ef43bc60be304318298c2eba2be10be1858f42d3e0abf045f828dcfbcd63e78ed99118c9cb57de78ae699d9c79ea1dab0bd5821ac11661eb30ed9831cc2ae616f30ff9856cc3bde4ee704d08319c5b6273a6a773d9b9c762276a70ee359b9ee5ce76a739d389ff4102e5b870abb5cb9e7ae276a70b4b89fd4b70e4ce72da38273a99cf0801060082e244fea3ed12dc3858c4139e459b0b8282ce42e4217810fc082a042b220c210be49fa9cb24567678bc487bbc174e16ef35b18351c16360cbb0b038341cbcce76a737538325c12ee08e90baf9f71c8f8e7127184e85e3c13da0a1d05b682ca4192a1778af33c268418025b470b9c82f642d420ca121795e99e18ce69a704d09919c3dde1f1f0aef87b7c2dde1fd73b539551c192e657b04bb5919e80ce1dd70fb7833bc14be76a72da39551c56ea1676a033c22fc157e47a70b6b9936ccb4e657b0542965ea8f4f4ba705b09da9c162e597aa5d3dd69ce74f2b213b5396d1c3bc60863364d8205c5fea1fb6bad3c5b94aa8e0c76b2d3c30042f1209b10ec48595ad34f0a370b4f822fc157e5ea70ef793a9afd4f0ba5063757a9eed4e6d86b753c9ff4aa8d4ea7b35391c0aed4f2b23054299552cd4f51870bef51a9e190a1778bd53c5f5c19be16ef378352a9ea88e418725ad54a9e7d421edb0aed82f6c16360c9b04cd8311c150e08c735b15129e656a78a7868d87a6c1636099b20695c29e2afa7586a853c5d7410466bbaa053c2a1cfbb65f27860082c7417360b3b0f3d82ce415821e9905f085d7418c659dab993c2004fa4e0b88b193dcc6c18014327b5b188332fa4f17490ac887aa43c825922ba93dc71cc90d5527a0e39c49c42621f330459855cc12d646c6b893c3474838e0a0305489ecec14861631049e855cc3ae6179d045982acc15ba48c70f45828ac2fd60d2b127a8a1b415715c27858e9beecc10e1e8eba13d1f1c71de57c6b213c5b543baa1fd5139a8b6b410360a1b0f59876cc2d660c0b10989566adf8f54233f3d925eccb7557c7a029884c48cf547c78ed585eac10d608b30f59876cc2ae61ff30ad99271afb8f16d50eea87f544e6a2dad040d8286c3d661db30b598302c938f2131370d5c71e79ea086b1ce09991a838f1d8b05c5822cc15661f330eb9884c4c53566c7908f830028d8f0a0305488290cbb360c30a563c5e2419d216e904e458b1e3ffe1f39045c9621c3b3243c304b782abc2b2a163515c08305466d22bc0a463c347411ba0add043c5831e163a1fe326ad91ceabe8f0c012da397724ee8f21c1226d55d1e117e4746b3a3c5b5454994747855f9ed1ec08e17deada3c5c14a4b56b478b4f9f51a968f1fff047f82bfc166e27f50be75f51e186e651d22a3822fc157e6046aaa3d491cae3a2b20a2a3c30fca28e15b30ed9821ac2c7e3cf4a8a3c273c2c7e3cf50ed585eac11661eb30ab987fcc56c166478ed585eac11661eb30ab987fcc6caa6b86a923da974ae3a61a335b15f11e56c221e11b2a9566c3d1d7447b823824faa88f08e505429bc4a888f70470abe99facfb0e604721c35c11e3b6e0c573023d461c79ea1dab0bd5821ac11661eb30ed9855cc3fe615b32dc3c8784f5756b878518982f412a2499aa9c3d7c1c43c24f06a1c3cb37418ad7d878b1b85cb43b6d6d878b779bc1c192d7587865692d6aab0f17890b238251c627e0c9b04cd82c1c2db62bdea8c3db01c80a621e0a0c3c5ccc910e5edcaf43d9bc4bdb96e878f6699c8cddba553aab43c5e242bb60cfb048382c1ce00609c8a543c2c7c195a16eea943df21c195a1f2d063f5f21e17be08ad046f5b21e2b0641e2a643d95ecd80d7487a00385f8aa90f21313fbd5921ecff65f07109899c1ab10f4c63045c5a21e3d6a50e2a443c2ad4ad457087844d96facf3f56087864c82a64db857f078b32933eabe0f747b068e5bc1ed80e175ea783d041ccff6447b3383c20041a3a533b05188254416a2499b2483822cc12d61643179f87c0c3fd60a1b0bce82acc3b667d530f398302cb80d4907840087ccc2ce60bf32e035041e10020a33051a89cd4d3aa533b0bf587fac143608b30559876cc2ae61e730605828c412a20b512e03d6aec15016c07a0299c01c146a27350bf58286c1166) (ReplayFast.packedGroup 6 0xb310efc856d2dfdf080105c49b05c15121f710678985caf7df0d0529c38f3d4ef2e086ab9f7c3414c08d53ef8fff915bc2b4a0cb5055a824d42e6a0ce505b2934ec3b6e1de705ff857fc3dfe15af2f778315c83df0d0505669ed1abddf4543397795bbc95de696eab77cf5c43fe61eb30bd58f3d496b64aef85969ba1ae5df2b23049c878e41a36171b044d82c6c3e360c9b065d826ec1176556f31b7828d44e6a696f0bf58206c165a5287045987acc4be6096b0bd5834c412623cf505fc830142d720b033a1d85de2c6df656f1eb887fcc3d6617ab1e7a9d21c127d556f841a995befa9e696ea2b7d05bc3d7d796f96009296cd10d696fa5ad8f3d410d664632b4d585bedaee16d0a0b7dcabc12d209b5069a87cd4ea321de90af48fa843dd20ae9125c87b6c13b615db05ed82c6c3e360c9b04cd8796c188e167b05dd82a1cb68e08c7159082684c64e6a8f0ac293ebc2d2e0d0505669ceba9f5f080105c482ac42d621f370b5b85f9c14ae7b2f36575cebe935e0b2d0b56875dc2d2e0c670bef82afcc08e156f05df85bc4174a0a8915669fcea935f26a10ef19831cdd5e16970633822fc9d5d6eafa193875da9d5f1d77335782afcf55d66af85d2821943c5d7aafb0bd9d2ecea4e318d37e35cabed15e0c672e5758abe177e5d373c9b9e16ab95f0c372a575b2be121246f114c6965daa95f393d3c57592be150e1647300b5e2be2d2e0acd2ba35a2be2fa2568f064d8296c2bb60a3b045d856ec12f60cfb058385d1c9e366d2f3a8c5ecbe165a4326ad97c30042f12535537db876242b1257490f1496352ba5f16c138365b4beae9e08150f1a914bc64be7a1aa297c5e243fc609092fe7948bc11b25a2f2f479e8ec13262b232df19d9dc2d721e950bfc85ca417a60a1cad17c2cb42d5a4b5b0fde93b3aa45f0c373d0d82cb42d5a4b5b0633831bc157e08bf1e7a9be3c3b56086b0bb4822cc3b6616f30ad9834fc5b6268e2afe7c5f8c3fc60bd505d2821949e9e40cf25ad87ef43cfa7ccf0b5693b3c194e156f0eb7878bc79ea1715044a876ac2f56158f04c9822cc3d66175306858762c1316081b055c87c4c1806443aa767c2364b71e1f39049d82c6c1a361dbb2df19d9dcbab609850f68857446b697ccf8ff197a3cad0e09930f8a83254e07a3afd0ba985abc3c5e098f0f578229cb71e5162a067c2cb4a7760d4d3c9b883329e9f0cd723c787d5aae9f17890ff1856d4132a0a5506aa82554132609c90ac985724ba9d7d4f85969e86aba9f7a1b0596826b42d5a4b5b3ca79fa9ca09d794f85c485f8cb09e675b05bb821dc11ee0af71e7a82eac2f560ab30f59879cc3c161f0b06a582aac12361ff3040d85d243e2627350f7882a8c11da1ed30416833d4475a4fa30bea85892b09f0a573dad877843d9a6c34a827c30dc18ce7a1b045f82afcdf1f0b2d0b5692d6c79ea7463069f51e3e11b2511b3b3b56e3e11b21789159182b841a36171b054d82c6c3e36169b049d82d6c2cf617bb059c9463c139215d12aed9ef6c2d71518f8bc487d243e2a16092d4757a3e2f121fe30b4a8354cb435568f844d8ac8cb68d468f844d8ac8cfbb55a8f84c298dcad51f0c013a4782364130a0ca50590886d2f91f0c013e918202459f94c8f8543914dae91f08d920535523e1ac6157d048782cfc157e08bf38539d4642e7e608f8faf9f43c136a0cb50b5a877a42bd216f70613831dc19ee17b70b2b879dc14ee0817068282b34aded7d0f85f79a03c140a16050f0283414197e16bf0f4f979dc146e0d0f060085e24163a740f0b088784412220c2705e387c9c164e08e50ef082cc410b60c5b052d82c6c3e360c9b0f5d8221c15760b3b3a155d03e96b616972c07877843d9a685aac07d2a9c3aed680f8ebb8299c146e53f70b5f8319c3bde0c370f4f91fdc96b60b2d23a396fda8fef0acd2f3b96fdee7ee088f37cd8285ae7ef0cbf305b54fde1a9a0c672afb87adc3c3e75f70f668215aebef60470f1f557de197e49f70407823bcb16e0b2d3ddd527de1a1e5ef70aeb9fbdc3d9a0896bf7bd811c153d5ef7ac5b87ab43d9a44470bef55bde2e7e3e2f063387afc9eee09690ef4857a43ebe157d0487834742fc648f705ce8584c2d6e089d060987e5c15ee16653a3b523dea1ee6e770b3b543defeee61fb0656823dafeef45b735ad85994caed4f77bf3b822fc121e75770beb8577c192e1f1f26bb82cb455ba7d77365b825dafaef08e93a1385d7adaef0c210b84535de55ba4b5ababbc55f42d3e6176b2bbd65dcdd6e72a13f83565de10020b89055885ac4e77617e6b0bbd2d6c165a58b6bf3bc5f449ced5e77859692d6adcef0cad2e8d539deb4ee1f5ebb3bc576c117615bb067d8d354bf355a778abe92d6c165a60b6b93bc7dec19f60b1b064d8346c110e0b3b15919621ae8ef479d0f758d524a90d447786238791c1636169b044385ceca0ef43c31def581de2bb60cfb0ba392b1c8fb56fb7beb19129cdd4d77b786a385d1c3e8e08c7058d8326c2d36099b0fad824ec11360a8705ed87ffccb6e1f7705d282194992d65b7a0719e6da8b6f0cad0ebb5e6de180217890fff92b1ca63615890ec482abc3b4a44a904b75bade159a6cfaa75bc2004643e0d1cab5bc3004a7767087064d8336c3c760b3b054393f6ce7361d890f9c9621cee8d6cb7b789826843bc20c9706829b61a896f089b159199b1ab16f1def055f822fcc16e0c373da3582de2afa4b5b065685a5c3aee1de125535dcdeb66e157d058f857fc3bce6336ad9bc319c96b60cad2543857fcc66f0bff0f669d11afa6f0c373c9b574de1a0e0b07058d8326c110e0d47229bc591ccbc57937a60b8326c3f3608bb0b5d833ec120e0b070ac385d1c2b8e589706238791c1636169b068d8221c2e7647972feb85f1c2dae1dd7065b826dc3fae3cf50ed585eac10d608b30f59876cc2ae61ff30ad9820dcffae0d05310b5ff5eb70e6216afebc5e243fc67bd70b7282f942fca0aa721cb5ef5edd4e1def36ab95d5cd5ae1f1f0aef87b7c12ee1ecd064b834143fc6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff059fb6e042ece0c1f20b792d1bb703463f44c066e0610020b89059f9fffc79ea60473df789fd43b560bab0bd5821ac11660ab30f59876cc18e615730b79879cc3fe615b30518858c48b364c7f399369606167e16570af4826b4c87e1fe705669f05bd303173f048782afd13030c6778c0c22fc2f121fe3059fb920417ca17e5056b833bc15de7fff0fdeb0a043ebe548f1e7a85c7c3b5617ab0435833942e6608b30f59876cc2de61ff30ad98f5c45b6267ff0ef49e9fc150a0b2d0ada969fce4ee0baee140c29dc2bd21f5f059f9523c2e3e4d3b0b99826b4f4fe1717056689fd481fe0ccef240c2cfc3ebe0c37618085a7cfffe548f1e7a82df43b5617ab0435934ec11661eb30ed9855cc3fe615b36b8082d7c3cee173304d69b1fc2bd2089730ef82b344fea7d3aeb80c7afc2e66bb0106a68233492fe09ad0abb6ec06167ea3016980857a4135a79df0b8282214f88e1696e980c2cfc102e27f536bf68c0664be6c7ee180c5a7d06030b3f3fff9523c3f7a3cf50ed585eac10d608b30f59876cc2de61ff30ad98f5c45b621e9f0f5f85ccd820268df4480922fc19cac600c480c2cfcad365a7f37b1922fdbc027133363f704062b4a086505d2922fd1c01de01859f87a5c2d5a45df23ff925fb1c031fe330d985a5cd8fe0a850f97b280418ddc601859f82cb43bea1f2d24bf9b1fcc3667d370f4b72806e4ee468f064d8576c120e0b070ba3ac0043caa09930fe1b900415c22b23068d82c6c12760c4704f185c9418c6403b059c79006163a447704f185c9418c60d250f9287ce412760b1b053d8221c77aa76dad800c56d43e2a1ecd27bf78006163a40a725bf87b64a14d7fff85339effc121e0c3706339d5fc3ebd67ffa45f85c5a8fff0d4d3e9b5effe146e0cbf0bc487f8c3ffe76ff0fd6821b4173e167f05bf877a43ebe548f25ad87dfc165a1733050e8341c160e0b1b064d8346c110e0b3b0b2383394ed4d76ffb3cf832fc1a1e17890ff187ffca9fe0be50bf282bbc183e0d1f0b8f92d6c3bd2173305969236aa9ff75190b5f963fa89ff0ce5247f8ac8ab1ff5e77347fd95fc3d7d48ffa7ef9a36ae1ff0a050b029de7c506140ff859f85c14db2e2f913eb153dfe2f121fe304e4859542b6a089504c987fb45fa94b7f86008226c150e7ddb0bc08ac842db25f26b6bfc7edc2e0a456ebabfd22fc2d2d557f8ef09cdcacaff1733363f515fe823e1ebebcbfc7dfc2e6674f2b4bfc339492ff0d63233f5c5fe19b260e2a8bfc3004192a17913de595dcabcff089b0f1d82cec150e5f46ab3fd6cbc1391667f8ef49236a8cff1733323f5e9fe2e6648daad3fc2cfc174a6feea53fc2cfc140a1605048294fbc2c5d7c7f8ef489b34e3bd6c7f8672951fa98ff1f890be4985baa8ff1de9201f591fed27e17d137df85f843f8e1e270b538569c19ce17a7059f82b34b47d6fbfbe5f9c77c18ce1def04879a6fcf37e097725fd974ecab0e43bf3bef8ac82877f266d2adf8326c160e174711e68de42ab7f0cdb0b1d82a1ce7f579bf856682cfcc27d69bf847487d7c159a0b61061b834742fc60b3f215f8567419fa16fd0f8e85a742e0a08850fe78593cc55e2f6d046a9a8fa857f169f245f5f2fe12d216b50af48fa84af360bdb064d8266c150e164704639c2fa917f0b3f20f75c2fe4d427ddf15909323c13421de30f119df0c81be473f0633974fa8e7f0b890bf1827942bca16ef063b85fbc3b5e6eaf33579277aba7f090f269f5b4fe8abe1fb6a69fc7d7c159a169f059f93ebc2fbe08bf39f75a4fec366413f054285a5aa27f0a8505e3584fe2e0a6b46a09fdc77ce3b60bc6af1fc30042f1209b10ad887f9c9ae61656a31fc2cfc19ce5a3fb9f78219ad47f0b3f047482d843e5a316d3a5d82dcc11661eb30f9982fcc13e66b9eb21fc30042f127fdf0542826c42b6265db0b2b540fe2bd21de9040b500fe150a71debfefc3394150a5f5eb7efc2214b9f54fdfb7118346aefbf0887054382c6c19360d070aed957ead7bf1f5b066d82c6c19360d47067d91f6afbbf0bdb30518266c118e4f1abaefc7ffc2dbe548f0f7f5177e196a52a6bcefdb97c1ac60abf38ef5277e2de2543ab8efc243c2d3e61dfa46f858143c0a0d050f4f96b7c101e0b1704678763cbc766beaad6fdcb7c192e1e0f231d5cb7ef9be0b3f0b139307c2e4d7cdfb66f82cfcb95d6cdf8f6694eec1936089b059d82a1c2c8e0d0f3b535a37e3e5a695ea46fc77bc3d3e0d0f2faf87d7a81bf0b1d339d87f8abebf715f045f8319c186e17d922af9757c96b67d5f0be8960ec86be595f12f99958a86bf20cd0ebb5f57e167e26bcaeafc7ef4f2c60b3f0b4b9cfbc4fea09cea2afc2cfc3ef2416eacafc2cfcfa6d695f859f9616c9cb5715f86a682b34a7760c9b044d82cecc95d6e5fa5cf9ce7cf4be1f6f058f9523c2ddd7a5f859f99e7c1abe0a8f0ef3876dc16be15ff05ff9917c2c0a09050b17915bc17bd645fa02f8315c17be605f06a69417c3bc21ef6a82fc2cfcee6d605fb92d94eea80bf0b3f05ef82b344fea162f3bcfc2cfc2fb253eeb3cfc5a7c823d479f840085c04a91e0ba6b5cfd616c2d114b9fa1cf9ce7e141e168f2a478783a873f621f250f9f47c2d3e4a9f2a478325cdc7617890ff197a1cffd61ecd3d0d98c6c5e5e67232ff085fb417da4b5b064d8264c3f7a0a870eb68354cb10e7722a54fc779c3b6e15ff05ff82c7c18ae0bdf2a4f87bdce83e5446aa4fc2cfc863e1fbd1e7a876ac2f56086b045987acc3b6616f30ff9856cc7ae22db10f6682cfca7760c9b044d82cec150e58870bb782e94bd0e6feea18fd7a1c96b57d1f859f85f441a0a711f06af8779c2bfe0bff058f82f7c159a70470bef5c47e2c664e1f3f0f9047ea91e1f5ebf0fc297cb7466e770f8f5387ecc3e5ba3360f859dacc3f0b3f2a4787b7c2bbe2add30475287e3b6a089f2a4782d7ac43f0801064082a3ca91e160eb60fd0c6c3e3d4c1f8bec9cabae83f1fbd0f6695adac83f548f22b75107e9df246a7064d82aec16761f1b069c8316c11f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1e110ad38279c2bcec4a1048487d7ca91e0be7289f934ec2e66557ee250ee484184d84a1f110b8c83f14317d90542ac2843b6a0aef0f2f8257c113e548f347f6c28610020d1d7390833bc14be165f0f00832743e3ee9810f02830d417aad7213cb79b97c1ac66c7eeb90c23950c421676f390c5e243fc6eb2105f285f941a3e1eef3d3fa8883d643e2210b5fba6042c0ae3215a609e5bc1ac65adef190d523c94fe17332d6f60c8610021fff0b8085f842f8e162705538269c12ce0b67047387b9dd3020a050b0285c9c174e479f3bcf6e48610020d1d0fffb48843b6a15a70eeb8283c19de1d9f0bcf8317c2cbe1e01064ebc604140a16050f02824141a0a0c3505ea87c5c3bd21f1f43109e5bcdcbe0d633e3f61886167e0ce506af855f4195a254f058c82c2c15661fcb21ad93adba443e22161106488616fa7ffef110c33948afda221aa4787afb8443a4c10502858143c0a090506828343c163a1fe30fffa87043cba1efd04fe857f42d261e93057382adc10ba0a5d067f85e5c105e1e4f33b9877a41936089b059d87a1c896e2b230fde8277c2f121d8325ad823f43e5a17330bdfaef052b82fdc1058d897bc3c3a2bef0f6d877b4fc35bbc18bc4878d412aa6bdb64e082c6c10b60cbb28bf855e41392163904ed8defc3e3609bafee0c5e252b820b1b0f6d87aec100a17f90f18857442c727e1b220f657061802085b065d87dec2b6a99c10ebc9c5fc1a7199c18600832642cf25772e4e0c5e243db61ebb04e48defc2f221639220f687063ffeaec1069b859fc2b2e1de94f60c2b7ca91e797ed760c7ffc167e86c10b7f85d9c2e6e0c1f0fcf85f3cc83e1f5ec360c28dc14ceb2c105778257c112e089f2a479287c2e66547ed960c5e243fc61f5f2a4787afc2e66ecc105f285f941a3e667f0b8b7b30799820857387f733063bd27c7f227fa890369831ddf064b877a4f2de6e5ed260c343db18208bf3fff87ef53181d8c184bfa310331830a37065f87f8c3ffe0b3f22bf8358db2820833059a822d43d6a17330699878cc2dfe1767060f87e7c13260d470ba387d1c16360c9b0b4d824ec3f76089b054387d7c79ea1e7d05be876ac175617ab0435822cc15661eb30ed99157c2d961f8b0ff98262c2b6617cf1eb88b6c52a8262c715918765c159a9b80caa0c7ffc10ca0ba53bdb82abc12dee001283b765061ac6ae4106a6828dc197e8c41060085e243ffebe410ac087b242ece15e734bf7f90616fa1f5edf20dd465d3021f5f0466878fb5c830cbf058e87f8c3ffe8c41762083574152615e70adb827fc2dfe68db3fff8311c16360d1b0f6d8fa858482e441042b82a145646a2418f669176b84830b3f1eb887fcc3d6617ab1e7a87d7bd8830a373a8c8299dd3018c418fff8359c1a6e167f05bfba603c8831fff6c208769c17ae1f9f04afa2603b083c84104ff87d7c167e75f6e420c2cfc3ebe0b61045f9fffc79ea27f505be876ac2f56086b045987acc3b6615730ff9856cc1462163122cd9bf7c146e) (ReplayFast.packedGroup 3 0xe7a105c08332415921dd70b9b832dc136e15b768d08595c2bd21f5f2a4782edc9a76173352c0828141a0a5e3ef3d0c7ffdbd4208ff057f85bfc2ece0c1f0bcf87e7da3421f7744d08765c13d275df057287784150a7ddf7ad082cd4116a6bdf303b876242b120c9b399c979fbeb430c010bc49a0d4c21a5355064d876242b120a5b3e47b26843f520bf12e979cdcb9343567f0bc4626861a0a7fff7f20a4683a34309096910646863ebe0b3f2a4782b3477ea4b470b8294fbbbd4392a10533bda842cbe1f170682ba603ed430b3f7d508250c13fe08570faf82b34e7de1e3efd50fa604140a1605068287e5c112e17176950857a509421f5ee950ee484102d92a1860085e242fa21de97c50856042c22))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75190b4f8319dacc1f661859f9523ca7ddd66185f7a09843ebe548f5e30a29842dee08f774c0a4884140a1605269d9b4fb14c317d90672822fc2d7e83010502858148abe15cec130c26b43ebebc61aa4785ffc94fee980f630e0c84197e1fff7430834dc161e1d9f0b3f875fd1882d1a10502834142eee503f0472a7b03d0c30d0f060085e243ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1eb774c0828142c0a090505abbd9843ebdf9618ef7bb1841a1e0a67051b85cfc3d3e0d1d0fff832fd5cc20b9d04a18247c15fee981050285814120a0c2f7b308577b5cc3) (ReplayFast.packedGroup 0 0x4878200417121fff7cb082204196216490fe38795c15ae15d7049b82cdc116e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 102 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 102 ||| neg 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 102 ||| neg 103 ||| pos 106)) (b32 : f 32 = true) (b42 : f 42 = false) (b56 : f 56 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b102 : f 102 = false) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 113, 169, 193, 200, 204, 207, 212] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| neg 56 ||| neg 84 ||| neg 96 ||| pos 100 ||| pos 102 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 113 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 204 ||| 2 ^ 207 ||| 2 ^ 212).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h204 : (2 ^ 204 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h113, h169, h193, h200, h204, h207, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b56 b84 b96 b100 b102 b103 b106


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
