import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(47,true,true),(35,true,true),(41,true,true),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(35,true,true),(41,true,true),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(31,false,true),(47,true,true),(35,true,true),(41,true,true),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(47,true,true),(35,true,true),(41,true,true),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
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
  (∀ z ∈ ([(37,true,true),(31,false,true),(47,true,true),(35,true,true),(41,true,true),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(37,true,false),(31,false,true),(47,true,true),(35,true,true),(41,true,true),(38,true,true),(7,false,true),(7,true,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R2

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 738238467))) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (leaf 40134926082057)))))) (.fork (.fork (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 118482109776551452418818180))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (.fork (leaf 85221748859011) (leaf 1155085)) (.fork (leaf 42333143932933) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 88520417976457) (leaf 114908697043081))) (.fork (leaf 114909770817677) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256)))))) (.fork (.fork (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 86321931657349) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 84022336846697872777953286) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))) (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (leaf 3959676955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 86322065875085)))))) (.fork (.fork (.fork (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (leaf 106113677910161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437)))))) (.fork (.fork (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 99517413499013) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 56628003282983) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127005875298439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727649128457) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 59926672416781) (leaf 59927477723149)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307602444))) (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 130303739076749)))) (.fork (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 61026184060943) (leaf 25841409253391))) (.fork (leaf 61026049777679) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783))) (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 131403384938639) (leaf 131404458745999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 91882494582086001678942224) (.fork (leaf 106114751783081) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319406406334308370)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (.fork (leaf 33538661720085) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702859460787))) (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 65424767508503))) (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 135802505322675) (leaf 135801968418983)) (.fork (leaf 135802505322663) (leaf 135801968320663)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (leaf 55531042021381) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136617030286625992909299906) (.fork (leaf 136616439954784637960077444) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127008023044231)))))) (.fork (.fork (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 57729259987013) (.fork (leaf 57729259986953) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437)))) (.fork (.fork (leaf 59928551710733) (.fork (leaf 44535388872717) (leaf 51132458639373))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 44535523106831) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 52232104534031) (leaf 61028197556239))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 64327135158341))) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 64327403610181)))) (.fork (.fork (leaf 48933972254741) (.fork (leaf 64327403610133) (leaf 64327672045637))) (.fork (leaf 51132995510293) (.fork (leaf 64327672045589) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487))) (.fork (.fork (leaf 47834326425623) (leaf 65427317907527)) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804250415255)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764505)))))) (.fork (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142661511833270045606740120) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601313436))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911))) (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 140202699579551) (leaf 144474900589715786290544798))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 1843297) (leaf 53332690051153))))) (.fork (.fork (.fork (leaf 70925010329693) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232))) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 64328477483107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 108807751488355205487820840) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 61029808201775)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))))) (.fork (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192107185) (leaf 149916247450678124873580720))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (leaf 138005287166179))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456654004) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (.fork (leaf 66528440393833) (leaf 66528306077753)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8255332459) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816747)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))))) (.fork (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))) (.fork (.fork (leaf 141304358985951) (leaf 140204578889967)) (.fork (leaf 140204578889919) (leaf 140204578824415)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241)))) (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001))) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4276485)))))) (.fork (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (.fork (leaf 4292893) (leaf 4325661)) (.fork (leaf 4342045) (leaf 4210975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4309297) (leaf 4210995))) (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4276535) (leaf 4358455))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (leaf 4276563))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183)))) (.fork (.fork (leaf 4276567) (.fork (leaf 4342103) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (.fork (leaf 4473225) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997))))) (.fork (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4505999) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (leaf 4407723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4522429) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4522431) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424153))) (.fork (.fork (leaf 4456921) (leaf 4473305)) (.fork (leaf 4522457) (leaf 4424157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935))))) (.fork (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (leaf 11275427880)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543085075) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 92369177608216) (leaf 98966247473176)) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (leaf 14362001443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))) (.fork (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))))) (.fork (.fork (.fork (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (.fork (leaf 11677818926) (leaf 131953073193006)) (.fork (leaf 100067638165556) (leaf 12080078900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 12080341044))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 12214558774) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (.fork (leaf 14362001467) (leaf 14362828886))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 876603) (leaf 1925179)))))) (.fork (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (leaf 1597555))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635))))) (.fork (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))))) (.fork (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37984780302))) (.fork (leaf 38521847846) (.fork (leaf 39058980934) (leaf 39193231434))))) (.fork (.fork (.fork (leaf 39461732434) (.fork (leaf 39864483934) (leaf 5128759))) (.fork (leaf 5210739) (.fork (leaf 5292669) (leaf 5374599)))) (.fork (.fork (leaf 44834103871) (.fork (leaf 5554845) (leaf 5636775))) (.fork (.fork (leaf 5718705) (leaf 47653020231)) (.fork (leaf 48458424905) (leaf 5997267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 49935000141) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 469803011)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 10939850883) (leaf 37934023614467))) (.fork (leaf 111610833232003) (.fork (leaf 24740957888517) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (.fork (leaf 81000834017453136398098442) (leaf 30238247673863))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 118209782210711) (leaf 1946378259)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 14698143899) (leaf 14698111115))) (.fork (.fork (leaf 14698373275) (leaf 121506840682651)) (.fork (leaf 121508719730843) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 25841275035655) (leaf 30239321546759))) (.fork (leaf 128104447402149) (.fork (leaf 128154696961127348041973896) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 34637770711055) (leaf 131403384971407))) (.fork (leaf 132504104607917) (.fork (leaf 1482805) (leaf 105015642841239))))) (.fork (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526433) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 125907840344261) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 40136939708425))) (.fork (.fork (leaf 57729259970569) (leaf 99740291233316286277107722)) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989293708) (leaf 52232104501263))) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 139103053717709) (.fork (leaf 143871470702081848601378972) (leaf 70925010313297))))) (.fork (.fork (.fork (leaf 53332555735073) (.fork (leaf 7181475939) (leaf 7718396003))) (.fork (leaf 128108474425541) (.fork (leaf 136904835670185) (leaf 147498100627510491568734376)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 110016824881924623630630988) (leaf 141303419363561))) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149915694034844014924660912)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 113643749955258445950943320) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8523833459) (leaf 8523833403)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816731))) (.fork (leaf 16846119099) (.fork (leaf 4227341) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4292909))) (.fork (leaf 4292911) (.fork (leaf 4325683) (leaf 4260151)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))) (.fork (.fork (leaf 4309323) (leaf 4292943)) (.fork (leaf 4260207) (leaf 4292975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (.fork (leaf 4555181) (leaf 4506059))) (.fork (leaf 4538829) (.fork (leaf 4424149) (leaf 4424169)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 11677319187) (.fork (leaf 12080799796) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 112160387203096))) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 112161460944936) (leaf 13087637548))) (.fork (.fork (leaf 11543666732) (leaf 13087653934)) (.fork (leaf 112161863598126) (leaf 13087703092)))))) (.fork (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 14698315828) (leaf 12080537652))) (.fork (leaf 12214296630) (.fork (leaf 13087719478) (leaf 112162400469046)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 117661435084876) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (.fork (leaf 1925339) (leaf 1990875)) (.fork (leaf 192) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [23, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 26, 28, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 3 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.scStep1C 2 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 4 0 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 6 1 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩, ⟨⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scIncC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3170117430ba085c005d0fcec1f382f3a079d0dce05ce80e770ece06ce816743338133a019d87a703a740d3a1a9c0a9de029c1c9d064e812706274113b004e0f8e83c740e38363b82c700c743a3a0d1c051d0c8ec1238023a1e1d070e030ef868702874043a1c1c0c1d020ec3038103a001d0ff607f685fb703f60df682fb407d83bda0ded817b067b413da01ec1eede0eec06ed0d7682bb00bb439db06760276863b411d801db87db03db42eda076c1b6d05b6c06d83ada0d6d02b60cb6fc12d802da1e6d07360336869b60a6c026d0e36831b011b430db821b001b43f5a0fac17ad03d6c3758175a03ad0ed606d6f02d60cd6826b403583d5a0ead81ab06ab4155a02ac1cadc1958095a18ad0456005687cb60f2c072d0d9682cb00cb7c3a581a5a052d0c960496804b61e2c0e2d0316868b028b4045b870b030b4085a182c082d0016c3f981f9a17cd03e60de6f05e601e6877341b980b9a19cd8273007343d9a0ecc06cdc3598159a02cd0e6606668133618cc08cd006687d303d37f0ba603a686d341698069a1d4d835301534329a094c014d0f26e0e4c064d0d26829300934389b06260226861341098009bc3f181f1a178d03c60dc682e36038c1d8d06c681630663704c600c687a341d180d1a1a8d82a300a34391a0c8c048df0c460446802343e181e1a070d86c302c34061a1d0c0d0d0286e190c090d00868783038340c1b0d060506808343818181bc0818301a080d00060ffa83fd617f407f50dfa82fd00fd70efa06fa817d433e813ea01f587bd03bd40dea1af40af5f80bd073d419ea04f418f5047ac01e83eea0f750bba03ba86dd705ba01ba875d41ae80aea1975825d005d43cea0e740675e1a740a75013a871d031d408eb0c3a043a801d43f681f6b85ed01ed4376a0bb403b50edac1b680b6a19b504da00daf87ad03ad40d6a1ab40ab5015ac3968196a04b50c5a045a802d70f9a079a81cd43668166a0335874d034d40a6a19340935e01341e35071a818d068d4146b011a0e1a830d40868306b820d000d43faa0fd417d503eac37a817aa03d50eea06eaff02ea0cea8275403a83daa0ed581b506b5415aa02d41cd5066ae04d418d5046a803507d541eab0baa03aa86d5416a806abc3aa81aaa05550caa04aa805561e540e55032a869502957012a0e2a8315408a830aa0855801507e541f2a17940795f0dca05ca80e543b281b2a0595866502654032a1e940e95034ae1a940a95014a872503254092b0c4a044a802543e281e2bc0e28362a0b15018a0e8a8345605141915048a804507857070a030a868541428042a1c15830501054302a08140015f87f903f942fca07e41be505f2c07c83bca0de502f20cf28279700f20f7283b940dc835ca0ae580b90739419ca04e418e5e08e400e50fb283d905d940ecb0db205b280d943ac81acb81590659412ca01641e650732c0cc834ca0a6501320e32f83190119430ca086400650fd2c1f482f4a07a50dd205d280e970ed206d2816943348134a01a587a903a940d4a1aa40aa5e02a41ca50652812906294114b00520f9283c940e48364b82c900c943a4a0d2405250c92c1248024a1e2507120312fe1a240a250112870903094084b0c120412800943f881f8a17c5c0f88378a0bc501e20ee28371605c419c504e2807107b1783b101b14358a0ac402c50e62c1988098a18c504620062e1f440f450ba281d106d14168b01a20ea2835140a88328be094401450f22839101914348b05220122871141888088a1845c1088008a1f8507c20bc281e161b840b8501c2876103617816106614130a01841e850742c0d08350a0a8501420e42e0c8404850c428221002143e0b0782038286c141608060bf0e820682814143208120a01058781038140c0a1a040a050102e1c040c050202860102014000b0ffc07fc85fe40ff037f3c17f007f21df906fc02fc867e609f801f90f7c83be01be70d7c057c80be439f019f204f9863e023e401f21f780f79f0bbc03bc86de416f006f21d79835e015e432f2097801790f3ce0e7806790d3c829e009e438f3063c023c861e410f000f3c3f701f7217b903dc0ddc82ee603b81db906dc816e066e704dc00dc87ae41d700d721ab982ae00ae439720cb804b9ff0c5c045c802e43e701e72073986ce02ce406721d380d39029ce19380939009c878e038e40c730d1c051c808e438701873c087030720839001c0fec83f6617d807d90dec82f600f670eec06ec8176433b013b201d987b603b640db21ad80ad9f016c0e6c8336409b031b208d9803607d641eb2175807590dace0b5803590eac83560156432b304ac00ac879641cb00cb3c34b014b202590e2c062c8116618580859002c87e603e670bcc03cc86e64173007321d99836601664333209980199f87a603a640d321a980a99014cc3930193204990c4c044c802670f8c078c81c643630163203198746034640a3219180919e01181e19070c8186068641433010c0e0c83064083030338206000643fd20fe817e903f4c37d017d203e90ef406f4f817a067a413d201e81ee90774c0dd035d20ae901740e74833a702740c74823a401d03ed20f6985da01da436d20b680369e1d680d6902b4865a025a402d30f340734819a434d014d3809a071a418d2046818690434c00d03f520fa90bd403d4fe1ba80ba901d4876a036a40b530cd404d4806a43d501d5206a9c3550155202a90e540654812a618a808a9005487ca03ca781ca06ca4165203281d290694c0a503252092900940f14e0e2806290d14828a008a4385306140214860a410500053e1fc80fc90be481f206f24179301e40ee4837240b90339209c9c03903d920ec903640d6482b2602c81cc906648132063278232003243e920f48174903a4c3690169203490ea406a4e0548194904a48052079241c9303240d248292404903893f0624022486124109000921f8983e205e240f121b880b8901c4e1d880d8902c486620262403130f44074481a2435101513c051039120c8902440c448222600881f09078481c206c2705840184874241a100a1219098242004243c120e080609f0d0405048082438101812040986020202400121ff00ff10bf8e07f01bf105f880fc077c41be302f80cf8827c403e03de3c1de00de21af105780178873c60cf004f10c78823c003c70fb807b885dc40ee036e20b7180dc075c41ae205701971fe097001710f38839c019c434e305380138871c418e008e21871c10e000e21fb107d80bd881ec61bb00bb101d8876c036c7816c066c4136201b01eb10758c0d6035620ab101580e58e0cb004b10c58822c002c43e630798039886cc416600663e1d300d310298864c024c402630f180718818c4346014620231c3860186204310c180418800c61fd00fd10be881f406f4782f400f443ba20dd005d10ce8c13a003a21ed107680368e1ad00ad1016887340334409a30c680468803443ea01ea3f0ba803a886d4416a006a21d5183540154432a2095001510f28e0e5006510d2882940094438a3062802288614410a000a3c3f201f22179103c80dc882e4603901d9106c881640664704c800c887a441d200d221a9182a400a4439220c900491f0c480448802443e201e22071186c402c4406221d100d110288e1910091100888784038440c230d0805088084438201823c08203022081100080ff083f8617e007e10df082f800f870ef006f08178433c013c201e187b803b840dc21ae00ae1fc05c039c20ce102700c708238600e01f6107b085d801d8436c382d800d843ac20d6005610cb0c12c002c21e6107300330f0d3005308098438c018c2046186180218400c21fa00fa1c2f400f421ba105d001d0876860da005a10cd0826800687c3d401d4206a10d50055080a861ca00ca10250862802284014387c803c840e421b200b210190c3a401a4205210c900490f00900f10838840c4034420a21808807084184204201821c104000421fc107e00be081f061bc00bc101e0877003707e05c019c104e0807007b041d8303600d6082b04058039820cc1c0980318208c100600fa083d06174007410da082d000d078750035040a821940094100a0c3c801c8206410d200520e02401c410620811006104108300200fc083e042f000f03e1b800b8101c08760036040b030cc004c0806043d001d020681c3500150202810e4006408120618800881004087c003c0781c006c04160203001d010680c0a003202090100800f00e0e0006010d008280008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1deb0fad82a347033159d06194a066112a3ff111048e4246a1216df05f98cfa44bd12be98a7885d2267d30a05113848fa62c3a1f5d04068b8c42e3525e9860088a243af60b7b0bbd85f6c10760a3b05ed853ec3d0e17870f238731c144e15270b538559c3dce0b3b04fd82e1c154e1e6705738245c2e8e1f670b208253465522e691cb4495a63c161f5a9cb4cf6243d86161d04068fc242dd52e6995348d9a62da608f30e79856b254d316d30b998281429ba31a90aaa82b9475521f6f0482876b411c60c03052988ea415460ac50bcc878ba475308950a9287a0c3aea17530a758a6a63e160b5a98d4c7c2418ba1ed51d54826b42d52085c9d54c537414060a749954c7c24112a16d3043885bc429e215ef0a8285d24184a1f49045889b242e6609e510148e0a472521db30448820a26a530a1b0a8585c6a72531709044a82e1418e61f6f050e8238c3b9a0c1b050d8782c2a161d4b0b8d829242b521f5c9c14c7a8c4e8230298f8a87b52405323c905c287dbc11c63d890f618587451a21dcc91e4c5b4c12c615b304d1830143c5e1e830b0e875d43b9a2ec98fb58542c143526c98a6e85b4c146624c904098304c3afa1ce50ac24932629ba374917c48c9242d7a1f2305028768a6e9308950a6e85b4c2c261f93047985af45b1209a305fc830143cde1e2f05f2822643d0617450eba85eac3c16176a9924c537418ba2f890b5e87c8c7b120c4d0448822743c4616e504144be2629ba16d30b1e8b6247b121cf3053a87ab27b130a0504d14b62629ba1ec30f3e825f4184217850a8887dbc2c3a0a0d04718c3443b992a8984758ca2616161f1a9144c7424161214f10fe88cc243ede08e30fe68286c7e13150b04c587dac4e130b750eba8ac263d061d609984c30043e1216b106588c5c26a1314dd117885b4a72130c010f8487f9c182e16170bed828ec2a761d7b061d85bec4be12209860087c2413ce17e70bed854ec17b614fb047d897c27fe30c010f848269c3b4e17a70bed828ec2a761d7b057d824ec4be31d0905848590429e2387090f8c54ec15e23ac09778c5c542f3a1ea89378c537439a614d30af18fec245e31cd30a698264c3b2624f18b9985b8c2d7928f18a6e85b4c39a614d30f718578c4ee33f310b994edc639c2164095b8c5f6c29f62c7091b8c30043e121d090584853c415621eb118b8c5d242c820afb051d830ea6ce31fe71bd885f6c29e232718ebd8742244e30a6905268d8c258e31f090bd4821a42e913871845885d2250e32eb10b694c1c63dc6207184c985cca7f631d930b5e4bec63f8616bc9bd8c7c243fce16170bed854ec3af616fb17984b6c6156217489ad8c7c2416ce1f670bed828ec29f6177b17984bac629a63ab11358c23cc2e653ab18a6e8734c29a616e31e58c300c2d792cb18e698d2c6716215b30b994e2c629ba1cd30a69859f47e631e930b5e4bcc62e920ab1058449cc63a3a0a489d98c2b4c3c361f5b05968f4c63d3a0c329698c746c2e8a0c8b04354e4c67c621e1a9498c542c14360bcc9098c247417993e318f0582c6a5c63150b0b754d8c6706209a70ed385f6c14760b6705d18768c3d8609231ee04e0c618022791105089a847c820ba30ed187b0c124634e113a0879bc2f1a3f510bdd87eec10f617db041d828ec17b61e8705c385dec2c8238511da8874243c121fad0fe885874179a28d184068c3462c360b0b0f754fd4639a20ad10ec88544463813b518f84853742da617bb0fdd831ec2fb6083b0f1d853ec148e1e670fa385d2411e208a90a8287b543f6615e50f11854642d62167d0bc24e1463e923ce10b848752c3bd60a490fc887a324f230c010b8487c245ac20ba30ed187b0c12463dc1051d87cec2ef6090704c38211c2c4e30e113a0879bc2f1a3e110b50873c415e21f710e68857bc3f3e17bb1f3085a742fb61f7f0546853ec2efe0beb0ba482dfc2a161f490ebf82d2c18fe21118fc8829227c2314dd0f048ab8439a217bb063d85f6c3c7614fb0afd8791c2ace1f471ef089f842e2a0aa305018580c2f4127e18b6987b543d521fb30e7985cca7bc31f090a6e85b4c2e920bc9065887b54120a0af3055187c541806160304e24ab863b221e8d0ef58f3863c160aeb10b04d38629ba16d30fe18308c648130e1860087c243fce16170bed854ec2f7616fb0e6882b442d423a2096b0c300429ce2c210a9d85a8414f61cd090b0c587410193e618600831742d420af10fb8856843b421cd10fcf8553417b2167f0bdd85a7412fe1e2f0bed82264178e16a7053f827d43f3a08ff0f3f855fc29fe17ff0e7f82ffc15fe1dff0b7f857fc13fe1efe9350c30043e120b670fb38539c2fb60a3b0a9d82f6c29f6177b053d8948241430c010f8487f9c182e16170bed828ec2a7617bb0ebd830ec2df625218e6882b442c8215c10448878245c431f290ba44d8863e121cf11d10c31443c121dc90ba448886174627410ed14b0863e120b670fb38539c2fb60a3b0a9d853ec2ef60a7b0f048734415a21dc911e0c31442e913dc1843d8734415a21d910a8885e3463830a0d0f468fb064d820aea9760c23c42e9136c1858d89b063c161dea9d60c23ec3a112ac18b698e3043e4617330f2887ecc122a1ed49c60c53742d7a1e7d0f7a82bd429da16749ba0c308c2e6527418a6e85b4c11460ca30b5e85f0c2e652d418648859026a8308a30b5e49506112a1ef91dc04a50629ba0c430ec185af27c8314dd0b6982e8c3b46082305118c9062d7a1f230b994f1063e12087b057d85d1c3ece1cd1056882e8c2d220cb90ba4832a43da93b81844a82f941132087891c0c300429ba0819060c8e0024b03153b0bd34e6061616174a94c0c57b42c7e3d0090c0c7c242da616070f038241c2fb6083b051d853ec150e1fe70643821ec2e8e25011e8087b543a2a0b150ba485ccc2d220a230fa8879e413713d018b6987fcc181617329280c7c242da616e50f72855542e9217330b288328c39f13a018600853742fb20bd9040c830643f3208591c00c5af4500316410bd3854ec1275) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ddb101a85c6c1936150b06458732c2e5616eb0f6d82dac7c6a38b5052482d94139224b5061985674182a0b2305b9825542b1a167904fe87c84148a0a3d0ecc87a042b863cd4925ac770c4f8938b584008225411ba0ad30ece820545aaa2935061985d943b860b390f068530418fa1e810b908e152526b08dd05918e0d416e53e358b848237415a6151d0e8e8d9944d0a0c33052482c8c16e62d551c1ac56342cf21d2d1daa480d67caa170905698587416ba1d9d0ace82924186623650ee18eb543e1609eb0f0687334299a09c904d987b2c191615da9d6ac5b2c13b6206504e448b5616160aca9e6ac200439d20b390f95822ac3e160c8b0b65857ac139208c10f0649d562a16164a9daac25143bfa0a9299aac581c12762cc49eaac22cc3c192d558ece82ca26aab1e410f4049556100208610b3087a0262ab0a230f72826e27cab175d0ece8d1526cab0a8319b24995610760b7a9d2ac5d7470aa0b1b05918782c58ab1deb0ac64d1563eba23050bae4e1567f2a0ad2942ac28ec2e8d30558a6e858f46f293f9594ca8f7e4572937958b69828cc2f8626e495cac2374532a2bc505ae82c6c3c161deb054d8ea52532b08dd046d8536c2a160b0b05f587a6c752b35a50ac64aa562da60c5d05198279410ba1ed505d6827c43e2928958a6e8534c742a1cd29f8ac25b4187d2f158b698a1c413460a2315a24ac5618020b090e84822c439e216409a8ac53743fce08170bed820ec13ce157b0a698734c17e23a158af182e4c2d79321586008279c2fce17db0a9d82f6c29f608fb16388f692402b0c010f8482f442fa2150893f2c7f9c3bce28f095f2c53ec2df617db0a9d8279c2c2e350892f2c53743dea16f5043a87ed457b216bd0f3e82e8a4dcb0aa304d14eb9629f626051972c5f6c15e232709e72c78ec17cd2ce5844a824942a4a0a25060785e7c2ede0be304d88734c170a15e7041d82e1a66cb1f03051e48d962e120895056982d942eca3bf89cb2c5bc410a61d090f79875ec2fb615169b32c2254102a0c151ffc4a99616ca09549932c20ec122e0c729e32c5c24112a0ad30ed282e9412a928658bf3887c4441120658566826ca7f4b156d04b68223a6f4b1d9d052449e9616161e4a9dd2c237415a61f430461826327b4b20f91a024b6962cf235a58e91828f24b4b3d05177c8fa94180131a584e4874c43d013ea596fc8d0125d4b0c010b7087d842c813aa58b8482b4c3c520b9d0504830cc4ad20a4a9252cb1c4714b20f911b84a2963afa16bc9852c5c246c4a0ad29f92ceae45e4b26c50bec4dc963f7a0bc29392c7e4c3e461ef29592c7d94136533258400823742faa1e4c9692c78742e120ad3048e8a496149208cb0ace8322c15b60c329b12c7874123a3bf89d12c5f6c14761fe70fb38d092784b1e710f404b096147609c69a12c2e8c69c21da29c12c2df42d7928258ee08ff12604b0c690f4882b427f8b1ea10b204bf162d7a1e190b2049f163c1a15cd04d94af16112a0ad30af9877cc18652dc58f848581c2a0e17db0f1d853ec3ef62c710ba4853c43a1126c5860085374183208191162c5af42cb216409662c3004757217d9062c828642c8130c586008278429c2164097a2c5b4c39a632591a588268a568b38b10b994cd1611ba1fff047582e6c11ea0b750ede8260a528b08dd0569827742bba0c329722c200411ba15d504ab82edc12be08df12424f116590a3b849622c5dac29d61e0b0f858752c129631849022c53a43e093f85844a820242c1208250bb84ee1616ea176b04758782c16161d4b0fad87c6c730b1f5d134285d72630b17090b048282439921e29052449a162e120ad30ece85674450b0a49058e830ca590b0895184282b4a490b089505698cc14610b15f30ef9830cc3eb61e0b0bb582dd2760b08430ac185af2660b3d9905ba48c162b3a3ff89e82c2f6c187617db051d8279c182e28f09882c769c76f23e05851d82bec58e136058f118268a4c0b0c010a7d82bec2fb60a3b0ebd830ec680b0b090f5885902700b17db0a7d4a016133a1e9d1ffc48016180a1e2e9ffcc5c2415a61d1d0a8e8efe614920c3304658322c15b53df98a8e830ca5bf32ef90e84883e43ee214fb1bd885f6c13ce28f0977cc75ec11f617db0a9d87f9c2fce28f0917cc5374180a3ab90bec8768c3c3229b8947cc32cc61f31e730619483e63e121d09058487dc45b6127798f058786a76f30c010f848269c3b4e17a70bed828ec2a761d7b057d824ec3a120b09055887ac42e921f710b204a9e63a9a3d9905ba87e8455712c798fd98579268f314dd0b0382d9c7b71287986008269c2f4e17db0a9d875ec2c0e093b058485f64477317c10b204f6e617461da31d5c85f647373097d14dcc580c2d7931b98600875ec2c0e1d090ad08eae24d730a051b184eae6180a0bd8955ccf2e43f3e0a691c4c4f2e641722cb99e4c8d2e63a961e0b058d8a2e62c3a30b98b4e8257241731709044a82b4c3ffe169d176c85d7416360c9b0f058322c10961d4b0ef58786c10b61f5b05b585a342e5a0b2d0514859cc3ae20a49061985c8c17ca16450fb282ee412a93039845982f0a407316f50f7a8768c17460a030f3e85af257b30c0105b387d9c2fb60a3b05ed853ec2ef609c70f7a8590458e23a58976cc5a7454b236c10bae4eb66112a0ad30af9877cc17e60c330b6f87d6c11b61e0b0a8585dac1836091b18ac85f9c2a7608fb1eac87e8416e93d598e8482c2410e21fd10b9685974179931598e698534c12c616130ee68597416593a598fe082c2254b3169d05464c96617b60c3b049d85f6c1476153b04f38305c2f4e2870902cc2f6c1876093b0bed828ec2a7609e7060b85e9c6a113d998b8482b4c2ed608eb0f0582c2c3a961f5b0f8d8f2643eba175d1d4cc24743c3a3299852482e7418653c998b84822542b521da905244e26650320af10e84875ec2ef608fb0bed828ec2a760a270a938269c3fce1f670bf3825346a1216df1cb485b4c124636690b9987ccc78322a198f058c8663d16176b13844f06615a6) (ReplayFast.packedGroup 6 0x169d0bda82cb2658709a70bd385f6c2a7633549a61c5a74165924c396b089a8271870bdb061d824ec2fb60a3b0a9d82d9c182e17a71f204ad0e2a3a381899a1cd50c11d60b0b0f8d8940a6a871eb5047a4950e3c160b0b0f8d87d742eba3e438e8e854745085364384008237416361f1b0f0582c2c2c1608eb1e414d10e15a61fff0b3985c8a5087170905698752c3eb6329897c1c28d429e937838ada823d24f070ad30bb5823ac3c160b0b0fad87c6c3eba175d0a8e8f4c253071f5d140285d7243072dfd05694fa0e100208dd05da827f43d022a8385a98582c3c16095a9e41c820c147a17031241c23d429ea0bb50f1a87a02410716350641853d25e0716351dfe4dc0e134e1da70bed828ec3a8e0afb1e81cb1c43da92d03860085d8479f925038b0e87d7272071fe70b0b85f6c2a761d7b0b7d8b1c412112603844a87bbc3a4a1ff69901c2c2c11d522038b8482b4c15361e9b0f0582c2c1636174b0a6d8fff63eba175d0e8e8547465313bfd844a82b4c17e60c830a7a8b7f62ed608eb0a758782c16161f0b0fad87c6c16b61f5d0bae82d4c2a3a30f8997ec2db43ada088e9e7ec2b842c812cfd9f9e85e1a69fb2b3d044a493f611ba1f5b13be8536a61fb0c010f708ad727efb0c0105b08edc26efb1f110f0649df63c160b0b051587a6c46fb0a3d1ebec5a0c62792d7d84d28734a6afb16d304d28b2c272fb14dd0ff38305c2fb60a3b05b38769c6a821da29d3ec93b47a012a7d84ca85e542caa2bc516b687d6c15b61e0b06458292c119635bc9fdec2c6c577a1f1a9bdec279c182e17a71f5e4aef63c160b0b0b058752c3c9635bd840085c242c120a090518878c470793ebd8f528bd125d7b08e30bf44daf6134e1da70bed828ec13ce0c17124e4f2f62cfa16bc965ec7d742eba1d9d16924e2f679da1e4a945ec5c243a96283d13b64fcf62fb609e6979ec225477ba17f70b12820ba567b09650e9c4ccf614920c3304728b4f6142a09549a9ec30b439ca0c9c9c9ec5e742e91293d974e828aa627b1ee90b6c484f63d5217489f1ec5c24112a0ad30406828342d92151d1cf682922787b08010b84858c41862383d8f408a0f618e20a48981ec7c5c2eda0a369feecd9742e652fdd94ee822526fbb1e150e8a88f7277bb08950512824943fed23dd8ba4854142b620b849aeec200411ba0969136e4a7762a4a092504474877616161d5a9f6ec25545dbb0c9b064582daa4dbb0801046e879a43eb20c8e916ec20ec102d3cdd8b9985af441ea0c16926ec5f6c17b538dd8f8485b4c13ca0bb30ba4830b429e20927132a8242256bb08e10b204cd762da614fb0ff38b1c4494a17330bbd82c54147617470f6a4f97664ca1766972ec2f0c3c19365d8ba4899762c2e153b0b7d4a97640ba3a00992ec2c243a120ab115f44b17617b60c3b0bed828ec3af60afb1252481762c0e150716e285f6c3c76086905ed853ec3ef6261c9ecec7a1c2f0e0905056249676433a1d7a9ccec544c1865299d841d87e1a633b17db0b03486762fb617869f4ec29245d3b1e0b0ea54da76179e176d0efb4ea763e7e176d0f074ca762dbe176d05074f27618021fc1041082112493b16d30e698534c13c62070904ec237415a617430461820324e3b16c70ae385f6c3c760bdb0a7d87dec58e2261c928ec2f6c187617db051d875ec15f62c710e844d87660aa089c930ec30043e121d090584853c415e21749045885902483b09e715b88a192503b08390bbc4c07611ba16d9057e87d625fdb14db15e24dfb63d4a17d914388f3942a0d33ed8e988272247db08530b994f7b64f4a1f1a96f6c782c3eb62bc492f6c2ca473db0a1506194a7b63d02160b0e858782c16160b1b0a6d8af147ca92aed8f8485ca411521ed49e76cca243eb92ced95e287d7269db097d0ec2493b614760c169c76c279c17ce17db0f1d82f6c134e15071f9249db62e121d4b04e58b5541491236d8f11825f42fb12d6d844a8582c3a161e0b0585825ac29b6302c9f36c537417f6160705b385f641346326d84be85c6244db2c250fb34f1b614d2246d061b88dd248db206d0aeb8aa3250db09550f05825aa40db0c010f84897d43c2209110ec0879247a5a2cad177c87424555a28f10ef3828ec10f636ac90d6c7a043c16160a9756c759412a936ad9d56830143ea13aad90168565a555b1fe71a8a85f6c13ce26f09656c5b4c134e15a70ed385f6c10760a3b0ebd8279c2af60c170e848734c29a6307105f84f4b6188a0a0510864d4b619461f230aac4e4b61866292d92b482c6a625b08950642856ac3b561e0b0a8587d6c2ad6302c9916c788c3e4609a29e16c28ac3c561e0b058587d6c3ad6302d95e282552405b0c010b6987ffc559a0bbf05eb85a7c157e0a6912fa85fcc101617330ff38305c2c2e17db051d854ec3af60c3b0b7d8f692559b0c010f848282c669a2a8d0f08824442bae0c370534828143ea217bb043d85f6c147609a713f24cd3618021f09044a853742da608650632829942cca0c9f0ecf825243c662ce50534828143daa1d470ba385f6c1476097b05438269c3dce177b0ef38a2544de21d090a69827bc2ca6151f043882fc42c260903063685a842ef2169d0b5a859bc195a089905f28b4c2551b2375190a8534c14d214dd0b69897d439860ac30e9e858cc140a300d04d18311416ce1f670bed828ec29f61ee70bbd8e2942ca5390d84d38a1e42fb631b89086c30043e121e1104888575c186e0857053487d442f76087b0bed828ec134e1de7144a4c03629ba16d311ba8d7d439860ac30bf78268c14d21f671cfa828ec2ef535f58534897d676f225a49cfac7c243a120b090e78823c4156226050ba449bd6180214dd0ebd87dec2fb61e3b05ed8541c757217d9147ac316414b22fc4907ac28ec3b4d3f758af08243a5eeb15e104974ddd62bc20a8e93bac57842b2d3b758af0822da56eb16af0af08223a46eb14dd0b698598c3e1e32150e694e5d62c3216bc94bac20042e120895046e82b4c2c161d4b04e587f2c19561deb054d8596c3eb6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91d0f0e8292418660a151c2d8556c3ab60b5b0a8582c2c3e160a6b0eb5824ac12aa16d9056c823943dd2345b8b748d9cc1479385b85a98784c7595305b844a82b4c3d9e35dd0515858ac3c56092b0f058542c16161f0b0fad829ac3ad61f1b05ad82d4c2ea61d6304718e1aa4d370801046e8e06c6f5615dd122585b6415b215fd0b4c87bf416a6095b0aad8756c3c16150b05858582c3a9617eb0fad8286c3e361e810fa08530474361d5d05e6820b43c9a1d6315994e86e2e120895048e878744c260a4914a28906e142a2cb29c0dc20042e120895046e82b4c2baa17d5046f824042dba28eb04ad8556c3ab60b5b0f058542c16161f0b0ea587d6c17960a1b0eb5824ac2db217e9047187f343b9a1cc90e8287874469528eb844a82b4c16a617530eb18238c7cd617e90b6c828ac2c561e2b0f058542c16161f5b0535875ac3e36386a9f35c225415a61dcb05e585f2c3c16150b058587d6c2ad6171b0b358e1ae186609730f39825543aba091d04724deae100208dd15558eb2c12b60b5b0f0587c2c2c160a9b0495853ac147a16d9056c8baae18fa09e90fba87c843d012aab840085c2411ba0ad30fd18318c14c60add10898e3cc12b6155b0ead82d6c2db20ad90f058542c16161f0b0b058752c13960bcb0ed58286c3ad61f1b0a758f72c123a0a491a1587a0450561f211615c297411e9342b840087d0429821fcc9415c2004112a17e90f40874843e420b210fba82ca43d9a0c9504424f72e10021709044a875742f9a1dcd046085fa416621d050524874a412a93acb8b848225411ba0ad30ba98a52c2ec61d63047182474147a0a9b0f4d8782c16160c6b04b585d2c29b6333c91a5c29245a7a0c3296a5c58745296178d1b914e52e11921f3094a5c237415a60b530ba985d8c3ac60a3d054d87a6c3c160b0b058d8536c61f21d5c9225c24ac77161f0b0eb182d6c2ea53f8b846e82b647ae615fd15414ee2e15a60a2b04958782c3e161f5b05ad830cc3c260b5294c5c26d411e9318b8548831442c813e8b84268ba2e146a23e89b45c7f9c182e17db051d875ec18763f7d1870882826917161d042687d7271171f090a7d8bb044bc5208b926e8fdf27e171f8d0bae4bc2e2d6216409b85c2f6c127617db0a9d82d9c2f4e294105d14b42e10021709044a8237415a638f30b6c82b6439d23ef30f05825ac1636095b108982d4c2ea60a3d0eb185a6c3d36159b0a8582c2c191615cb0ba58536c11160c330f40825cc3ce60b210e90825543aba0b290f64829227de708dd054d828f442261d5b058587c6c2c3a178d0fae4b3ce3b9a1fcd048e87cc271e708dd0515824ac3c161f0b054d82d6c42260a3c9db9c5d8c15d217531aa985b627ae7217304004b5ce1456092b0f0587c2c2c161d4b1b31485ce2db20ad90e748d9ce2d321e809339c23742e3e1e9f1e32825ac3ad62c738f0582c2c15361e2b0ead828f447660ad89fd9c5c2415a61ded05f6875742ec633b39f6987c6a476715fd05a94f6ce2e1208dd0569877b417da0a3f0e9f87574147a2eb39b5182c6a6d670c010f848534439a21e910650884f279670a310b044b2ce15a61f5b0eed82dcc186528b38ebe8746261670b0b0e85482ce100208dd0eea85f54183e0c5f1d984acce3d3a29449999c582c12161e0b0a858292c189638a29c99c54542e65293397ee8ca8c2d5d213384ad8556c3c16150b0bf587e2c14362f130f9885f3278670c010ae0877043f0924339cc087a6a70670c0104c883134174617670fb38539c10760a3b0a9d8321c11760a7b18718534415a20919045085f8263a71fe70b994874e4ea615049f69c2c2c3ab617529b69c7c242da60991062682e8c16ce17670bed820ec29f6082719b182074183a150c9fa9c7b543cf20c389ba9c25843d012753848a85d2276a716d305a385d9c3daa0af304d14b54e15e61ed49aa9ca6a4125525538a688e54e29ce153b053d4c54e788224c3051d8769c7c8136538626826442a193a538ff38305c2fb60a3b0b03830ec79253453847887b1248a715850f6a854542a09305385b387d9c2fb60a3b05ed853ec2ef630fd1c524ce4e29ba1e070bb3857642c0609a292c9c81742fb1399384d385e9c2fb6153b0b03824ec792536938ec382e1c2fb6083b05ed8781c79272d030bec4b24e11ba0ad30ba18230c141928938b8485a743b3a2d631fc24bc4e11ba0ad3063187932762717090b048282410620a2905244b44e10022ce31e718282272271f5d130985d7262271ecd0fae4844e11ba0ad30fd18218c3aa52613848e8787450852a138b1a853d264270b670bb387d9c2fb6083b051d87a1c170e1de705c28234c172615049bf1caf8c4fc708f51d71853d257c7176b04758782c16161d4b0f8d8dd8a4bc71e870bc3857143b8a0b2504824fb8e2ce20a489771c23743abe1cdf051e4eb8e1002160905048230479c717210f404b38e2c161d0b0f0582c2c2e963f629871c26442c4615b89fb1c292c16363763979187d724ec70b070543820e429f133638f8487ea418d2174896b1c20c414913563840082134490539638bdd831ec2fb61e3b0ff387d1c5345366384a58d6f24cc724a306004e98e3c160a4b0b044c98e160e0a87140e4f18e70c62c63844a827e429d2301c9c31c28ac12561e0b0f858582c3a96094b135149e8e112a15650e8e87444139123a38ba485ccc1326179d0f794968e100228a3044a4a68e7a021ed498d1c5d242ca21ea89f51c2c6c6c8636a38f0582a6a4d4716091e1e8282255471f8d1aa14ca8e112a1d250a9285fda5947152b0645873aa49470aa104ac4e28e2ee20a089451c2b6439b21f4104fc85fa25e4731850bae4dc8e12b625430ead4ec8e15a6161d0fae82c6c3e361e0b058587d6c3ab60b530ba98784c7c471d6306194b88e3a122b1517604988e180209a70bd385f6c2a7617bb0b03824ec15a21cd105ec8a0942fb120238b038241c3a0e17db051d854ec137614fb0e6387f9c10f617470ee38f40415a21cd10ed182e8c6c422741156049b0e3a26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99b0acd87c2c1916081b04458cc94136a0b0d05e687a042e820c0c96e7caddc11b935cf844a825545dba1f5c94e7ce43c411e2ea490e7c7c242f2616f10e768534c13ce1de70bf385f6c1476153b0a7d85d1c11f62c71048487b541962275297a7c58743b99374f846e8582c11161e0b064585dac2b36394f051e85a0c5425394f84418de0a529f0ad91651823d2429f16830441828f25c9f0ae304164d93e2e12160b0e858782c16160a4b0ba58c13a589f08010b04828243c623c249427cc314551d304f8b04828242ce20a3105244de3e2b920bb093c7c5b4c13c61f530b9987c8c3a053d8f860087c2466c630250568873446316174890c7c2f6c187617db051d82d9c182e34249547ceae468ee17d89147c5f6c68f13c8f86008a3d429b9348f8b0e8923e2f1a169d0aae4a23e621e16d29847c76742ab9208f8a6e82f6c1276370b0bed854ec16ce09e70bd38768c39a614d306018f2f2721f16d31a078c43e134e1da70bed828ec16ce09e7060b8a83e3b460ba30e698534c581f15b313584d03e29ba2ef70bed87f9c57ee1de705f3828ec3c761f670ae3880e257ef1cd30a698a1c46bee226d0ed14d7de29ba1ef51e7b85bd253ef14dd0b698734c69ee14d2977bc53742d8e09e70f7a85bd439a614d31e7bc55f43c0616bc9a7bc778c13c627709c7bc53742da6159305c9893c27eef1fff04d287a94161e255504574adde29fa0afd0ea248dde1132096e9ebbc2cac2e561e0b0a858582c3a96164b1351485de3b4e207713114b9de17b6093b0bed854ec2f4e3478993bc26842c812277860182a8a78ef167105044b1de133a1f2c9a3bc300429ba0a190b0c88b1260ef1da7103bc28ec15f6336297dbc5f6c29f6336293dbc53f414793bb78a6e87f9c182e17db051d82d9c3b4e2fb105d14e6de10623c2494dbc328c2ca214f890dbc742c3c561e9b0b6c82ba4656d3ab7865187de2556f3c2d044a4cade11ba3d73051e4f2de17f61d870e8c82112496f0ad31f038edcc6a0e21371aee828ac3c56092b0f0582c2c3e161f5b0f8d82d6c16a617530eb1830cc3ce62256909bc20042e1208dd122b82a043d123c571c6b8975c3c161e6b054d87d6c3bb60a3d122582b642bfa0a990f7e8326416a61d5b0585875ac7f0e159d05b94d75e6d163d0092ebc225411ba0ad30515825ac12b60ad904aa82d4c2eca15fd051e87a6c161614db0619879cc7e1538d7846e82b4c72ae1e0b05158256c15b20b530ba9857f412e61d631eabc28f418661e9b05858536a72af08dd0569879ac15360a3d122582b6415320c990b0a875cc44af161d0eae4f15e11ba0b1b163987c6a48af0801046e82b4c498e15d50eea85f5412ae09010b80877744c4e1d6304718859c602e3b17194b8757416361f1b0f0582c2c3eb61d5b0619825cc16a532978569875cc18661f5b046d8782c2a160a2b04ad8796c15b20b530f2285a742d253b17844a82b4c542e1d5d188b82d4c3ce60c3311b28a1b43eb53117844a8256c3ab61e0b05858a10c3ad62a64950bc5c24112a0b1b064d8782c19161d4b05b58a994149130178b848225415a6088916b389d9c3c161fcb065587d6c50860c330eae85c6c3e360c9b0a8582c2c19161f8b050d8792c3c561d5b05b582f342db20ad905a9825543e6216730a89858e414120b990514829e24ecf178b060d82c6c179a1d5d1d5287cc25acf1709044a82b4c3a520a151c968757242cf0ad3048e8273454ce0c331d5387d6a54cf1709056988c9c16a61e7304b98244c2ce6151317d382924754e1d4a97d3cce9c15b2152b0645873ac3ee933a7935385b641456092b0f0587c2c109609cb0fe5832ac3bb6094b1b9382e624d4f32a71d53c782c2ed61f749953c2254109609cb0fe5832ac3bb60b991993825543ad60b0b0f258dc9e2c120b711a9385ee4165133278b1c8c49a464f0b5b0f85853ac3ee93527856982e64424e16731893c7e4414f12127905982dcc16e21fb905944989e2e120895056985d4c12b6155b0ead82d6c2eb61e0b0a8582c2c3e160c8b0ea587f2c19561f5b0fc58286c3ad6092b0aa5877342db20ad9048e8787429d20a4906198b3cc142a0a0904aa829c41452163905cc82c8c14f124c78b8482374530e244b163185b6415b23f8b0e74877f42bfa0a99064c85a641912098905a98256c3ab60b5b0bad8782c16161f0b06458212c3cd61f5b0eb587c6c29d6154b11c38fe1c2c3a1d5d0f4e8ae1a7f0f08950569830cc2c2a176504aa4ae1e2ee20a09109948e1e15a61d6306198e61c2b3a1d5c9cc3c5b343ee92987840085c2411ba0ad31c79828f415b20a9b0b4d87a6c3c16150b05858256c10560aab0a6d82d4c2ea61d630619825cc2ce6151316858304414221501053c82e626a0f08dd041e830f42fae1cf70aee8b42a7c0f305b1d0385f5c39ee269a9d03c20042e120895046e82b4c41f60a810f68857443ba216011d1d8256c2ab60b5b0f058542c3e160a9b0fad8776c17961dab050d824ac29d616d9056c898ec3f9a17cd063e87874147a17e90619877f42bfa1efd0442823d4192a0a5d05b9483ee10021709046e82b4c64760881060885844140215010644826247476095b0aad8756c16b6175b0f058542c16161f0b064587f2c3cd61deb0bf582a6c3eb61f8b05e5829ac14361d6b0f8d824ac29d6154b0b6c82b644c7622bb0f0e830cc43761dfd0f7e8b0ac3b1921bb844a82374147a1ee9047282554182a1fe505cc48aee11ba1d5d1b9d828f43dd20c7d0416877343e621e4d0f16828226e770895046e82b4c39ba0a99064c85fa442761d730f4e82554664a1d050be6484ee112a0ad30619858545d59263b8bb18baf2747717530bb18a3aa647708dd1c0d880ec3c160a2b04ad82b6416a615fd1d65480ee15a6160b0ea585fac15361f5b17ad8b76c2ea6385b1f114b76e1002155b0ead82d6c2a160b0b0f858286c3e36092b0eae85b6415b22cdb0f4085a645a952cdb840082b4c3e8214c105e6820b43c9a1d631e984bd6e10021709044a8237415a6) (ReplayFast.packedGroup 6 0x95b0a6d8c3e416a55fa1840082374c74215d50eea8317c12be08df1e2256e863c160b0b0ea587d6c3e36207eb1d0c2004112a08dd2690879a42ad21697059b87e3c2a9e1d4f0fa787b3c3dba47210f2990284178a0c550aca87f14124a0a250ec7877dc131e0a05051a8f66469160b75058d85c6c3c16150b0bf585cac14b668a13c509e8842d6a1e4cbc50c2b4c11660ae2b450c74e42d6a168f0f2785394439d40a19aee9fc8614561e2b3790c782c16161d4b0fad87c6cd0014721844a82f3c17e615250f41892dae64309a5046954c862fb60a3b05ed853ec10f63f7d1ec75348611ba0ad32c8087e8c18c60bd326109e882d2436a2128905248688421708b890cb44c16e95121840087a0c2ea638f304ad82d6c3c161f0b0b05853ac9a021e80bd10cd22c6a526480b510c20043d0617531c7982b6416b61f210f85853ac11e94c21844a85e54d04154218f058306cc90144218ea58786cc3820a48b410d4f049f821d1d0e88992043a62161b116a82722df830a3b0ef353f062e12161d32408306c14361e0b0a858752c2e36308f052454f0610020a3532408306c14361e0b0a858582c3ed66d010f40517062d6a34c2bce0c20042c161e1b0f40879c43b6a08acb0e0c59c458ed41c1848e828c42f995ec1862a92302dd830895049293a04b08248c10fae85d74588a7cc133c08782c14567f8112198fd8af9830801157f87a047ec631850f058252c15361f0b14b7824ac6ffd48c1844a826542f2a2bc5155b87d6c29b61e0b058585dac3d367f80b3a0c24d4147947418b058742c3c160b0b058d8536c3eba3fff0bae50d0611ba79411ca78abfce482296f051e824d429e94541ba208930af2837e410ea585d2c3c160b0b0bb587a6c52de5a40bf20dc90452de5a410bb5823ac3c160b0b2320c7d6c3e366c40ad20c2374729e21bf0a7a5c90615361e9b0f0582c2c16365c418a6d9b1063eba54410bae5d10641160b66aa20c5c2415a61e9d04ce88a12b083160b04458782c19160a2b0bb58566cff0308dd14b78fbbc15b208f52bc0c77f414796781840085c24112a0ad30ea582a6c3eb6296f15e287d742eba4581052482c743d920c330eb9906028b0308010b848225415a608890e948a10c3d66418184aa8aadc3ad6371f0b6c53a0610020b1b0f8d8782c1616160b054d878ac11d6296f0a7a9bc042db27c818a6087a02b90369011e8f8c27c163636a3330059206146a2f4ea240c53a469f9788193aa85baab1030801052582bac2c1217410506582062c4609911b698954c17456f018400878ac11d60ad90f90823d28e030b670fb385f6c14761fe70ef3873b46a1163018a7a87d742d9a1752ae80cef7c10016d0184da82dd29a030801044a854943d0614f50a6085b62b2033f3f15bf5a406a002296f33009f8043a964e01157f5f806d0027c010fad938063c6a1e0b0bb5853d2cc0308dd058d87c6c3c160b0b0b05823aca40335630a7a858d414797c0184009a0043eb614db0f0582c2c1456176b0e858dffc3d0168018b8482b4c578a3ffca800c7a6c4406400185858bfb27fff17091d4c82b4a6fff08010b848225411ba0ad30a7a823d4176a1f21056c8536418aa0c7d0bae87d74147a1e9b05858536c75312aff8400823743a96174b0f0582c2c1456176b0e8587a6c3d02296f0a7a823d4176a1f21108f4adfe10023ebf184f889fc52fe207f0ea58f9fc2e95297f840087d6c29b63e7f8f0582c2c2ed61d0b0f4d87a0452de298a913fcaefc40fe1f5b0a6d8782c1616176b0f4d8fefa40ff2bc51cc24fefe52de27bf0e9a853d24f7f08dd14b78e5ba577f08dd0ea585d2c3c160b0b0bb587a6c52de14f51551886fe3a6a0a3c9f5fc200411ba0b1b0f8d8782c1616160b054d823ac52de14f5047a8aa8c136a30bf851e874d43d013f3f846e82b4c2e861f43046187f4c55be1e35149f85c6c2a1616eb0b0e88272527f2a3f0e88858742e12155d104e876747d3a0aea951fc5c24112a231f0575827ac3c161f0b0ea585b2c2c3a155d0fae876742f2a33ed05244ef7e136a08f514a785dac3a421e0b0ef587a324bbf17090b058742c3c160b0b058d85d2c3eba26df8bae874746f492adf84008857c51be1e810b058782c15d6161d0b064a37e136a161d1faf4837e2a421e8c9fafc58342dd6150b0fb588e7a76bf1709058d85c6c3c16150b0ea5877ac2dd61e8d0b0682e444e61215f98cf826d454be1f1b0585823ac473d2a5f8b848ee7c7f3e1ff50b6482dd41492176b0ece8782c3bd60a8c9fcfc5c242aba1d9d1ecf82922773f1d4b0f0585dac473f0a3505ba4f67e2e1216c9051a82dd4413a299f971887daa633f08010b8487a042c161d0b0f0582c2c15d60b1b0ba58a27c3b3a0a490b648e27e146a209c944fc58742ab9309f8b8482b4c3bda0bed0aae4dc7e29820b0b0475853d2563f3b1314498ee92463f1e3516494f47e2e120ad30ef682fb4147e155d17598a5ba423f0a3d063e853625c3f17090569831243b4a0ba50f5b85e3c183e171f0f4f8574c65dd381f999287732503f093b12c08863a403f0801047a853d43e4215350f404efbe14121609059087d043d013def8b118db4c706535ef8495854ac3e160c8b04a5873ac4fc53eef846e828ac2ed616d9063e853d255df3655046e4cbbe112a084d0f368edbc18aa24ef851a8d22c16361f1b0f0582c2c153608eb14b7853d276df08951f3782fcc3d0609551339875ac640620829cb7caa8c1479296f90a78237262df0a4b0bb589f8a7cdf08010b0e828d47d5e374f15d78782c2ed60c1b058d8316c16ea14f50aae876d42d06162d0f4082f343b9a173105714aebe11ba0a9b12d7828f42d0629af0a7a496be1106356314d7c23ac16161f1b1a474fabe11ba2e2f0f058582c2fd60a9b19928ccbc147a08831ab187dac39d6150b06458286c14b6152b05e6877342db20b0505714ccbe11ba16830a7a87dac39d6150b06458286c2a561dcd043e85b625c5f0801046e85dac15d60c1b058d82dd429ea155d0e7e85a0c147a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79090b2c8568417420bad0a798294af2130c010f84859043b821f51065487942c2133105102e8b1747e495e09a8f894bc2dc1316910414538263a2233ecbb04c270c29c609b2b304c21b4691d46098f6a9e8263a8e17470bed828ec17b614fb3104c5dec8ee14209844a85c4416ca09c8b604c20042e123c771cdb82922c8130a4b0f259e0263c160b0b0ea59190290134f7104455c02639da261ca804c73b48ee160098fae85d743c3a3aa516925bfc629ba16d3046a82b949ae2173304c996fc63e4608d30ef185af2e7e30993046954fc613461fb30f1150fc62b2616c4bef8c279c3bce17db051d853ec2e8e3d02b2f8c2d5458e2370315f2567c629ba1cd30a698778c7f6151f18ebd823ec2fb6153b04d387f9c2fce3508bb78db3c4a5e156f1987e82f6c1876093b0bed828ec2a760b671bde54bc650ca1d0905788ffc472123508b678d43c48e023f7d05ed830ec64b217db051d8268c13ce0c171abe543c62f4e60f18a9d824ec7ef97f718bc985bc43d896f719d82853729ee30c8b0acd828f2aee33ab70b9959dc611320ad8a3b8cfdf44c397b718f2887d42b6e31f090aaa8df7296e33c9d0ed8830b2a6e314dd0b69828cc2a2a1e230a828d3b29ae31f090b6987b5439ca0ae511d15e5c629ca1ed4acb8c300429ba0bd90bec821643f322fc4a0b8c734c29a6090314525b9c610021709040885844109216d70f36969c62c3a0a35060682bac2dd61e0b0a8587d6c2e366c7195e298ec298e30c4d21a89df42a8e309970f36911c680e21f5b0a6d8782c1616176b0f4d8a5bce761407195e295ec452de0a9b0f0582c6cc76157b1b1d882c6c3e361e0b058582a6c11d673b18a7a824d44f7d63b1856987d742eba1e1d1c0c5b6c66d82168ca6d8caf14e36175b1858d87c6c3c160b0b054d823ac52de2a1313df5c6c615a61f5d15a185d7283637ab104005fac6145e156104075bac62ac21df6a758c20042fee1e2f0647874bcf5630b6d06308798453d94ab18bf88f1b2e56314dd0b038599c46d942b18a8382f62f963089504269d8c4a002165514b7998047ca944b18ab082db4f82158b184008237452de3d7d0b6c8d16c15b140b18a6e8b40c2fb222f9193653cc616365dd10f8d55cc658f216d2b398c2254132a179515e28b5b43eb60adb0f058322c149608cb1351574c6140a29ceb698c2e3440fd4d318fc69bb02ea631e9b0ead9a4c2ca630b5519b185714533a1cfab498cabbc2ea54931861d8e9f471855131851d821eac2630c0118b887c22fc630c010a6e87f54106a0af4bb18c2134b9015631844a85d943b8609b2bd18c29846ea55a31846e82b4c15361f5b2a68548c615620828b118c7c2416ce14e70bed854ec29f60a7b181285d22c8630801046e8742c3d361e810af4828f2e06309ed0a69540c616ce08e70bed878ec29f61f4738e853f462f2609ecbbe8c863c5a0673d10bed85eec16ce3d8f132e8d092e7a314fb0ff38f63c72a63424bee8c54ec29cd5dd18f0582c2c3a961e4b1351557463d821d18b2e8c7f9c2c2e17db0a9d8751c2df671d199b187b52a3a31f090aaa8245418e61f1d0ba45bb4611ba0ad30ea585d2c11961e0b05858322c12b61e9b056d82d4c2ea642d185b19d342f9a30ae504f182e12d9a30a0b0aa18234ae9a31f632a68c30cc3c260a3ca268c237419061703051e5a346103e2cc50b775c3463e1216d30b7985aa43e297f518a6e82e0cc6a16f518bdd829ec2fb6153b0a738269c3fce3d0135a8c53742b460ba305fe98d46148616bca1a8c269c3b4e17a70bed828ec2a7617bb057d824ec5a063d8eaca8d724418a24951860082d9c2ece14e70bed820ec2a760bdb0a7d82f1c104e0a7b0b208f63c13ea09c1048652946e62216d2b928c237415a6175305a987d8c16c6151305898f55ae8a30801046e859a4152e1d3704278593c169e14cf0ae79ee42c0a30c1f062f8f262ff230801046e825a42f1e154f136e8a4f4793147919cc08f262f7233c990ea585d2c3e961e0b058587c2c1456176b0e8587a6c52de16d9056c9bc44147a6be11b395664613c61d84b4c8c53743ffe08bd0aeb87ddc157e15bf050582814ffc14e9184698210c796d56918f2c85712cd231709314882b4af5234a910b8456a463efa0a3cb548c778c10894a918ea58272c16520a48b148c7a74133a3bf8be48ca6743d895c918f8482d9c2ece17db041d853ec160e0c870ba4830e42dca09b8b848c2374436e77113788828f4d7c217e8b788c20045d5608dcbb88c200449fa16e91b3951c463d36296f10db56c46100e09591c4552c4613c608d2b988c202c2fe61732b188c7b54170a1f450a82574462e1208950a64824743eca156517275144612ca1538bc88c53742da61fc306118f372e2231f090a7d87a1c2f0e174904828d14adc2316d305b38c84cac2317db04f18c74a8c230b0b0f4d8a5bab42316d30b998284c3d2608d2a908c308c13c61f1d06395f04678c66c10ae08c2e4c13896c11846e8e18c46fa0a9b0f4d8566c3c160b0b06458292c2e96088b13515804616ca4011848e82722ffc314dd0b698730c15861d3305998743c2b460a6904d291502d7c30801046e824ac29d60ad90b6c877f429821f74b6f0c5c24112a0ad3052e824743c3a25ed052456786564a0894b4f0c23742ed614eb0f0587c2c15360b5b11d9828f2ddc33bef040053b86112a08dd05699858413e60a0b2670820f4187a1fa30ee9873dc15ba15dd0fdf85494d2414ce1846e82b4c9ec217dd0fee87f4c3aee09bf0f4198984100214f5047a878d44bbe09b50f4053d86112a6b610a9287cfc2dbe09f705e79a402d6c30801046e935842baa1dd5062f85b7c16ea1e8310c153586cac216770aa797202cac3696123909a404b8c209f6b4b0c23743dba2f0304fb9a402c2c308010b8482254bf420c81054085e243aee1cf72f60893baf4c3348b0b0e828d45262171ab930c782c1636348ab130c23ac16161f1b1a455718611ba0ad30f418f15c3eba175d0a8e8cd0c147a0a9b0f4d8782c1616) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3b0f338245c2e8e1f67045382f9c3daa76b90b519a6e42cfa17c33668853cc2e6569b98a6e85b4c2d7a1e230b2c828cc2b6608f9366882e4c3e2976b98a6e85b4c18ba09a305798a1c42e6609ed063985b8c2d7a160304518280c3e2a09f10bd05d2e629ba16d305ec85f64b2e216590b5e875f412fa43390b9999ce413460af3047987b54ee7308d337e085d1ace7316d30fb38239c14761e3b0ef387d1cd9a214f30f6a50ce67cba3054be9cc7c242da615910ba482aec2d76083b051d8781c168e17670ffd85f64b2e21ed50b8c85c5460aa1732b71cc30043e1214dd0b69832447e4a16910b208581c3c0e09070bed820ec1476173b0a7d82c1c2ace1fe7064385d1c3ece17490f6a8abb42e2a1d150b99830e4144630550b5c8268c2d7a26c5050185e82cfb30c010a6e82f6c3fb617db041d82fec2c0e1d4705b38759c17b217d90f6a87704b3b208b9060c8a6e4134559d98a6e85b4c2e323e6d0b1e82bcc2af20aa2bf6cc30043e1217c9256c82f6c2fb60cbb0b0385f642e721dc10ac852b66b9b217db065d8581c7e4a59590ac85736618021f090b698317429f615fb0ab387f9c2e926b5906488fc9471da1ee50b208241c2a0e1733051d878ec3ece08a7178a827b43de22ef0b5acd65642b220abb0b5d87aec10760a3b0f1d8781c2ece1ffb0b2385f64b2e278490af256566180214dd0b69831743b820bc10bec8781c120e1507041d828ec3c760a47043387d9c114e0be72b988579413463ab105d9827b4d9a2177d1fd85316618021f093b74967a4f4326999046a85f24eb322e771a3c85f6c29f6174921cc8734418a216410ee0832442fb21e070483820ec14760a470fb395cc4174543998fdd9bd4410760cb9052395cc2eb332d03057082f6c926215910bed832ead3331f090b698317491322d0305708554417b61fdb061d924c42fb6083b051d832ec3a8e0b2705b38279c128e0c170ac887b5417461da31f5e8592415e609ed1c1485ccc2f2668998ad98234a91330c010a6e8b9dc68f217db04dd853ec3d0e17870f238559c3fce336304829946414761ffb04838fc9417b217d90ee085c642c82097d0f509bd4439a16519860087c242da6087b0ba387d9c39a21ed505d18768c44420ca905798e0a43ca20aa30f5085a84b8217a19b20c948645a06347917db9cfa2a4330bdb061d85f6c147617bb0ea382beca65233633c54590663e1208d539f48b40c2ec20bdb0fed830ec926217db041d828ec2f760c4705b3856ec182e14d105d188884ae6216490f285cfa65cee0ad10fdd821ec14f66f51041d828ec2a7617fb04838539c7e4a40b0acf4d5ea4cdd25ee9046a85394a7520ae1173b992a2bdd34aa923b482b84451d76e98bd395e2442ed66e9860087c242da60c5d213491da42fb61d47059382d9c13ce347905d18768c5a060ac10aa887f6c18764931192c856443daa083b051d827b42c920af304a38305c705217330bc992c428ed30c010f8485b4c18ba0bdb04dd853ec3c8e0a270a9385a9c3fce2d0319b182534551e09070a83828ec3c76087b0ba387d9c114e0be70e6887b5417461da311108a7dc19520af304f68e0a43ca2085d0bc9827c4134217aca134c31742aaa14e50e728564415c22e771a3c8aa3cf0d317db04838541c29f61fe70a8b828ec3c767fa98ba38229c17ce4fa994fb9bfc413d957a9865d82aec2fb6083b05ed8269c3c0e73a996818aa3aa7530c5d2554823542aaa1ce50572974a42fb617bb0ea382c9c2cce0b6704f382b4417461da316818788c3fb60c3b192c8586410760a3b04f68e64c3a2e0afb060b9bfc295531f092b948592418d26ca90bd395e244c456ca9bc5485f6c17b62d033254c2b44e2522a8ebc54c5eec3a8e0b671a3c853443daa1da3168185d8416f26f298fed87944107615baab94d74a42fb617bb0ea394ca4c262176110bb8d1e2a6531f090fd487b54195214d0ae94c30043e120bdb0a7d8269c2c822d030ba483144551e08d13894d44c4120d5129844a823742d2e09d72f14d70a418aa3d993b14cd22ca0020a35058d9980416ea1e0b0e7e85fac147a62298ade9e884f85316b51789570a67f7a60092614ca9f41129742995bf8565aa8535fa10b97590a6100235ef0b6c82b64ddc2094b0f85853ac11ea14f50f909f202bf930c7505d65bf262a864c70a7e4c31342c46099125e482e8cc102595105289254297930b0337b88df8c134e1da70f2585f6c14760b0b0fe385f1c3e3609f50fae828746ca569c98f30831843d0171c98b8487e24dce161c98400823743d0279c10eda853f4668976c98426969c2ad93160705ec59b2659c608013a6496b263c160a4b1fb1828241696150b05f5933243d022d13106f533263c6a5880ba64c200410961d4b0ef5983243d021e3505888ac7cf1022c92b064c5c24136a1e8d0546854a4149217110e8e8ed7c3eb947498569830cc2b3a2cb2b5a4cd58c14794b498fb182d8cb461534985698f8f43b860c330ab98f062da9308950ee185d943a7155498400859dc2a9e0c5f184f82c6c3cc20c6110d6545262c161d0b0f0582c2c1636174b0a6d9a002ec930c5f292455926112a1625130151926102e0a17041d878ec2d0e1f07140e549262cee154f051f874fc3e7e3ea3184f5312629ba0bfb0f0b85c643afa0c72bc24cc1542e3158498f82856ac3b561e0b0a8582a6c2ab67f89a26885d4abf130801046e8775418be2e44abc4c54ec12762d02a3c4c23742b6a08f50a7e82cb29713089504ca85e5418aa165515e28b5b43eb60adb0f058322c149608cb3cc4c2824d8121608b4c4c2484b91149898400822542be609950bca831542caa2bc516b687d6c11b61e0b0a858292c163615cb12478ffe42ce22d55060482e44b91315410f405b2262c161d0b3a44c782c16160b1b0ba58536c40fd58898a6e8581c13ce17d90e698534c3afa3fb0bf84c28ec187630fcb784d5bc4a3e252f1046a997c2ce1315590f0c8580ca7e15b09860087c2413021ea10fa885f242b214309860085b4ce1a2) (ReplayFast.packedGroup 6 0x352d04d15ff5629ba73d50b1e8580cb4220ae70b73820ec1476176704b39ab54134573d58600853742da616bd0aac875f412fa1ea1366887d4411e645d5853d9f744134559d58a6e85b4c197617bb0b0382c9c2cce0b6704f394b542e6676d5b56a8268c3e4608f30b5e875f411a56ad58a6e825f43e721e22a96ac7c2429ba16d3062e828cc3dca09e50fd982ecc13466cd10e698300c13da16bd055685ab43c327b550fed830ec10760a3b0efd8759c15f631a305515ed5618022d030b2096c2417b17355860087c242da609a70ad38769c2f4e17db041d828ec2a7617bb0b038311c16ce1ce704f3856ec3ace0afb049d8b40c3ea20bd90f5094a94470262550519827943f66174904d185944154562558f8485794e562164904d1875e43ca174558b698539415ca479504d38769c732617db051d858643d0a166705b38279c182e1e23366885ccc11e609a2a3cac5374932a16190f42828642d7a75950ff38305c2fb60a3b0b03830ece75175958b6985ccc8d2a1e9316818234c7e7a7424a4cac317474a64695168185f642c0e09070a8385f6c14761e3b0a7d9d4128d2b0c5d05ed87f6c187617db041d828ec3a8e0b2704f38745c15f64fa8a64ac53742da60c5d39b28b40c2ec20ae10ba882f6c3fb60c3b0b1d824ec2fb6083b051d878ec2a76167b0f7d82fec2c0e08870ec38751c164e166705b38739c13ce0c0705338759c15f61707060b8561c2f4e1ed51f5e8779413da6fe5230a82c543c2a17330a828278cd9a21d850ec98e5d28c2b14dd061c930543db247650ff485af43b2668c504698280c13c63604a60ac53742da615d9055c940542c7a090319c98234c2b661e22a80ac53742d7a15590ef185e4cd9a16fe58a6e85b4c2f625de50aec94a942d7a73e5182a8e4cc2ab173e58b6982c542af217330be18268abbcb08010f848237429ba16d304749bd94162a1e150e8a85ccc2e920829050e876cc2f666cd104d18584c1806238120729239485ca09690eb48763c3a8a09311d3185eaa85cb0895046e82b4c7aee58e50b2a99cc42e8614c31a7e85ebab1cb1f5d167193cc291cb14ef04c78fef498523e54a072c22542c4a08250eb75bd9629ba0c3923b285c64ff0a16bca3b2c53742da6305504be8ed4c2e6573658600853742da65f853e3282d5466c665d10a7d873ec15f617db041d828ec2c0e0b670e738279c180e1d67061d82f642fb23f252cb88d1dc791e52a50aac85af4130230550ebe8f9b42e6608f336685f1963e12654523e293894c74a16070f038241c2a0e17db041d828ec3c7609bb0a7d8559c3fce1e7b04fd82a9c10f617470fb38229c17ce1f510f6a832a4e18a7b450ba458e9629ba0c5d05ec99c942fb60bdb04dd8201c144e15270ab387f9cb2e23c8f04a69d2943ea21fbb043d829ec10760a3b0a9d82a9c15ce1de70a7394a942ab216bd1b0e9d2e2a54b14dd0b69858f42c0609032d089a264134574a5860087c2429ba0c5d0f50879442ab20ca9055487ca4120615030f6a85eb42e8e0a3b0f938779ce0616725860087c242da617bb0ea38739c13ce1f510f6a832a43d4209790f28856ec3b760bbb041d828ec3c761fdb040b8281c2a8e16411e47855643e2a1e190519968429c4b1f090a6e828642c3216bd3a1285f6c2f7616070ea387d4417b22a8f0f6a832a42cb2085937945d09618020c5d05ed8319c3fce3477154785904120e1507051d878ec10f608a705f387d4453ee09a13462827b28f8b0c010f84853742da60c5d0bec8da4c2c0e1e0704838541c2fb6083b051d878ec137614fb0f438319c2ace1fe70f3d827ec298e0aa704338799c10f617470fb38229c17ce1f510f6a832a42e9270c50f289ed1413021ea104d08a7dc156a09ed346285af43bc630550bbe94dc42e6568c593c78764cd9a170c58a6e85b4c18ba0b1505bc85ccc134615b30be19b34439a659790b5e5ed16180214dd0b69831743ca209810bd8820a4113a1db30bd98c154d9a23cb104d15951671da56450bec8581c3c0e09070bed820ec14760b070643821ec2e8e0ab91fa987d42ac8b14dd0ff4830642d7a744505ed830ec2fb60a3b0b038221c39ce1707060b8e8048089744593628fc942c0e1e0710c085f6c10760b070ff38321c15ce4045861c9fe1662aa5a10afc2c3004134e15a70ed385e9c732617db041d828ec2a7617bb0b038751c2b760afb049d82f6466c61f510f6a87a8412f27908a2c2c30043aa20b5104a89ec14134e15a705d385e9c732617db041d878ec2a761dc1065d85eec17f616070ec38751c2cce0b6704a38759c2b0e093b05ec859043f320c590b2c854148e0a1ed53042822e413463b530551582163e1215912cec859243b9216193e6887c543c463b52a382c5ce4b6117b058f8483174a5f257a92a82855542f9214e50ac8828642fb278690b035d4162a2e7fa8aa82da414dc721fe905ed8c6742fb16905860087c2429ba0c5d37fc82f6c3fb60c3b0b1d85f6c10760a3b0f1d8581c3a8e0b2704f3855ec128e1d27060b8789c17b217d90f6a8a7dc129a1dc10b0c827b42b2216bd0b248764c2cb20a59042c8540c2be270d10bd65bfe618021f0915478581c3c0e09070a8385f6c10760a3b0f1d85cec29f60b07054387a1c3c8e1fe705c38799c122e17470fb38229c17ce08390f6a91be42c8215910b24877243f9276b90b519a6e42c326a90a37cc30043e120a190ae08224443a61584a97cc30043e1214dd0b6983174fdb267d9371c9f9e413021dc1044885f642c0e09070a8385f6c14761e3b0a7d8731c144e15270ab387f9c2e8e1f67045382f9c2e92094d0f6a8abb42d521d150b8a85ccc60aa16bd34bc8268c2b666cd10e69965e63b2609ecb4bcc537418ba37ed1d548300c82f317ad04f65f9e618021f090b698590488f217db065d8581c3a8e3e6d0ac882f642fb259710f6a85a8c15e61fc90b2c9312415461733116e8759a88f31f090a6e85b4c2e7614fb058382a1c3c8e15670ff3820e4fa7216490fe49d2e43c0e09070a83820ec1476))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e739f8827b2c0bb4ced0fb39bf04da395f9da9ce8279c2bce1de70bed820ec147614fb0f4387f9c170e17472cce54e76893a09a70ed382e9c2fb60a3b0f1d8761c3a8e0afb060b8561cb33b33630b699f534eb9a5e4d38a6858243fa20a313d4e87b542b0a08450a8291a7613c63932bd4ec5c243e1216d30572873942e6617490539830a4149230a50ea58232c3c160c8b31a6512763e1216d327b6828cc9bda7d4d3ae6984742aaa5e4d38a682824fbda1ce5368e8268cde9a0c29053885d24db9a14fb0ac985f6c11a616670e739e932da3b0c5d05b387d9c11ce17db051d878ec29f61fe70a8b87c9c3e8e4fa8b08edd734e29a7ded0a6e9793414121609043887f44c9da1da337a6830a414e26dcd0ac985454d79a1de30b5e900742fb61d3b0ea38231c3daa0cb50ba882d4418d26531061087964c261401d860087c2418ba0bdb0a7d8978c66c617490f2c87b542c820b470448820ec13f60aa7044e820a2fbdb14dd0b69823ccb7e14ded8a6e83174189a5f6d2e56933b416ce1f67047385f6c14761e3b0a7d87f9c2a2e1f270fa38cd8c53ee09ed04c98234c3bc616bd0f91935c42aaa151532769d6343fa26cedaf268582299db1da31a1287c8c776d64ed85b385d9c11ce17db041d878ec29f61e8705c387d1c66c62452afb6c2254d6da08dca7b6c225411ba71cd285683134503e6d6d35b6c7f74a852172f0b2a87e5413f22ce32eb6d3f242f5d6d6d860085b4cb95a43ad3ac6959b417460b670bb3998b42fb6083b0ff39cf443cf609170b9985b04a4220bb0ab36c30043e1214dd0b6983174184679110fe185ccc17261fe7040b8305c2c2e65d11cbe8534c2fb6083b051d854ec16aa09150bdd82c9c16ce15bb0e9387a9c2c4e16fb0ba48217413da1da304a68f63c3d220a030bd68534419421e50a1d6c537418ba5e4d05048582410e21fd1331682e8c3b4634253c888300c14061fe7040b8305ccba214d30bed820ec14761d8705938749c3d4e09870b138561413da094d0a8285eb4122a085cae56c22545e7a5e4d0b04824c4131e082f26149bb0413f22ce327e487abaa15b7d4d3ae69c5343e1216d3062e97934eb9a0a090b04821c43fa24e2d0ef18278c2e661fe7060b8585ccba217db051d854ec16aa1efb0ec38329c2cce09870b7d85614113a1505048a85d24105216910f119c8b29c5b6bcd3b16db73414e26f4cb316c53742ece6e11041d85af4170e6a90b916c53742da60c5d37a6830a414e26dcd35e68778c13c616bd0b9982e4cdc221fe7040b8305c29a609a30bed820ec14760a0305938749c3d4e162704f682174129a17acb5e6c317411a61cd3042285e4c170e09ed041d85c9adb9b1d8f15bf830baeb9b0895046e83154124a3d9906479d8a2d39b15bd3e1487732e39b08010f848225411ba428d0b0b854ec2df64d4d0a72873942e920c2937a687e5418aa09252a148323c3f9e3d9928a494004146a3e55330082dd42e361f1b0e7e826d42a160b0b0f40990c415160b110f1887302de9b17093ea6979342c120a3105248752c1196458d0f058322c5a4a634d858d82b6c59d97d4d844a82374f29a0ad2a6a6c225411ba0ad3179e9c534f29b17430461950a42caa2e8ab8a6d79342c12093104c79f2c4105d5e4d85258792c3c160b0b0fad87c6c578a3912bd26c53742cfa1e230a728284ae49b0c010b8487c2429ba16d3062e831347b1e0ba31ddb8768c3f661fc30b118228c14060c030b018234c29a609630509827b439ca0a85051685d242d8a0c29394685344158216411b5982a74f51a458d05249d634c31a3cb2bac6c2254104a09250617516363a9608cb0f058322c16360adb15e285d72c31b170905258592c3c16150b0ea585fac14360a490f2690702f51b08952a1485ebc2df2096eb946c7c2415521f290bd650a362da617330f7282b9413ca1fb305d98bcf411a61cd3044a8237415a65d0d04d182e8c124648e504988582414961e4b0f0582c2c3a961f5b0f8d9b4c43fba17430461950a42f5e16553364574363e1214dd062e82d9c2ece1f670bed820ec147614fb043387c9c2e9209ed0614828b43b2616bd0bbe830d491ca17090498858241496164b0f058542c3a9617eb050d829243c9a2130b606c53742da61ea52638931648b0a4c95046a85554e8aa5db51cc98e94c9dea5ef50b99827943f660bb336689b7d42fb215d9168182b8412060bdb0b5e85f6c118e1fa7055a85df2dbeb1f090a6e8581c120e17db051d82f6c29f61567043d87d9c5a06174904d19ecd43ea15ef58b69828ccb5e94ef584f382f9c2fb61e3b05ed8541c79255af58a6e9a5d42c0e1e0704838541c2fb6083b051d878ec17b609bb05838289c2a4e0c87052382b9c10f61f6704538b40c129a1f513bba90dd4b42216bcbbbac30043e1209a30651830e43d7215e50b2487944134216a12aba50dd629ba0c5d1c58859f413da09933668555d62da60c5d0479873cc82f22870b4bac225411ba14dd0b69831742fb215d9168185d8417b61fdb0b1d85f6c10761e3b059382d9c39ce0ac70e938789c7d7a52a5053a8253413da16bd05168264c3d7a08d304b1859f413461cf30bd6821c4d76a0a09062a8589429de098f2800828d47b320a3d0f5a82dd2d76b0a4b0b258782c2a1617eb050d87934c9015db5860096ad43fce0817060b85f6c10760a3b065d85eec2c0e0c47059382d9c13ce15bb061d8769ca5aa2d030fa882f647e4a1ea1312a56ad63e1214dd0b699cd54b3aa17db05ed853ec2bf608070ab387b9c5a066e35051987b9413ca1fb305d985d24b66a09070a83828ec3c76087b0fb382f9c3ea209a336689ecd62ca22276ad9ac537417b259711e479e4d42bce1de7041d828ec1576087b0fb396c24134616030aac5e4d6180214dd36688734c120615590b2987a842b420aad0f545b8d62da61733331a8fc94b86966358a6e85b4c3c0e09070a83820ec14761e3b0f3387d9c17ce76d4ae1ac2f64b2e23c8f3fea8579c3bce083b051d82aec3cce087b0fb396c24d5aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162538b15fb8e112a08dd05f9831542c1227e33240824c4ce457ae3a0b18753c3a3e0a5f0f1f9010aa5c70801046e9458cd2c614f5047a82c2c2b6a1db50e8587a6c617d78e3840082254cb065e4d062a8f664b8c614f5047a9c88c2a6a0a9b0f408782c2e420b1b188982022b6c7239f35b1c200411ba1fff04ba873f43b6a09830f40856f43c620809049687f32cac71f5d0bae87874123a6690b4b1c5d2c3e365c40b8b1c26f4f14151638bb59e02411d54163840082374ccc615d50eea8307c12be3c44b331c225498c60b370adb85ddcff054a63854d87a6c3c160b0b058d8536cc7615c638e858e6048e814c638b848225415a66fc30ed287e942f1e171f05448574cea460bf3062a85954df455fa3970f828badf4708dd32d18582c2e161e0b0f858292c2ed60c1b058d8316c1036160904988d23c2c3a0a350f26853d4ce461dccb2d1c23742c3a0a353a518c5bc29ea1e0b0fb5853ac2fd60a9b0a8587c2ccc021d8b0b9585bac14360a5b04a58d23c2c121e4d0f18824c4c9020ae3043e85ef43a72377cba51c23748e460b750bb587dac29d61e0b0a8587c2c2fd60a1b052d8252c2c122c4f049887934c90267238ade82b8a8e4708010b5a826d43d021e310b048292c2c961e0b0a8585fac14361e4d05e65d48e112a08dd0fff9d08c124a1d251a4582c6c2e361f1b0f058542c161617eb054d8286c11d60b9b330085874146a0b750e7e9a7341305722384008237429ea08f50a9a824d43d020bb5051e5d08e10020a351a4582c6c3e361e0b05858582c3c9608eb05048582416ea1e311e715bf0e11ba0ad32361827cc39aa0a0b1e8087f9c182e17db051d8581c18761da73ae19270c2e8608c317455d70e112a1d251499959243dbe16373fa89cea2938765830b4b8293c179e7383058187a0c191e2d0315478263c12626ceca361c20042e12089529c19150c3e9e1e0105e782fcc3a4a73831f2a82c6c2e361f1b064d8782c2a160b0b06458752c2fd61f5b0ec585bac3c9608eb05b5828242c120a350b0e828c416ea0a490b5a858a43c9a4fc104a98758c8e92170d0606820343e225543849c878e412a94543844a8237415a640430ba187d0c118609bf05f98749459c66f83040096b2410961d4b0ef59d10cf8860b0b0f25823ac16ea09b5158f8b44af88717090f7587c6c4dbe080cba21c20042e1209750f1a87a343d020b910a908292414121d1d1c5e5010e112a7f83af1482372bf071d2532c15be0e6fc61e4b04a58552c16161f0b064587c6c29d6175b31805ce0e7b322f82a9c1c75348b056383852c85af2870716d3062e8564c2f26173304f68278c39a56583af2698a0a8b070895046e944a4a9060a4f0eaf97934c5060c551ecc828d4a002348b330082dd416361cfd0f058bb8c2fd66228a541c5c243a96211113b658a0e7f7a4c290b048f6643eba1e310f669c482a907747d05818550c1086158337b88269c2b4e1da705d385e9c2fb6083b051d878ec2a7617bb0b3d87bec17f608870ec38751c194e09e70f0b856ec180e16870fc382bec2e0e0c170ac3824ec66c67efd230187f44fc062f3d38a6824c429dd7e038b6982a94ebfa1ed5200185ccc13c67c02a301c22548406172f0492828d42c3a16093c4088272840775cd36765f00e18021f09042282e14c62215050f0a8245418721749300193a44c6fa09813c845800e2d223154a001c7c242a2a1715058a9d6342a0a174939fe979342c121fd10ac2928f4170973fd844a823743fba172f05f7825bc5ae61ef933b85d7f63e1216d30aaa82b9429ca1ce50b99820e42e920c29387e9d734d1f97efd8f8485b4c189a3d8f2b3e82a9486fa155505728539439ca1733041c85d24185270fd347e9d634536e15933d4e979344cc60a310404821c42b8968fdbd4e97934796570fd844a8237415a61fdd0fa18230c2e5e17af0492827e45ae60ad93214974043e32364f19998eadc46ed637daae88300286fb1f090b6987b54a2fa17333c888278ca42251d10ba485414a6527cd11e1982ec2a2fb0c010f8485c54162a17490f488534411421e50ab3ec225411ba2f3d2e5687f742e5e14ef04988582414961e0b0b05990a42caa09f92eb65d1f6d81a587d05e282a94fa9a714cac3ec5b4cbf3a67dd3ea69d734bc9a714d05048582410e21fd10518926f415ca1ce52ade85cccf53a14fb057d85f6c1476166705b38279c3b4e6ad53ef68268aab7b1f090b0b854ec2df6174906149bd32937b16d33a1e94af4134e1da705d385f6c14761e3b0ec38751c13ce0afb060b8561c66c6173304f196572a57b0c010a6e85b4c18ba762d37a6830a478ee553d0bc99b4f413ce1de70bed828ec17b609bb0a7d8289c2a4e16a70ab387f9c10f617470fb38cd8c129a085d0b9987b542f5a1e15182a85af418ea4c3d0b205b4f62da6453d2b088234aaa7b152f0f278adfa8a7b0c5d0f7d82fec3b0e1d4705938329c9c7a0b5532e8900f49fa229f6a71ec7c242da61ed52d1e8278c947a3fdcad1ec234c3e8a0b84a51ec537418ba1d7d04f18227410521691044887462987b1ec13c845d0f6ec5a15930a8a900f42fb614fb0bc38cd8c3d8a1ed50b429dce2807b1d4704f387b5411a633630b429f24439f567dd8b6983134503e5f6d2e569c5747bde7add3cee8269c3b4e17db051d8751c16ce0afb0ed18cd8c5aa579dd8600853742da64ced34ae85d9c3ece14f30b8a820ec147662310bfd8779c3d8228b304695eb76e5ba74dd04f38e8943bcd72dd8b698269c3b4e17db051d82d9c182e374105d15d376180214dd34ae82d54aeba0ba31a12825f43fce16170bed854ec2f760bfb0b7d874643d823d8eabaec30042da60b670bb38239c2fb6083b0f1d87a1c3fce73d10f3d82e1c122e1f470b9987b04a42209e305d896576c62208d2b4aed9744a0623424b8aec5b4c11aa1555057287a14c8ba17330ff38205c182e16170bed820ec1476153b0bdd82c9c16ce1ce704f3877ec3f0e1d270b1385bec129a724cb22ec3174c0ba09a7144785f6c164e) (ReplayFast.packedGroup 6 0x98516be5f32e2da650cb0b99823cc15e6352d0a698234c11da16850f4287b1455da1df0a865c7c242da60a3305728278cd9a21cd3047682bb42ca608c50a629f3446f1e1ed4a5a5c7eb411da4c2905ef8d93c7f7a5e4aaea5d9e4c11296d4b84d287a942fed754b8b849992c2e22714b05245e52e112e160f3a855a52e3e3614db31455c52e1002664b254182c442ae21e80af25c58749f661d5ca725dac2c2aaa1d5510e75992e1002170914ba87e442f2231a505245c92e3f1a2b7ea925c26c43e1216d32f859e8242de239030484875ec2fb60bdb0a7d857ec7efa4f8b0f6a824542a2a658b0ba485ccc2e3a428aa7c5c7c242da615550572873942e6617490bce8e59411e62ef10f918314419465b10aec5c7ffc2d9e0a0b0be75d62e29e26130aac5c2e345979658b8f84853742da60bdb04dd853ec3d0e1e470a9385a9c134e1fe71fbe9542c2e9256f30b99829f42fc616bd2db898c443ffa2a953c8458a2e3f1a207ea145c5b4c17b614fb0f438559c3fce3f7d130e95bcc2e6635b105bd85f8c10765b710bfd8249c60aa6af2af85c761c170e17db041d82f6c29f60b7b23b85ec2e3ffe0a05055f5ac2e2f265e0aa585c269c3fce29f6a985c75ec11f617db0a9d8269c3fce17e714fb5d42e149a5d30aa85c5eec10f617db051d82f6cc411690b860087c2417a217d10f7b9b82a82171e6d0fc6940cabc17680b3fb85b82e14ee0a692db982422ac171f8d0f368adfa8c17368b18a95e82e2a6227a2ad05cb1c44c3a420b0b298534aa417089504b28811284171f090b928b88ab8171ff9175292fca98171e0b0bf55d02e3a8e17470bed828ec134e1de727f95a02e59fa14d2a405c734415a216f50f7a82f0464ed7ff385b6934c2bfe708950ab2900429fe71f250a698e3dc39a567f38fc691fce16da4c62bdf9c5b4c150e1fe72bb852fce66c60ad10e68830043e120c910b4888f042c814df384e1826caebe70b1316e782d4acbe708dd0fff858346e4a0c0cb4f9c5c2415a61d9d1492547ce4f6e1752b0f9c30cc2ac60a3cbf79c292cde421e4ab779c237485a20ad2bb79c7b54ade716d30422856142fc639330a825abce96e21d18a579c53743f061e430b5e58bce15a61f5d147c85d72b9e73d010ff38305c2fb60a3b0b038769c551d78f384fb85db43c6d68f38b6987dcc2ee60baca879c314cad2160f38b6985bcc29e60bacafb9c30042ff60c8704dc85ae43b820b18a3b9c23ec2a7617e6adb9c75eca3e217db04d39bdc2a6e716d30ff388fb4e2217d73860087c2415621eb10ba4824543daa1d470ba385f6c14760bdb1ece85dec2c820aa112525f9ce10020895046e826542f2a2bc5155b8b5b43eb614db0e6d8782c16161f0b0ee585dac3d3647112c588a5bc2db20ad9384887974e0e614c104f495e042ee970738400823743d0217e90f90831f42ee96fb38b369e6229f6717091627826741496164b0f058542c3a961ccb0524828c4841163b38f0685d043e617db38b038541c2fb61e3b0a7d87dec58e20b08a2d9c769c7c0a390cacd9c581c120e15070bed828ec3c7609a70ff387d9c17ce28711abe8268aad671e0d0a9c82f0a8d670a9b3a4487a6ab5673d992e319298ce44572b3846e94004a29266010fae85d747c861e0b0bb594802a96708dd059a856f43b9978b39d918a52ab1673e55058d85c6c3e3666010f058542c161617eb050d823ace6657733846e828d416ea16b50f5a8bc4c147a15bd3d105ccce473e08dd0b5a87ad45e260a3d0ade992029a67150b048d5d4ce11c61f30aa99c73546bad65338bb5823acf2671e0b058587c6c92671f8d35c95c4ce12260c32a899c2b4c2ea60b530eb18e672bc671d6333485b8ce4ef2172ca719c237415a6160b0e858222c3c160b0b06458256c29b6159b1577908ce2ea60b530bb18758ca9a14c338bb1828f2e8670895051898042c8671ced3784510ce3ffe0acf054f85d7c3ffe08052ee9540ce3ffe77d30bef9ff4e39da57d3102c8fdf29fa75ec1044a5df4e7b324340abe9c73b4bc1167d38fff85fc4bea60acf054f85d7c127e0cbf334987ffcdba65dd395bf822badba71d59044a9960c18aa16250fff9bb4c2fbe640928b19a58ca5c60b0b0e858586c17365b62b769c2004145a78e31ecc9718c597a0b1b0b8d8782c2a1617eb050d8296c3c9a7d13046e82b4c2a6a1e310fe682f342b7a0cb305715634e2fb2347705ec5234e6d7a59f105f393bd43c763477215857d4e140a7d9331a992d4cb6a65d530aaf8537ceb255b5385a185afceb254b538ad287c7c133e5912b1a9c313c399e1dcf2c895754eaaa61f8f04678273cbfc555538a6e85b4ccd2673932e299d64c197a16630f31830dc3dee087f05058550c3d4a08d304f382f9c2fb61e3b05ed8541c5a06625332c15494e189a3d8eb129c22542c4a082534685714e112a14dd0b69822f439860ac30aeb87ddc2b7e0a0b0aa187a9413460b670fb385f6c14760bdb04838b40ccb0667938b128209439de2cc50bf75ae4e3a961f5b103f5ce4e8726759315bf87cba87272b7f05575f64e169e0b1f0b1f82cfcbfc575938f8485b4cb22615a50632829943cae1db70fc78313c2c3e1e1f058f8227ccd26179f23498550cd5256693afc1822528d271e53254987a94d5272b7f0b1752a4e1002089532c197934f1c60c550b1282094124a3d992e3185dbc13de162f368992c4c2f26151f34b19958c16160b1b0b0d82e6c3c166b6305ba854d43d0261c90f3887d3410114b13840087b1410e208090f189f44e3d020a3536805b44e2f0e1f870bed820ec2c0e1fdb16818b312b2270c01044a853742da65fe30b3482da42ed21f6904278593c169e174f0a6787534cb0678e305e285894104a09250e9282c0c2b1e0b8f054785f3c2bb20a0b0b038541c2fb61e3b0bc387f9c114e0be721c19b3448d3a16c4aff1c5c2415a67ae30bf687fb42a9e0c5f051f8274c613e0b1b0b8d87c6c3c16150b05858582c15360a1b052d8792c11d67ee3391191344112a08dd3a11992045d16))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d4f0e8f8297c3c7e5d532e03d96acd3916c07840082374daf66ffb0bee87f742dae5b530f30831843d02160b0f059001e2c3a0a35057588272dff708010b849efec102216110fc4969c2f7f708012b7d856942f1e0c1f25a98798418c21e8126388582c2e164c590f0587c2c2c3a0a3522c28306c1636081b39b28d23c11aa15553a2a9bbee664a0b6f049882f32adf708012f26996ace5f61f8f0b0f9a724baa572fb840082254eb261e61063099dec3d024c71262c91614e6ca08d50aaa9d154bb6a098f1d2993bd4732609310b128d4249fe60c090f27825c43b1d677b8400823742faa4c71262c9161482f673650498823542aaa74550fb75b5ee100217093abdc7b443ba20b890ebb905eaf2f7080905258792c3c160b0b0fad87c6cd8e1417b8b0e828d4f4c20bcd15e2895a41835567b840085c24bf7616d10f68877443b120b890b8b826dc3cee1d770f1b826943cda55bb0f9b901ecc2c21fa1053495f4c18ee7a61283dcd23c525a2bc4a03dc22542caa7a60afdddceec134a6d4b0507879b43bee1f170a878203ccb564bbbaad58adfae7777c9b0eac9f6ec3cda65babeddc7f84162e0a570a6b87c5cab7756f12ead596eeae766abb34dd8edd4126d69bb9fba946ec4eea0896a8ddd06ec2bc20c0ea0ddcb40c17b60c3b049d85f6c1476153b05b38279c182e17a717a25aaee8a76773b2e9d9c2ec14be1e3f0487996ac14d2653323599c88c2c3a0a3505ba85ad4a7b67fdb165e5c2ee3e1240bb05a49056a81771f090b699056c10ca0c653b1d5dceeb6761f08ab9dc7c243f42453b259d96cee2a921d493aad52ceeba764d3b04eb8227c3c7e5d5b0a87574ee2cae1d1f2a9d534eecb56759b389d554ee2b4a5d5b0407514ee2d2e0b370fc78753cbab61df6b89dc7c242da65a3b3ead8219418ca1e570edb9d8ee181e0a69331dce4343daa285520ed568ee15ae15770487829a4ca6666db211dc2004112a161d051a9ff6c92662cbd0aae8782c3be6179529ed9a7cc29961d752704824843d017fdb858d85c6c3c16150b0bf58286c664a1dcd3dedc2f3412c61fd10e6991dcc161153db844a877cc578a1f5b0a6d8782c16160c1b058d8316c3fd6155d19929a7cca9661dcd05e682cc415c541db84838779c75724d9b0bec53b6e3eb61e0b058d99822cdb76533235985ad42d3a458d296d52b6e3c160b1b1a4754b6e100208dd056985874146a348f0eba82c6c2e361e0b0a85877ac3c361f5b0e6585bac14360a5b0f6d8af149f561e810f1085884195a158d0b09859cc29fa14d30619828f471da15bd2b1882ebafab7755b20ad5756eb3663ab933cd85f62eab70937100a966cc3af608fb1d5c85f642fb6153b04d385f9c9b35415b8b699916c112e6fc9262c91614e6ca08d50aaa9d154bb6a3a53277a85f64732637ed0e698241c17660a3b0b9987d9c716209a2b22dc30043e1259b31d5c85f64cf361e110488829a43ea217bb043d85f6c147609a70ef39366acf370c0122d99366c13ce17e70bed854ec17b614fb047d8b1c41612402b0e845366e82e214dcbacdc200411ba15d50eea82f542faa1d570fdb8587c14be09010b8087774141e2a7932198af143f3e1f5b046d8eb643c16150b05aa823541836091b3ef88c562f9370801046e9e6ac3f421e6d2d8d90c6c2baa1dd505ea85f543aae1fb7060f8587c14be095f048085c043bba0a0f153c829a471323ad90fcf56c6e100217090408858443f1216d72d3850c6ec23615a50b2b856dc2f1e1d1f0407828bcab56160b05348782cafa60b1b1a478247ac23708dd05699b06c3fba1f4304618275c2eee089f0f1f85cbc2a1e55ab0485829a42a1657d305f58777cb83716b5152c5b06e10021709044a82374cb56736b04b4855a43ad21697059b87e3c3a9e0b010f6e82f743bee0c8f053495f4c3c9e16b5329985874146a169d1247875d48b1a0b1b0b8d85d6416b21e0b0a8582e2c10960cab0bd5877ac3c36085b0b2d87d6c14360a5b15e2993acf5d6092904288305417ca0c9325b55ebae2e1235cf0f329744414920a290fc8832b42a8a1e8f0b098763c29a61e153ef8593ae15a6158d3bb5859cc164615730ea287a3c6b9e1d8f0f32878543daa65d13a055ddae112a1fff0b918950410f20c93040a92dae3ae20cacb9b5c2004112a08dd0569956ac2fee162f045b82cbc2b2e0a692be9854bc8d6616b5329985874146a169d1247875d48b1a0b1b0b8d87c6c3c16150b0585877ac3c36085b0b2d87d6c399616eb050d8296c3db6158b15e293eac3ac21e210b10832b42b1a14fd1a21859cc147a0c9305f292a0cbf570c330fb29d8229f5708010b848225411ba0ad30aa082504105a1e0d0459856f4f1420c33051e9e82c2a461f13120d82922ab577a310400596ae3a1640012e315e6ae3cda7eab0a6b8753c3a3e0a5f0f1f8adfc165d7eabbb559e2aabd574c0b058d5baaed2c6461129715daae10020895046e857543baa0bd50bea8255c3aae1fb7060f8587c12be09010b8087774141e1e2f153c859549dc178ab840085c24c1561f010fc485b5ca8e160ab844a99cac2f1e171f051797e8c2caa3ebf1a4559caefa9a6b2b059b8adfc116d6b2ba99585fdc3bee2b7ea995c29a4fa55632b86199d82414797d2ba69585a5c3f1e552aa695dd0a4d526552ba2959ff4caa79452bb2999e4ae2d6a239eac95c5a742d6a478919a25c4ae16da67d2a895c7ffc140a080504575f8aea8566c2b2c695b8ae18021fff04d385e9c6d7a39930bed854ec2fbe0a190b03824ecea96164105ec87e642add6c2b8b038541c2fb6602aaa15c2f6c187617db051d8279c182e29f6a415cf9547c622974a815c21b4187d602b9e7292c2a805715a111dc5ff2e2fb20bd937e5c5864c7054fcb8b69873d42d8e09c70ae39ef2e2fb60a3b0f1d87f9c3ece0be7150758f2efc6216c70f638271c2b8e1dc70bed820ec14761e3b0a9d825ec29f608070bc387b9c3fce1e7b0bfd82e1c2e8e1f670fbd82f9c3a0e1da31d5c85f642e327ccb0b768b1c41612) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65b73895824dc39da792b053b536de3ab25fa10b2a9baaacb6f69b7049b873b4956e0a76b4dbda724100149b7b65b87f842e2e16970b2b8755c39ae09d7041b9c69ccb5662b72d5b9741c112d5ab78e7687d5c956f46b3395bc5874146a7166b15bdc4ac112e1ced3c9587d5ad96f08dd05699165cae6e67370bee87f7410661d770b979f534ab5615610b058543c3c161ced058d8d23c3bbd57378beb9c722ce6f0801046e9ae5cd26e1dd505ea85f54176e0c1f046f85c043bba1e2f38d39a69c2ac20a0f0e7687e7ca0f63cb8b49bc20042e125e370f688774417121cf720bd578de2c3a0a35331b538de3f426b0736a59cdaacc6f08010b8482374f8ae1fa13b2b879a412d215690eb485e3c3d9e1e01058087b7417ba0c8f37589c69c2ac209a50e768793c14d2169d0b5a8d23c3aea0b1b0b8d8326c2eb20b590f058542c1916084b0655877ac3c36085b0b2d87d6c3b161f8b0b95876ac2dd60a1b0fcd8296c16d62bc524ab9935c3c1a15112e6b8263c9dae394b041653b5e112a0ad3057187b4cda920ab30b478255429ca1de51cb187d443b22776b0ac65735e2e1244810f8882b2411921704b26bc225415a61fff0f6182fd481ae78a1045991444178540d7844a82b4c2da61fff04169155c2d1e0bc30f9985acc12aa1f050ef28263c29ca1ed532e89f7c46e061f470b99878ecfbda08e704d15155e112a520b0a9c82d943e614957ad388203454b2168d0a8887b0c12461d9122ea87d42ecaf6857352b906c4cb56736b2ad59b52ad4af0a2f3f58956ac39da160b212bd2b6c123d7c57ac2b85e3c3d9e71a7389582dd43bee16b50e768793ab0af4057342bc237415a61fa3063185f4cdb0d4057844a9c4accf2e75b115bf87d742caa5fa2b3cbc28bc2fee6d4b0534934aad72f16770aa78317c3a7e309f0e9782c6c3e361e0b05858582c153608eb38235165e100217090569875643d4a78a70bf8990ccf12e1ded05f685fb43fda309f04ef82c6c2e361f1b0f058542c16161deb0f0d85bac2b1608eb0b5a964ac2d1a16210eb0854d412820c0cbc4bc237415a65f170fd18218c18c61fdf22e0950843c355f17846e82b4cf54e73170fa18230c3bbe169d0b5a82a3495b61deab98bc5c2415a669e70ed282e942f4a1fa5062b85e3c183e0a890ac48247c10020895046e85a742d6a161d051a8d23c1636171b0f8d8782c2a160b0b05c58212c195617ab0ef58786c15361d8b0fc585cac3b5616eb050d823ac16ea1d753df387e54bfce0a3d047e853f45b9e158d0656858843ae15fe7840082374177a15bd041687c148fcf15410f985ef9e100208dd26f3828f4177a15bd04de874e4105a1e0d0aa087c429bcf0801046e823f415fa158d063c8588410a169e7840085c24b5ce51e784088584483cf161d051a8303415d616eb0f058542c3eb6171b15e28d22ab5cf65ab38d398b9cff8e46b32e7358b9e100208dd0aea9ae9ab9cf58e70b0e828d4af4e0b750a7a85ad4f1cf53db3b995639e10021709046e82b4c2c3a0a352bd39c59c664a417b0aa087a04136a16210eba94f6c597a7a21058d85c6c2b7a1e0b0a859ba9c3a961deb0fad85bac11fa65678ac6876742b3a0a490619823247aa9716784008225411ba0ad30fff8923c2d3a16b5058d85c6c8b1a1d750f058542c3bd61e1b042d8596c3eb61ccb0b758286c14b61edb15e293eac3d021e210b10832b42b1a16730a7e85c8c18660a3d06498538c137a0be52cf09ea42af4f08dd0f6e82f743c9e16b537535ae9e100208dd0fff877542dba1ddd0fcf875d413061d9b05cd8782c16161f5b3cd3caf14d2c559a7a70487a02d34f080130d382372e34f176b16f68f662c34f15d50eea82dd2fd4f08951f6e9958add4f1fff3299875d413061d9b3c9982e6af54f08010b84827443ba20b890ebb831dc2d6a169d0b968786c12361e0b0a8582c6c11b66c70bc53c20042e126947226397d1c3f425b1b3abd82004180208dd062e9bf1c141e1df70a878203ccb564c71262c91614ca6646b30b0e828d4e6ca08d50aaa9d154bb6a1ff70bec8581c3c0e09070a8385f6c10760a3b0f1d82f6c167614c7043d8229c3ea209ed0ec8828b4ff8e332520bd87f442a820b310f4082884136a16410eba83084a7b60cb5165e9e8843d7a0b1b0e71828f43c1669f3047e8b152ff8f17eb3a4487faadf8f1e61063091f1c183e095f33bd51f1e10020895046e831742bea161d051a931648b0a73650f32823542aaa74552eda85f642a0e1e3b0453827b4145a5ac70f40879a43ad2178f0fa78263c2c4a093120bd85c14664a4c0b0ad556b1e2c161d0b0b858782c16161f0b05758306c1636174b0a6d8206c413a6efb34005131e11ba0ad3041e830f43f460c630be985f5c39ee79870b8757d1eda8e0a0f0efb87c5c3c6e150f040785874146a50013299853d416ea16b529ed9dcccbd562cbcb6a3c20042e1259470f688274417121d773cbd5651ee3927ae2b4a3c235c2cee1d3f34235451e2e120ad33023857b43bda0bed046b8735c2cee09770aa782c7c18be0a3f0e9f879b43f1a155d058d87c6c3c160b0b0b0582a6c11d670470e9787a94ab7668478f0795524eb2570479e8f956ace44560478fc68237415a65a87041e830f43f460c630be985f5c106e1cf70b7b8567c2e7e1e6d3cc385c3c134a55bb36c3c32bccb0e61612ac3d461cab556587844a85954f441798784009861c3cc20c610f409461ea842160ab0c3c2254c9027a21060d8286c18aa1e0b0a858582c3a96164b1ade56a1e100217092b3d85fc42ada5a072e839d5ecfa0e6487058b85ddcf60e712ab243c20042e1240870f80822043f1216d704cb8558488e14087a3838237415a617dd04198227c2e5e156129c151c1eeb267b07bf58996acd60f08010f30831842ac20c8f0f1787a02fa0f1ea528835741e10020c010f8485e043fc20b490b8b85a5c2cae1d5704eb9701c8fe5510784009981c162e0b370adb87edc2eee65ab34e49c4aacc0f6c070fd09c724eb255a0784008535c3cee) (ReplayFast.packedGroup 6 0x4edb15e29817eee6672b2a02fc2374145a1e6d38d3828d42c3a4d9f280082dd429ea2bc50e7e87d6c29b62ee30f0582c2c2b7a0c1b0ff58e07a9b3f1e6d1a45828d42c3a7fdaa2cfc5b4c16aa08d516389f7c429f616fb0a698734c2fb6153b05b38585c17462c0f0ed159a7e2c1e5a9f27e591bbab53f1fad32d59f27ce53f69b7333154a7ea29255ab2de750a7e3cda67cebe4fc7784fc6263cb0b638271c2fb60a3b0a7d8cd8c7881589f844a853742da658ef0f9e82d0c39860ac30b61874cc16661ed70aeb82ddc3eee08cf0f8f8557c2c7e1ebf0f1e874f42c664e1f05e2853543eaa1ea504d282a943e5e1d0f0e779b87c171a15a30bb3820ecbee61faf04fc912c2dc3f1e75390f5387ea43e09430aa187cbc3f1a721f34c89a87e3cda4a1fb1e796f3ae43f156138955487ebbde1fad2a0f8743c39da0bdf2a7b82e34d321541fbd858268c16ce1f670a7385f6c1476153b05ed853ec120e0a7b0fc690fbc5d4a08ed05269702c17be1faf35b7996acbede4b4b23b79752c3e5d43efb8959f7bea29269b6aef7debbc3a1e7b0b04d182d9c3ece14e70bed828ec2a760bdb0a7d8271c14f66eef0fd08ba94cfed6eef86008cd8c2f1a46ef05269202a8ddf41b138955ebbee9de7b0b04d182d9c3ece17db051d82f6c29f61ee70bbd8779cb41574ef8fd09e3bc180a560b0f975e3bee88209a2ac77c79d4f39d68ef85ed824ec2fb6153b0bd39622281df17d926cd82f62bedf161d3dd75bdbe4aaa160b04858742c9ade65aaa3b7c2254124a255516275adbe15a60a4b0f258782c16161f5b0f8d8af149d1e1f5ca6b7c782c2a160b0b058d8572c2e9614db15e285a7484de1d5d0e86989ba82df17090ea587d6c14922bc50518875747bda0c08a337c28c418117a6f8400878843fe21e2d0f4082d041799626fabd785c2284df1709044a89554124a160b04858742c3c16150b05858292c1636091b0ba58536c578a1d5d048e829242ce20c0905a685cb2af5f091d1f719b7828f5f0c052add5eebe10020895056985a74691e5c2f24c4916341636171b0f058542c3a561deb0f0d8216c3eb61ccb0b9585bac3f361edb2d579fcbc3d021621049087884cc5e158d1d2a94abc16465faaad57c2004995e692f32575cabe2e227432a957c5c24112a0a49040a9ea42b95f080104a09a8ba995f1fd9399798cbc3d0164af840085c24112a16f92415825042e221e8105248205451797f2f84008237415a61fff04a0978baae5f08010aae8c2942ce20b29060485884b911732f840085884cc5d632f840085c24112a09410aa087504e8660a490b38830243f2a15950a9c5a4be100217090b1087e443d020a4904a09d0cabc5f154105a087834105a17bd181c598be100208dd049096c3ab45f09210b465a8be16820c0ca517c766cb7420b9aa917c55b4985258e4a117c53a42a717c2f8a8a82172b85f0c1b050d8782c2a16171b35c9590be39c65630a217da63c1129782f8f788b502b05f0b6d05075a0be3fca0c32a417c539413620b84a817c29a47efa0c010584874243d624fcf857885902ef9f14db3cd355f3ed91269b6b3e7dc92cd91255aabde7d173c95615bcf844a9d8c4a002165514b79cacac79f55ab21e7c582c3a161e0b058582c6c2e9614db184f9b4c28b9f310537b85e73e29ba16d30ea69d53c2f4616630f31824cc2a661fd7061b82bdc3dee09cf04cf8537c167e16bf0f369033c3f421f8d32d59c69cab5669b7055787c3cda9615433990829a413ce17e70bed854ec17b614fb047d9b53a819f724b05578550c3d4a08d30fc68279c2fce712b32d59c69c2fb6153b0f8782f6c29f608fb187e8b1c4da9f7009347b820faea9f56f705818550cdee209a70ed385e9c2fb60a3b0a9d875ec15f6093b28278569418ae16570f5b856dc2f1e0c1f0e8f85c7c3d3e0a2f0f369113c66c61f8d38958203c134a5009048f9d6c4691d444faad59fac42c1609a516389402484ad504f846e82b4ca71e083d061e87e8c18c617d70e7b832bc3cda55870fc69ae3e146a64811764853d2a71f089524c7857b429ae1e770ea78297c3c7e0b2f0f3693bdcec1e0c5534c7c5954fce5498f840085c24ad1e1ed10ee885e243aee1e6d20bd53a3e2eba1e1d1e9855a3e100217092947820442c2208490b6b879b4ed91528f846e82b4c9e1e17dd0fee85d0c1186172f0f369c23c2c3a084d051a88274533e14f4b847d56ac2c161e0b0fc685874146a0aeb040653c3e112a660f0b2a87e54a61e1e6d300756c3e3c42158d065685bf46885530f8400823743cda61f720879643c9dee1697059b87e3cdd6209a53afb5643e100208dd3b07879a412d26df70e6c5043e2c5e1597045b8323cac1e760f8fc696acaac1f33633e075983ee01e1e2f0b178565c116e1d2f0647879b466c6680f3e07c7e34836265332359828d4cb564eb136a59e3dca012152eb407c7e34e34e2f82b807c79b4801e600f8fc69ae5a801f47f704d29c7dcefee6eb1277b5dfdee4961df733fbc7e34e25547f7840082374e3ee6ef70f34825a42d2e0b370fc79d7dc29b26df785159e4cc3c5575f78fd09bac414d270090f2782134146a16b52f7b5c7de100208dd30fbc57543baa084d2f7bd94cc3ae96ef7b92593bdeab5676f78fc6996aaadef0a0528a387eb4f6ee15ed0a6b879dc3a9e1d1f052f878fc2e7e4f770e768577c3f1a54f7b2d5993dee34e68f6a27bc28d4f1ef16b5395b82dd2d1ef16b523599c3dee56e239ea87bc21ec3ece0ad105d1854443d861e0ca7bbc243c3f1a5a06abbbc30e42e9260030b995edde3f1a1f090b6993edc2b4a086506328295c3cae09b70edb87e3c2c3e0b1f044f8567ccb565e772ad5938dcd36e6d4b06079e9dc39da151eaf3bdc4ac181e09a50e768547cdf6e162f3d3bc22542bc20a690f6a8751c2e8e17db051d82f6c134e09072cb88fc94b1a63ab90bec859bc2b5e176f1e4785be412ca09ef05f285f14a0f67ea6b7dbd36dc11294fb7a4db85b44162e0b370adb87edc12ee17770b7b9c69ccb56))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x164f05a78533c2b9e153d0b9e879b53d82b4c17f60956acc79e47910e857fb06e496bec1844a82954e8a19ec18f8485b4c151e15d90b038781c120e15070bed820ec14761e3b0a7d8559c3fce0ae7043d85d1c3ece0be716388734c29a6249d05098264c176615b30f6a8268c15460b790e8a85d246eea1f093ed9877243ea1b4c1844a828943f8a158f272582e3b8983089505fb82ea42adad70104a1823b5218215d905479582c4aaa178d32d5643062da616070f038241c2a0e17db041d828ec3c761fe7057387d9c17ce1cd3124e8284c2b660a4d05d169d0610020895056998f7c13521da905d48795410aa0a5557208543c112e170f0507877dc101e1e0f0b07878dc3e2e3c990ea585d2c3c160b0b0bc5828ac2ed60aeb060d82c6c3a161feb0f4d8cc95bc82a1410fd6858742f1ac941b240828d412ba0bcd34f98738c116663b2d0a0de52c3cda88410bfb906ec82b5de418aa1879b5108217f6d720c300439dabc41042087f842e2e16970b2b8755c39ae09d7041b8f2643a96174b0f0582c2c1456176b0e8587a6d4482154364208565b44831e6d4420a09062b2e2775322d6f107ff0209d50aab85edc149e165f0eaf8737d4f021d4b0ba58782c16160a2b0bb58306c3a161feb0f4d8cc956082c8418f36a2106ab561f8d3fc06c106125e2f750aa1b81063cda64810b0e828d4f7b5ff81adb99dbc4dee217a730789cf7b5f030c01044a83104148263df05d4824dc39da690ad3c0c287c2cbe3c98c3c0c742cab564710ddc0d56acb161db8196b6956ab370317f979c07ae063bf25970d5c0c5d242d22171d29187ce065e4a0bd8d9c0c30043e1216d30b7287b942e9217330b2887d44f05e2ef0cec0dcffc29b9ed818fffa6c04161e156d52c082be5cb021561289579606ffe6512ad2c0c7ffd75020bc50f5287c94154a08af0ff782bbc1262c6816d8085c247eee160b0e8585c2cdede1e0b058587c2c149614cb060d85d2c10360c091992829c41492091d2ff985fd41799c681af26996ac7eeec280dd40c7ffd0e02e7010457b4a041606fb0134db82134cb55d2818bc697934cb56f0815e4070a06112a09310b1285823790308950fff8587591020aef2e1487e5418aa0a950aca8f9541636171b0f058542c3a961ccb3f158e64cdc561fe9043772206112a162529177c206100208950fff85874bede7fc72e1785f7c664a68ef246982bbc12621625060482f343c420b410f4075c063f1a43eecb80da6dce255e701844a824942ac2db00c380c7e857601fb018fc69e38b76031e7533fb76c063f1a6582cd80c2694cfbe0a69044a87ffc3cdaa8010befa9005280216950eca87e54ddee08af0fffa08056a021d093f5f958fdb2021feeda80c75ec3ef608fb0bed878ec2a7609a70a8385f9c81ddd9018400822543ffe0b090e8487f4410e27ebf30df85f6c17b6097b054387b9c3fce45bf14fb8534c5afa357d143882bbc2c26096320778781c10761e7b064387e34cb5677cf058585f2c18560bab0fd599afc190a17450b7c823a43d32086f1aaab1003040314dd0fff82c0c2f0616430b5e8269c3b4e17a70bed828ec2a7661feca00db3fc160663fed200c7e85b001c4018f8487ec417921dc90adc760063ffe724b0af0822bb50031fff33ff87e85a002724b04577400629ba30fd05ed830ec127617db051d854ec13ce0c170bd39cffc6a1167ff8a6e87ffcafa673df377b822bce7ff17830b2185af2c7ff6ef70a6e87ffc115e17830b21879b42d7a09a70ed385e9ce7be17db051d854ec2fbe61ff8ebd82bec12761d092105821c43fde1f8d046e9c69cef9e0b0b0a8d87a6c2d6a7cff0eba8224cce817cff8b4e85ad419596cff844a87ffcafa617df043692dfc3af61f7b047d94c2c2fb61e3b0a9d82bbc134e1fe70a8385f9c9fe61fef0be29d8fcedee55ab22179042a96ff1fff0584874243fa208710fc6996acef9e0b0b0b4585f2c185609ab05d587eac3d36517f3f5f979faa2ff1fff373f85f6cc37e5e7fb13f822badcff1fff05ed825ec160e0a870f2387b9c3fce783f0ff7971fcf8fe08aeb13fd56ac9fa66eaabe3fd56acac155c7f84008225411ba1fff0eac916fc29a62d7d25858a1c46afa161304b182bbc2f8a66bf0edc82f94d67e683f061c85d1410de1f190f4c8266417b21e81051e8781c2e6a1de9041d8321439820c870f3285444137145bf860082f9c9dea1e3b0be08541cad7e1640b0dfc581c13ce40eebf5fc3004134e28790bed85684ad9156bf8ad082f62cd7f0c010f8485b4c3ffe156f2cb88781c120e083b051d82b9c2e8e7f3f0b2082fc43c822aed0e8a87ca43cca0bb313b18321414260a390f5e82fa2fe7f0c01051085a842b421cf90ef282c542e8a16530fbe85662d67f080106008225411ba14dd0edc82f942e8a1f1904cc87a6417b20a3d0f408241c3d7a1e410ea0828ec2d7a1641189685d1c3d261f710f328c0a2ec7f40ef0457558fee47e1d7b047d85f6c2a761fe70bf393fcae47f14dd0e849e0fc2fb6160704f38534c5afa0b930e6285af43afa1dd8bc1fc2f6c29f6420ab41fc225429a62d7d0b098258c168a17450f02826643d32096532188c4b2cfbf1f8d2def879b488655bdf8f36996acab56512ab9efc269c65ca3ff0b1efc300429ba0a0b2c4f827543faa08350aab82d5c2f6e087705278287c3c3e165f0f2f8757c16be1cdf056f856041702093d059e87e34140a435f396f8550cd43e092eb96fd937c3f5a65ab235982934ca6654df0e76913dc10bd54dfb94f8583ac9bf50df042f831b42d6a43cf2359994cce1ed50df851691d7c2c3a1e6d051a91accff8e65333c73853d2cebf325d0f8451d7e3f4241b10b078269414d21e6d21e7994cc8475435fa14f824bc2a861ea5334f9657c3f5a65ab0e76993dc10bd595fa2cf85784e8be625f0f36828d42c3a4d9f15e287d6c29b61e0b058582bac3fd650f71992828ec82f6177b0fe882c22c4bf0c6d3be794524a0020b0b04759cadae8bf405f042f831b4ef9e50010585823ac3fd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc591a3b8200c2c8216bd0f9a82a4418418591aac585d8c3ac60b1b0f05968c3d3230b090e84832c42d620af13ac56c6463f1ad1919b919400489a2161d3c59706463ffe969105c6a7a458bc208aecf48d2bccb1a5ee9185ed894742fb60af10a78875ec66120b08cb48c53743ffeea91045792bcc3dea16f512c987ed47049ea918bc6b824355231d7b299085deb152314dd0b5288174e7be45413fa89ad444b261da31cdc82f637923095b3c998756b39231d6d0f41a184359231d6d0fc691acc89a2e490da48cb17475ca550b29297924611c633b3165e712463ada08e328008dc8cff11d8918fffa4244115e1fef257985bc44b260bd96848c9474791d90918526a4443c123096d4df068246180214dd0b6985c942de23105162e8d9c475cabbe12a85ab8459c221d7b05bd85f6c10761e870bc38f674157609050f6296c24120608530b2085af42e661eb1045ab8c4610e638dcd188c200411ba15d50eea8317c12be16df0f41875b443061d74c688c22552a22082f0f1285abb2a2308950a92828943dddc511b1ef856fb0a2360f33479ab84372231f090b69855542eaa1515048a9f5cc2e6617490b8e9b82322230a692a99af84342230a690526954cca056be11938e9cf7c528225e4f708d8f7c2c6dae118534918239c230a693d04940bc3daa1d7b0f7285b942fb65372e308c7535db018611a719956acec1dba118eb2830cbb4230c010f84829a416120ad10ae087724c261b211b1ef821fba42316d30b9982c54756e7bf30b4385f6c10761d7b0e7d99d7bd8230895062a8595528218c118f4da3783e82316f104e2896743a119411844a826542f2adb813f39610462f1a9fe0fc08c2cd43b99b811844a8237415a66ef305898544c147a0c330a8e875949be59011846ebaf8415a5a011dff094a7d00231fff72f08775b7fc30a970e9b94a7b3fc308010b849479c10021709294f87b443ba2417acbf0c2a6c3d361e0b058582c6c29b64db0ddf0c7db475ca675ecdf0c587507c1ebe185898544cc3e5cbe18f8485b4c29ca482f0f6a854142a2a5b71048a95ddb07c31f5d058d87c6c3c160b0b054d8756c55de78b2c6f0c756c55de0b52daf0c23743d364c333a9879786c7be0a36d2f0d8bcc16a5c5e18b0e9298c3eba2aef0f8d88774f165e9e1844a8794d43421e6d6270af38583c20a970f8b82ea4c7bdc1e1844ab1b84c7be0ba9042a829542a1e0897049b85c3c141e1df704078783c2c1e1e375d5071b86180208950a6e859a416d217690e9b8213c2c9e0b4f0a678573c2a7a0bf75270857641752094f567082a3b79c316d30b038241cf7961506d670c2254124a169d0bc691634a2927ef312aa9becb49c31d4d6260713862fe21d4d044aace8590c263df04d4856a43b521e55042a829556ec284214110bb085fec2f5616fb07fd86143e47af051777d875ec2085f5130a9e035ec347af0a97874bc109a2cb8dbb0c5c243ab2ce2155b085b44162e0b370adb87edc12ee17770b7baf98356c308010b84bd58532c208110608858442aae175722a08768c109a161d051a83034124616b50b4e8fb043b19f561840085c2413a21dd10bdb831dd30c2e0417cb0c5ad42d3a6e33060d66587fcc2178f060f8287c2e3e1e9f048fb11848c1609af0fc685a742c3ae460ff30ec985bcc1be61c31082923bcc31709046e82b4d84c28661063182f4c39be0a494c308752dc0821e0b060d61986100208dd6230b718413aa15d50eea82f542faa0c5f1b186c9862e12154f0f278292544c31f8d1a5c709873c421d4b0f0582134800ddc618b8482b4d0c42a7811e4c9182c3bda0bed0fc6876bdc8c3095d1944a1e0388c31fa13fc8a618413aa1d5f4450661868a823f7d192c8768b90c30c010a6e859a416d21769054b87a5c3a6e173704278593c169e14cf0ae79167d1f4283c1377b63e863e120a8f1bba85764fb66160704838541c2fb60a3b0f1d853ec10f61f7b0e6882b443a121dc917106ce86180214dd0516abe054e82166905b485da4152e1e970e9b8213c2c9e0b4f0a678573c8b3e1f090fc6b4685134283c1054785764120e7db316e2828ec3b92087b056862686ff8e5c2f58d0ccc95c081d1a18fd08ddd507822b7ed0d0c2e35c9421e6d044aa0a84c7be0ba9042a829542a1e0897049b85c3c141e1df704078783c2c1e1e370f8baea86f2963c990ea585d2c3c160b0b051585dac3a161e9b442085fdc83761d4d20ad60a86112a1669054b874dc109e164f05a78533c2b9e0bf7052682ea483626352f250c5fc55b820895441098f7c3caa0855052aa28843cdaf0a17790622870c42a780f850c20042e1208110608858442eae169d0b5a85874146a0c0d1f6085a33de4308dd0569b1c843f460c6305e985f4c39ee3c992a108752b8e430801046ea4c843baa0bd50bea82edc183e0c5f04af85c043bba3cb90fcf64c87ea420c77048f8777c13be1e4f1e4c8752c2e961e0b05859c69c1456aa20fa90c20042e12d92104e8877454a43169d0b5a858742e5a393104ae764862e120ad31a5ca788522423c990ef682fb42a9ec120c890c5e3c2d3a161d6090c257416364e810f058582cab559e21856987f4c10663c98e710c7f842e2e16970b2b8755c39ae09d7041b8f2650c431d4b0ba58782c16160a2b0bb5aa8863a161e9b4420628870842ec214110af085844247af06368217b84430c6d0a97608861802084141206f087984217b723d787cdbd84315573edd8265b9843b42123d7b90854f01b4218517874bc7932e4218ea58782c16369820c210c3004148208b71dba9d56b3043c82123d78a2e410bdc821945c854bb10430c010a6e859a416d21769054b87a5c3a6e173704278593c169e14cf0ae78253c18dac3c10547857642c0e15070bed878ec29f61f7b05f38b1c429a6161379e08f26527824d3305a57cf06ef9e0b0b0a8da4f066eea1d0904389f3fb87834a1f41e0c225410aa3c995f6085d2c616655aad6e0c300429ba0a2d0ea6abe054e82166905b485da43ed20a970f4b874dc109e) (ReplayFast.packedGroup 6 0x1517055d827ec190e092705538799c3eceab715db8a3444120a9a094db882a043da209d10ae8aabc3341308010b8487c24112a0881040883044142209970bcb87a0d08220b95052ab102412b6155b0f058542c1956172b21178765d9ae21f9712a0ab0c4172dc40985a985d4ce4a2161325a487e5de8221e0b0b78a82443e320a2b5c888236429d21d96d004c20057fe29b710540ae7c37fe308010b8482254110208110b08828042a02084d0b0e828d483ce0c0d042a82bac2dd6e3f10f058542c3ab20a9b04c587dac3ac244d10a7a74fc6192e15374db878fc610021709046eae7c564e208110b088265c3d06084d0b0e828d4181a16eb0f758542c16161f6b4608ad78413fa1d74dcf8c20042e121ed10ee8b87c353e30c01062682b453da2aa91054893f3c3a11e1f1844a82b4c109a161d051a9e984179a0855060d8286c3c16150b054d8596c3eb61f6b0b8d8556c89a2513304ae82d4c3aea1e730f5a85a4b55e308955a48aef8458ba3ae50ebd82dec2ef617db041d828ec13760807058387a1c3c8e15270f738545c157609fb06438249c154e1e670fb3aadc43e6e15250f41a10443d2a0b955db882add1ee216b70b78a824572220cb70a7485c142b561dab0f058542c2ab60b5325a485d4b1ee3725104ad8556c3c16150b0bd582a6c3eb61edb5c0882d1376e314dd7ab885b4b36e31d4d59387adc65d3a3c98d5b8c30042da67f51308489bd5d70217d905ec90c255c225b093daa855643d6208210f0cb8c4514e1cd718b78ae4454121f57184d8a25c429cacbe1570887f8c2fc6b4312b7985af42e6679090fc985bcc15e25fc8c4b8c53742da6524b041c8541554e21733533885af534e208030ffeb48456ce2ae1142888561415e27908db38c7c242aaa1ce51c9e89c934ce314dd062e87f8c2f0a0b8505be8d4f334e314dd453885af354e30ae50bf182e1314e316d3191685ccb64e308956a38876a479321d4b0ba58782c16160c1b058d87fac664a1d6d0fc6b4744c901f471846eabe4415a5d47184008237540e2d5b10aea8775417aa17d5048085c043bba1d6d6838878bc3d061f8d2f7b741c715227f5105c68a9e340e30801046e879a412d21e010f6e875b57922bbb10647a2a44fea2cab105c68263cff8e5c2f051a8587411c6381eddd8c5c24112a1fff0a9287a0c2ea61d63047187e34597a7fc70b8d8cc94146a161d3f908542cf4c208d90fc585bac3f361f3104fc823245cb9d5b1844aa96c42a4a9c90d2d8c225418baeab10f128309412dac6b10417830bdd32216f10ebd85f6c29f615fb0f438289c2a4e16a727c587e34ff8e094d57088cc94122a15153d109e98410ba09630fe898c442b59c6b1bfa8b2ac42fb20bd90eb785bc5a121eab18eb6aaac6109ad190e558fba44551d8ab1ef98827dc100208955858a9d042dbe0bcf0f36a3cc4132a1795062a859543caa2bc516b6a50443eb614db0b578782c16168a910bb587fac171a332520bd828d42c3a53db0eba9a62429e9b0b1844a9ef3d9c6216df05e7a3cc418aa16550f2aa5043be6308954008828dc10aa0a55572063cc6112a97314e1882155d8619731e718a9d042d5e1e6d45489fd44171ac6d105ec9c69c18de0a350b0e8200411bab9314bf09718cb1667fc72e178cc94179a1fd10aa082c243d021d7b137a82884136a17db0eba82f6c100e54b375c096a442ab1b931844a876a4172a3c990ea585d2c3c160b0b0bc582bac18360b1b0b6d87fac12ba332534f982f34c85e1f310588892d39c6314dd0b69ad24577c22c5d3de7875ec16f616af0bed820ec60a67f51308489bd5d70209bb04038791c2a4e1ee7055d8799c2fb20bd92184ab844f6aa5b093384670c7c862ec318f369bbdb5863b38157088cd743a2aab80da18c5554b6e217e319ae790c6112a0a556fa88f263086308950fff8775c11ee0acf0bafbdf4415f20ad5289587fe410debfd10bdfb184410aa3c991cc0a1e037fa308950a92875b50f02862105858f264d295f7d1844a87ffd17a21d597c6885efc17e6a6d16c488309557a20aef7748a7a4357a3d6d104b6a8b4317a308950fff822bdaba217bf2528ba3458c220aef042a8295479321d4b0ba58782c16160a2b0e8587a6d7701d5d1844a82fcd4da2152504b68225543a21da91e4c8752c2e961e0b058582c6cea62178d68e8c58743ac669f304ae6874703a2ee9160c8607463ffeac9105776fb462f7638052a8567b4617b6251d0bed82bc429e217bb0ebdb6843ada31fff7c68ab2442f7da6d18fc6a7d438da325934dc08a97410320bdb0fed894742fb6083b0578853c42f7615bb309885a44f6e1a2d1844a87ffc3caa0855052a8f2643a96174b0f0582c2c14561d0b0f4daee04115e1fff7c6885efc89a26ed0fc68d29453b0257d2ec68c7f9c65ca3908f468c22543ffee9910ebd85f6c3fce4a5114fbb18453b020855052a8f264115edf518f36a18833ea308950fff8317417e61d6d7628b4945d322ee910ebd85dec2fb60a3b04dd85e1c398e15270b53821ec184ee951294f94004115e58d358c887e54152a0c250ff785bc42c9a08dd0a6e87ffc39a2f3911f2a8764413b20b1b0f8c8200c2f321e0b0b5e855bc19561ebd16d27a5463e1208950a6e87ffc10aa0a551e4c8752c2e9608cb43108782c16160c8b04578256c3d360adb2c699134416a617530b09a40443fde16f1792887345e72209d9062c8200c2f320a750f2882aa41759f251862e8593364a30a3505e674946112a1fff05778789589223c990ba59bb4416161e9b22687b146112a1fff442891acc89a2e451057787895c921e451f4c8bba443af60b7b554885f6c107617870a9385a9c1676cf90c428c225411ba0ad3042a8f2643a96174b04658782c16160c8b04ad87a6c15b6af91a268908cb9f230c01044a87ffd792246b322689b224977608af2c69bb644184a1fef0b78bce4413b20c591785b3643e7230c010a6e83174143216190b2085af418ea50f30bfe82eb4122a7c2ef6c8c5d4d0b220b52e6c8c300429ba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe769846e82b4d5b529fe10b3bb9ea4613ddb69c9b4b2da336d3084f05a78573d7fc1cb698fff876fc11ee0a9f049fa804326d3dda946d498f7c173e8410c1b4c7ffd12d2b5696eb4c213c153e63df05cf6b5a618021fff0fc0bb84417adb569d2b4874dc169e15cf64b4695a63ffed9690edf823dc127ec968ecb4f76a4c7be8da904fbb25a77752f1a8c4b4c20042e121e5350b487b443ba27a60d0b4f79a4109e0b4f0ae7a17256791de698fffa39a43b7e0a9f049fb4f231cd3b2690516baea50cd1d669846e8744c2a5a0a3d0b1a875d30cd3169d0b5a85d7416361f1b0f0582c2c153608eb2268abb2364d39da9513487c7c2c7ea3c8d134d44ad78d2099f059fa772378d317090569ae1a567921ded0bf685a24d28e309f292485fc42e36150b0fc58286c146ab7a8dc34c5c24189215a50e8f82a2520d2080f33319a6dce4c2160ac834c5fc42c3a348b051a82c6c2e361e0b0a8585fac15361f8b050d8cc946c86b7a985e68773411c69a48f3d4c2c6c3c16160b054d956ac6c85bba99101945244f0644f6f5d4c237415a60863063187f7c2f1a0a6d0b4e85d7416361e0b0f0d91703fb5326c357a48f6cbbb5363df0f9f676a611ba0ad356d4c7e8c18c67a20c6d4d8f7c3f7df5a98af085a955891d5a9b1ef826fb2b53089505f9acf234b531f09044a87ffc2a9214f7053b8282cc7beaf8105d482694126df1a98f8487ffddd5215490ea487ddc29ee15f7053b822dc14161ea557c07baa63ffedfc955548313c2e9e1ccf0b678773c129e17cf2ec582a3c17ee154306029b52c39dae9e0d554c7ffd69520bbf05eb85a7c3ebe153f055f85efc2fbe08af05879b52c39daaca96800ab123595316d525288305cfe12d8d0da54fe0a5265263df5908bb8442b7e1edf061f85e7c2d5e088f0bc685a9410021709046e82b4c3ffe2b75562487eb47caa4a2f2e179ff1c44065149058d85c6c664a65336644828d482f6161d0f058542c3a961deb0fad85bacc0be1541676487a04a96609830aba823f42c426566c994c7c24112a16d304d4876a47932512b0ea585d2c3c160b0b0bc582bac18360b1b0ff58cc95c252086506328795c3c3e0c9f0ecf85e7c181e151f0b179b52c141615430e7685784cc75e129cf1482d7c15be1edf042f9b52c1416e428cf14e58a417be1d0f0f97856fc2d4a15e10e76b7e232c5308010569bc8a410fe0c3f0b1b85abc111e2b750bc685a9558921fad42147c8a6da960a0b511482abdc852152ed114c53742da615435a148598c3cc60c37041f87c3c11a61ced0af0890736853e9e10fd685e354851e4298ea6a9d03485308010569a10a62c3ac940fc14c22fc2bbe090f059787a94c7be15430505873b413523c990ea585d2c2bc21e0b05858306c3fd6b1a0efe4c225417528fc8f7e4d8f7c117dafc9b1ef830142d5d8fc98ab685e343cea43eeebe4c300429ba1fff05b485da4189e1ccf0b678773c2a7a094f0be79762c151e1ea552706cf2612da9dc8e9e4c7ffd7b92cdc9058768f277b92cdc90e8760f263ac65a30fee4ccc942f99bdc98426bb7257c919dc98426a3723db93089505d49f7bb9b9317f158e463726112abe490b0eb972410aac448f2e4c880ca29244d1676461726109aed49051a9c69d13922203226885ad43ae989c9844a821553a91b1c9844ab6d2410aae1c98426875b57c92220328a4913459d9227830b5aabb26146a1d74e764c2004146a348b38d3875d4163609210f0587a042fd615411992905ebb5930c010f84831746586ea49137a8581c3c0e09070a8385f6c10760a3b0f1d82f6c29f61e870ff382e1c2e8e08a72e798b1c484161eed04d88782411e21cf10ba48590439ca0a193b79663266586ea49137a8581c120e17db051d853ec3ece2c7105268808b81930c0105ec85f65de920c59050c8a003de937fcb0a6e6bd262ec6f810e7a4c53b440baff8912c982f658d622c71057d828ec1876284f1e47875bbb693814955a4829b47e29ab498426aaac4112a1da91e4c8752c2e961e0b058582c6c12b61e9b2268b47442ea59d49caa482253da931f5b056d8782c19160b1b04658f264530595498ed482e5479321d4b0ba58782c16160b1b04ad85b6c3d36161d58a4978cc12b9b149846e82b4c3aa617530a7e8244cc65581498516825b5bc91be498426a2923bc9308950426a292555621da91e4c8752c2e961e0b058585e2c3fd61e9b199291344dda2e1f14d24d1f9c1001ea498a6e8eae4df9617d8c524e4924793272b3110191343249308dd0ea585d2c3c160b0b0bb58742c3d36208322689ad235893205d120e89c75ff120a693d0497c2d7da2d8d175c471126112a08dd0ed48f2643a96174b0f0582c2c18360b1b04ad87fac3d36d1d1199285d4c3aa654b313db7fe263b4e3e0539ef77e26112a15bf31ef8282c10aa0a551e4c8752c2e961e0b05858306c3fd633250f36b81050c4215430f977ae262e120895056987ffd55120c490ed285e9418ae1eb70bc78307c2e3e0a9f0f4f828147a02ff8105cf8213417e61d6d051abe6242a4a1e250612b1ac4145df989f8c4828bcfea2cab10bec82dbc11d208e32c247c62611ba1e8357448782c2ed6095b0a7a875d42ea655ab04b08fa0c2ec64808d744c225411ba160b0bf582a6cab56332533009ae3c29ea348b0bb19a78414aa0a3d0f5a8a53b55130895046e82b4c3ffeb4890fd18318c17a617d70e7b876fc140a3d017fc087efc17e61d6d6644d9204f442eb71060d6d22610021709044a82b4c3ffee7090ef682fb43fda08d70b3b8553c18be0a3f049f8a604140aff810f9f82fcc3ada084d04ae82c6c2e361e0b0a858582c3bd60a9b0b758d90cb95e1e814b84c5884b45de709844a8237415a61fff4e8485d0c118616d70ebb832fc140a3d017fc0826fc109a0bf30eb685874146a23e9104ea78845d3a0aeace84c20042e1208954218828147a02ff81455882fcd53e2d3f10eb6a802577c22c5d1d72875ec16f6177b0bed820ec147609bb0afd8201c160e1e870f238549c3dce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8d796c772e63af6c4e90bed8269cfea1ccb9fb9ca52e42cd2164f7474752e6ddee0a8eca5cfe2e413aa17b705278597de5b1f8b9c89cba2e4166e1fb774747a2e7c17209b70fc78587c163eaf39409c858bb21731d59471c782e73e72bf397f9c875659e71ff39d188878bb7e73e8e90a9ba47633e73154f062fba3a35e738ed925dd73ce6176e0c5f471c7dce6100208816b9cc20043e02e8e8f39cc7ffd2272bd39759c856dc153e099f0602bb4e3d673f339059b87edc2eeece38f99cc57859a725f892895b54e42d7e1fd704e782cfd7c91bd398fc78587c113ece38f69cc5785aa72cd398bb6829b4653a150f76ac754e7ca721de1449c794e610025f895c9c87c042daee8e8dc9cc77843ffe7649609ca38e4e2560b0ec49cc315c2f1e0c1f0b8fa25a3227316970eab8275d9c71c139b8958743b02730895471c87e3c2c3e089f4eac82fcd9c73096d7474638e6112a86390ea78297c3c7e173f77e482fcdc39186398400823759fb215d50eea82f542faa095f046f824042dba1ddd7a2cb90e42fe2089505f9875b5b871bc398fd08b913b87317091a459e88482f641e7047185c6c11921f310a8587e2bc87308952c178283cdd4e0bf30e928f9541636171b064d8782c2a160c8b0ea587d6c2dd61f9b05b5822543ffe7a2111f49079c3ac60bc329a49550b9fb3abd90fd6b5f6412dad5a8ebecc25b4c7bedbd97dec8fe942d4aa110fdecf6b6416dadcd8edecc2db456e99bd985e2a1363d7b3970904006af66112a08dd0569879d507b20c3d0ee9a36a43ca60bf350b460f661002089540ecac7643be60bf304ca85e5418aa165515e2ad1645ada1f5b32998782c29960b1b330485874146a155d29ed875d4d3e609b52cd36c7679db21e5348ecfa3a4100208dd0eb4a496303b30895046e82b4c2e8608c36ad482fcd19b1ced9da2cb65a31db3160b0e858222c3c160b0b064582c6c12b614db0acd91345f9b1dad9da2c98f7c3f7e32fd044795f3cbea5f2d9a359af244597a44d1058d85d4c16a61e0b5e6c7f3674bc21752de6cc5d8d0791dcd98636bd6a4187decd98bae87d74123a37a4c66cf13653c421d4b0f0582bac2f1a161d1c4f713663ada3e8ac26cc22543ffedd590e92820942c4a09255a2cb496521b20b4f6ed4824fb21b3ff5904fb87efc146e16df47e47fd663ffecf590edf8775c11ee175f47e473d66180214dd0b6998f7c16d217690fb48313c2e9e1ccf0ee782e3c2b1e0a8f06028550c2bb216070f0385f6c107617870ff382e1d7ab217330a8a90fc37ab30ae52cc8775663cdad558ceacd8f7c2f3ded599d4e8da74607a78f3040785c3d2b51d5598400be56419020a8142ac71566c7be09f6c2acc5e35d1d1f9598b848225415a61fff592c857b43bda0bed0bf68235c39ae09770aa782d3c163e0c5f0b2f858fc127e0b3f6ed48783c3aba1e530a9287894184a0b1b0b8d874bc3c16150b06028786c1436aa590426a39a354b30be10ea1b3d25fb5209ded92cc5e3584b1d2598fffb75a324b3372328a49fbcd5f31c259c9cca716548b2178f060fba3a338b31fff5a2cba3a42c9e175f7a2cd8f7c2dbdb4598fff859a4159e63df05e769166112a1e530f1283094100208dd1a45828d416361f1b0f0582c2c2c161eab0f25823ac3ab6160557ccba3a43baa17d50eba8554cf441af998400823743ffe16810b34879a412d21569064b85a5c166e1f8f05278753c119e0acf04e78780416021edd05eea586587319399846e820f4187ae8e8e1ccc22542c3a71a70fae82c6c2e361f1b044d8326c3c16150b058587c2c19161d4b0bd585fac2cb61f5b0eed87e2c2e560a6b0b758286c3f36158b0b5582dac664a9e990e9285494146a7a210aa98758429e99e99856982815d13298990619a9a642e12417b3d1085324ea65a6998b84822543ffefc99051a905ecf44214f505ba8238c12a61f3104648783483ce0bc30b86854e42d2a4748fe4cc225415a6cc9904aa825cc56120b52e64cc75842e1208950fff827e416b20bc30ba9828d482f608e30f0682325349198998eb19e883d1331709044a82b4c2fe2bf190f698758c3aa641c10b49829242fca0a710aa26fc6615a60c330b84822543ffee9190f3a9998c2ac26b07051a905ecf4420931051887fc4131e0a4934f982294142a4a830aa29ea443d1e1d8f0ec8878542f328d1904aaa64642bf209530eba87c34181a1e3911f4634663cca08e5051c8c98c8c9217db1e808581c3a8ec0c90f6a8c1dcfea19919e48c82d4bd2331fa10f3a9998b9233159d0f4185c24112a1fff0f3a828d482f667f3051887fc414920a1504aa82dccf5224a830646857e4181a1e39174565866112a0ad30b69828b45306ed493be782c6c2e360c9b05858782c2a160c8b05d587eac2c36151b05c58752c3bd61ccb0b7587e6c3db60b6b0ea68587575d20a05537482c0d1dd21d8f5f748263c164ae1e90efba47a43f427b0760648581c120e17db051d82f6c29f61fe70ba3973cc66c6169d53f4830cdd7d20a73048985a542e662cb3057282c8c3daa1e150f4769fa62da61f330eb1958c42e66168f0a8a9e5c3d7d31709044a82b4c186609130ea9a57a4192a2cb36ef48292492421671046683023bbd317090fff9cabc15920bc332f9878342e1a174d0596657a62e1208950569825545ace1573060a8292410a2416f04c6856341462092d05e6877d4139191e9982785c23c3d3c1e90af0a07a383d3fee940f4c7a0c191dfee98f3ab6b237dd3089505698238c3aa61f050489ae8431dd30895056985c4c3aa61d450eb19a0bb4dd30ad30ba982d4c3ac67132dd74c2254178a1d250a9287894184a1df706478263c3b1e0c050af0a0ba43a8698c8c174c3175b5927f5104d38769c2f4e17db051d854ec3af60b27057d824ec3dda2c712105713a63af61f7b0bed878ec134e150775247a3a6100217090f3aa83a4102216110fc4821242fae41e6d074e0da536d2db6973b487adc3d3ee7a91a457bda62c16088b0f058322c2ed6095b0acdb59a416a5) (ReplayFast.packedGroup 6 0x572f0b2e9e9bc8cde6690dbe2c7ffd8a220abecbe2c5c2415a61fff5122831242b4a1da505d287e9418ae16570f5b856dc2f1e084f060f8287c3a3e171f0f8f82a7c3d3e099f0544856242ba69145044a828143f1ac3450eac858758b8a08554dec717170d8a08957474828d413520ba9052a8203dd98a16a50af0954cc160644d122a08da2c42ee0a9b0b4d82e8c3b4622210f058542c3d860923053782bac16360aab0406829e4111a095cc362c2255c5720ba9052a828d5d98a44d1054d8266c3c161f0b0bc582cac15d60c1b058d85e6c1036095d0b4e8cc95c189ecc58400a7d15818a095d6c628782c3d16176b0575853d43aea0b0d0490972bc3ac1d8c58bf582a6c664ac7450a8587e2c2e5616eb050d87e6dc18b1dcd0471a3d13818b0b1b0f0585fac1536332575a267d162d3a16b504ae8aa243ae98f45840087ffd5e920bcd0f9885d043e8256b2e3a2c23743ed6155b0eba85d4c3d6a4c32f5a2c5c6c3e3636430a8582c2c3f160a1b0ead82f35130a9a48e1a2c2254145e15250b0e822543d06e7a97474828d412ba0a5578c4bbda4ab56b1450f0582a6ce44614eb0e7587c2c19160b5b0a9585d4c15b2176334f06c5161456176b42bc64516112ad25905cf82ea414aa0a0b040782694140ae2450fc685a742d6a161d051a825741636171b0f8d8782c2a160b0b05c5832ac3bd60a9b0ec585cac2dd60a1b04759e4acf7ce1d74f122f90a4123da2458b848225415a61fff6d82857b43bda0bed0bf687fb411ae1cd70b3b825dc2a9e0b4f058f8317c2cbe0a3f0b1f824fc3a7e0b3f0b44bae14178a1f8d04ae82c6c2e361f1b0f058542c1616160b054d82f2c14361e4b0f158756dcf0a1f3f6ed48269417521e0ef3c2c2255130a08ef0652822943c1e1d2f05d4b5c13d70bfe8540c287e34112a095d058d85c6c3e361e0b0a8582c2c3bd61e1b0b758286c2b1608eb0eada26143e7edda9050582ea410aa0a550f078281582421d2f0aa1990cc13be592b2e57baf643ac18985844a823743c4a08e30ea9877342ea61dbd7b5c606174d0a08eeff42c7e851d0adda90f2987e34d72e1d59739c63a16112a0ba9042a829543c1e15e1478269a16112a855904d482ea43d2a0855052a8783c140ae4850f9f8282d1e0a1d590aa1990cc2f1a09df051a825741636171b0f8d8782c2a160b0b0f0d87e2c143608eb5b82964abc90b08dd478285e3412ba0b1b0b8d87c6c3c16150b058587aac2f561e1b054d8286c3ab61e0557a4828f4ebe626c30ef78277db97216f10f0487f4564a18f058e9787e358241b705cd2482f33ae0b08dd12aaa304455deb5e10b04857f47f6625a2ed82c22543ffef90505e282155660a0cbf4dec6cc17260a16bf4dec64c16112a95056a82a1364168616d704eb875dc2eee089f0eaf826fc2a4a172f0602a4ae3aa0b14cf426c654163ca6b45972dc879d43f1aa5b8fc82c5c24112a08dd056987ffd60f209a90ad4876a417520b95052aa28142f460863063185f5c39ee16f70ae78567c2e7e1ebf0edf85c3c14920a050ea582d2c3c16150b04ad8246c42261fbf0505826948b82e4290fef628162e12f97952bca08142cd20a970e9b8593d980982058b8487ffd280a1dd7047b82b3c2ebecc0585248752c3c160b1b0fc6ab5e3280b17096ffcbf7e4192e1537059b87e3c3a9e08cf04e782f3c3bee0a49050582814134a1d4b0f0582c6d7ff2161d0bc68c2e37ff3a7410f2777fe6100208dd04ea857543baa0bd50bea8255c3aae0bb70fdb8587c14be155f0a6f85c043bba16df05078282c134a0a0571fc82e347972a7410fcf78fe63f1abc39695c82c0c4d71fdf9840085c25a1f26991477c85b443da209d10ee885c5c136e17b70f3b82bdc3c6e09f704d2828141416bef937b88269c3b4e17a70bed828ec2a761d7b057d824ec3f1a50095290831db7df3e9e10e7685874146a0c777cb082f331df31f8d0b8482815cdf21fe15ebc79be62e1286f90a6baf5e30df308010b84bf5e410220c110b0882c5c14ae15570feb87c5c146e553304d29150509f26f7104d38769c2f4e17db051d854ec3af60afb049d940242eae169d0b5a85874db62095cc27cfa78417461da30e7687b0c12460a35050685d5c15d626c12e0d743e6171a0a05040085c2536f216d10f6887744136e1e7705bb82bdc3c6e09f70505826942c3a0a3505e68286c2a16171b04ae85a75c8520c76cdbcff5e414ae14d70f6bb35e5faf21fd70f8b828dc141609a57850828b5c851fd798b84af5e614921d4b0f0582c6d5af386214abc735e62e120b170afba96a469720a48cabcc58746172f1a8d2bcc5b5c3aeec260c2bcc807c15b1f979846e82b4d12f21743046185b5c3aee8cd8c4bcf51e43f1a08010b8482375b4f292790f34875a4192e1e0105248752c2e961e0b058585e2c2b560c1b058d87fac2c3ad1d104ae87c142d3a1f317ee4769e6100208dd0aea8775412ae09010b809814454321d4ac93cc20042e1288510408858442c3a0a35060682bac2dd61e0b0a8582a6c3eb6155b7a38751e610021709064082a043da209d10ee8858043a021f8d70f8828d42d3a16b537198c86360f30801603c8320415021d7742ac701e62e121fff435cb1ee42fae15cf0edfa36a44226095b0ead8782c16161d4b0f8d87e35d9b1c7b98400b2ee42d020c970fa7ad1643ca61f8d48ec72ee63ffed9b956b4b96e54772175f065fa15634773fdb90b278533d0ab1fdb9ead4b1444c7bef4594eaca8ae43dbe6ef757e4bf2e42d5dd5b9d7e4a04e42d5de5b9854ba00434b73f9b90b278533d41d1f9b9ead4bd16541d1d9b98fff8794de37216d70a67a0764197df1b98400b86e411021f8d6b9c786e6100208dd0fffaf2e42baa1dd50aaf85d7c2f1ad2b9595c87a0c4009f6b9846e82c6c3e361e0b058582a6c3ab651f2c35cc53743ffe0abd0bd187f5c139e14df0b5f82efd7972b210d95cc7e359971d2b99ecc875d325731f8d471c78ae6171ae8e8d15cd8f7c2bedc2b98a6e82af56421fcb98bc6a42e37973))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9a250e768d23c129d9a2585fbbbf15af91aa258fffadf15644ad5a9065f6c8963f1aec25615cb1564c7bedda9515ca36a5e8b21edf4a08b56e3d84b1fff0edf82efc11ee14f70b4f85d7c3ebe093f0a9f85efccb562bc52f26b18443eb608db0f058542c18360b1b0ae5a00952e020b0f0e768d23c2fbd80258fff823b42dda17df0587bbf169712) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb45972dcb4965544a1d3706278593c169e174f0a678733c2d9e15cf0ee785f3c5ada2bc50fad8236c3c16150b05258306c163615cb050287e35a972ec110f528550dd3c2) (ReplayFast.packedGroup 0 0xea6879b4112a1fff4be2827cc2be61df305f9826542f2a0c550b2a879555ad2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 36 ||| neg 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 36 ||| neg 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 36 ||| neg 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b36 : f 36 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b48 : f 48 = true) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 73, 77, 79, 85, 97, 145, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 36 ||| neg 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 73 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h73, h77, h79, h85, h97, h145, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R2.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b36 b38 b39 b42 b48 b72 b96 b103


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x31702a74053a1c9c0c9d024ec3138113a009d0f8e078ee071c1b1d058e85ff00c743a3b068e028e864740ff8123bc02383c3a0e1d030e0d0e82876021c1c1d060e810706ff705fe01fe877f41bf80bfa19fd827f007f4303a081c001df0ff607f685fb40fd837da0bed80fb077b41bda05ec19edc13d803da1eed07760f7e83bf606ec1aed057680bb073b7833b013b431da08ec00ed0fb6c1ed82eda076d0db605b6e06fc1afd01b6875b035b40adb0cb6057e825b402d83cdbf017e0e7e833f40cd834da04fd829b009b431fa1c6c0c6dc08d811fa00fd0fbe0436801b61fac0fad0bd681eb03df785df06eb4175a03ac1dad03bec1b58335a09ad00d60dbee1eac0ead035686ab02ab4055b0e560656812b43158115be00ac0b7d0f9683cb01cb4365b05960196834b40a58325b824b004b43c5a0e2c062d0d16c1458045a1c2d06160216f0c160416800b43f9806fa1d7d83f305f340f9a1bcc0bcdc07983b9a0dcd02e60ce6835f609cc057d00e687b303b37f03660d6682b340598399a0ccd81330633432fa08cc00cdc3e981e9a174d03a60da682d36034c1d4d06a68153065378253005343c9a0e4c064d0d26c1498049a1c4d06260226e184c084d04be805f001343f1b07c60bc681e343718171be038c1e7d0ec6839f036340cfb02c60cc68263403183d1b83a301a34351a0a8c028d0e46c1918091a188d04460046f0f86078681c343618161a030d8743034340a1a190c1a7dc14f8021a1e0d07060306868360a0c020d0e06830301037e027c180d0406800307fd41feb0bfa03fa86fd417e807eb877d037d40bea19f409f500fac3de81dea06f50d7a057af017a0e7a833d409e831ea08f5803d07dd41eea17740775c36e816ea03750eba06ba815d61974097500ba871f079d7c1ce80cea1a75053a013a871d60c7404750c3a821d001d70fda07da85ed40f68376a0bb580ed031f41b6a05b419b5e047c01b50f5a861f03ad40d6b0d5a055a80ad43968196b812d062d4116a00b41f35079ac0e68366a0b35019a0e9aff069a029a864d402683c6a0e35818d068d4146a02341c35c186810fa04350c1a041a800d61fd40fd50bea81f506f5782f500f543baa0dd405d50ceac13a803aa1ed5076a036ae1ad40ad5016a87350335409ab0c6a046a803543ea81eabe175407550daa82d500d543aab06aa02aa8655412a802ab8795039540caa1a540a55003ec38a818aa04550c2a042af002a0fca83e542f280f2a1b9582e500e543b2a01941e95c1d280d2a1a95054a014a872560c9404950c4a802507ef7e0fbc0f15038a86c502c54062b0e8a028a864541228022b838501854342a0a1402150e0ac1828082a1815040a000af0ff207f285ef42fc80fca07bd86ef02ef4077a05e419e5c13c803ca1ee50772037286b960ae402e50e72833901397c31c811ca1dbd00720fb283d9617640dbd03b286d9016f701b20eb2866f432c812ca09bd806f005943cca0e640665e1a640a65013287190319408cb0c320432801943f48374b82e900e943b4a0da405a50cd2c1348034a1ea507520352fe1aa40aa50152872907af4194b0252075e862941148014b87c903c940e4a1b240b250192c3a481a4a05250c920492f00920f12838940c48344a0a25808907094184a04241825c1048004a1fc507e20be282f1603c40dc502e2867102717c03883d8a0ec503620d6282b1602c40cc50462803107d1707a2035e85d140e88368a0b4580d106af43a8a0abc02bde0d4405450ca28251005143c8b07220e5e832f40c88097b862f02914048a1c440c450222c3088108a00450fc207c2fc1178370a0b8501c20ec2816161984098500c287a103a1703420d42872143108110a008587c103c140e0a1b040d05e0504190504828041078141c0b03020102830143008000b802f07fe41ff217f807f90dfcc17f007f21df906fc02fcf87cf067e41e7a073c1b3d04fcc03f03df20ef9037c0d7ce0af802f90e7c833e013e431f3047c007c87de41ef02ef3c0ef0167a0d79019e0cbc825e601781e79073c819e069e70e9e069e829e404f038f20479861e021e400f20fb817b9ff03dc0ddc82ee407703b720db9816e066e4137201b81eb9c1d700d721ab9055c015c872e60cb804b9045c802e07ce783ce01ce436720b3803390e9cc1a700a721939049c009ce1e380e39031c868e028e40473029e0e1c830e410700073e1fd817d903ec86f602f6407b306ec02ec8676413b003b383b601b6435b20ad802d90e6cc327809b218d9046c0facf07ac049e85d640eb036b20b5980d6035640ab219580959c02783c7a01590f2c072c819660a5802590e2c831601167e18580859002c838f03e642f33031e0dcc876641b3033338266068f4147a01981e99034cc3530153202990e4c064cf024c0c4c8226401303e32023d81c606c64163203181d19c3230123201190f0c070c818661a180a19010c870603067c0830303200190ff403f486fa603e81c3d06f4817a067a704f400f483ba40dd035d204e9823a003a41ed217681b69e0b680c3d021e875a015a432d304b400b4879a41cd00cd3860f011a4107a18680869001ec3fb81fba05a90bee0cd4fe09a801a90f5483aa01aa4355305540154872a40fb837bb812a062a4115200a81f290794c0e50165203290e940694f02940c9482f7407b812520129838a077741bba06280a29c04503852082902ee0cee800a61fc80fc90be481f206f27c179007921dc906e402e48277601dc09c900e487b203b2703640d6482b24059039920cc9813206324119200c81f49e0f48174903a486d202d2406930ea406a481524329012938052079241c9206481a490524c049038920c490c240424fc00903f120f890bc403c486e260b88038906c481620662704c400c487a241d100d121a8982a200a2439120c880489e18880889004487c203c240e1305840184874241a100a1386420242402121e080e090304c3410141202090e040604f810206024101200081ff107f8c2fe00fe21edd0df805f8e03f01df106f8817c007c43de30778037886bc415e005e3c39e019e204f10c780478803c61f700771076e86dc02dc701b806b8815c432e00dba0971879c039c434e20a700271fe1c700c710238861c021c400e30fd807d885ec40f6035bb86ec02ec407621db00db102d8c15b8336201b10f580758f03580d5882ac4056039620cb1812c062c405ba1cdc08b1c01600e621b3105980198874c60d3005310c988337024c7c026009ba1e3107180318868c60a3002310e18860c020c700180fe883f442fa00fa21bd182f400f443ba205d019d1e09d001d10f68863703b4411bb03680d6882b4439a001bb81340634411a200d01f5107a8c2ea00ea21b5105a801a8fc3aa01aa205510ca804a8805461e500e510fae819406947052801288714418a008a218518214001443f220f901791e07901b9105c880e4076441b2302c80cc88264403203d2383a401a4435220a9002910e48c192009220f5d0c480448f802407c442eba0f1007110d88c16203a2205110c880488e075c1b5d008887840384416bb03080d0880d7414200423c3820182204110c080408800460fe017e10df082f80757701f00ef0837840bc033c209e1807807b841dc206e01ae1fc15c005c21ce1067002708638608e00d5d007087d803d870bb003b086d8416c006c21d6181570658412c2195c0161e1e600e61033086980298404c3063002308618410c000c387e803e842f421ba00ba10ed0c1b400b4219a104d000d0f87a803a840d421aa00aa10150c3940194204a10c500450e00a01f21079081c806c84164301900e90834840a403243c124002420e2103100d108288602201c21061081080608704ae00ae879741cb82f82065d81f006f04178203c01dc1f837001704338201c01ec10360c3580158202c106600260e18c008c1006087d003d042e8303a00da082d0406803a83c1a800a82094100a00f208390606401a4105208090071070620022086104108000821f8183e005e040f021b800b81f01c00ec0836040b0033020981806007a041d0206801a81c34b8150202810e40064086206088000810f8083c001c0786c002c0414ba03001d01012ec1a000a02090100800f00e0e0006010d00808007004180302000c008717410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17051ef04a7a6160a163898f4c7e3412bd21e98ffa8203418460a2304be874f417b92ae986008749c2e4e1e9b05cd85a6c3a761e3b0543820343c82359115d44bda63d361d269bb4c5fb4535228210f4e4ada62d2a1d13055985acc3d661793061f82c6c2e360873053982cac18d6096b103485e9c18b6153b1634821842de92c698a848742417621fd105e682c743e9920698a898244c11460a630ba682c743b992ba986108742267531d270b9387a6c173616c70fd38769c632129a98bf6822326353169b0ecd8216c3d360b9b062d8269c18ce1dc718c848aa62d361d9b042d87a6c17360c5b04d38319c3b8e28309f94c2c243a260b2b0f95821cc3ce6090b058d87dac7c52099d0f4e8e4a615da0ced1894c21242c3a17929f14c2c242d2a17a90fd482122745316950ece82c4c469208f10a84828ec3c76093b0a9d87a6c17361f9b062d8211c3c8e16c70fd385c9c14f617a705268a0c4187e1eb3166488cc42e0a32710fa9820cc7e121dcf0f1c858e4167a0b5905ee4b32616261543168487d4c11a637491064c21cc7e9308f305958c8c26e931d130ad582c6c111a3349860e85e4a4693169513688d74440622831061f87acc7c922e4890a4c5dc411913e498b828f6425c930c010ece82c4c6a620a3b0b1d878ec12761e9b0acd82e6c3f36169b0e9d833ec2bf608070b838211c3c8e0cc7049387a9c197609fb04638589c12ce09070b93829ec3c820a4d14f88f42454e21f53041985c147e121dcf0f1c858e42e320bdd04f185df412593f098e89877f460120af5065182cac2f262309843982c6a7a1339091684c2c4c2a660b330f164e42616261f530b828767457e217550af2897c42ade0885049685a8c3cfa1de3180485b0c3b8a16590ee74c0262d2a08a50efe82bd4142608ab1df8c55cc2a352bf18b84854742faa25f10b16856a4123925f18ece825f43ae929f18b8485a5416260bb1067885dc43bde0c85046485494199217311e3887d4c2fca2a711b388ddc413a608910b144bdc614e6176a9bb8c2c242d2a0a450fe9855bc11da16a30ba6831ac14d6087305398242c2ed608490bd4826726ce309c319e08e9c6152a17d49538c8cc464e30a4304af489c614e60a6a9e38c2c4c3f261d9d17d88fcc455620bdd046185c1418452fb18b4a8767416260a6304f1854cc17ba3d310be187814160a17af0ee7830543d321dfd066282bd43b96087305954aac63b3a151d1f9882f74118623310fc6822442bda09430ef2858a27e631d9d058987d747a6223310599875d4145923318b8285f0a7a63084304af4b4c63ce61f6a9a98c54243a1217710fe88b0c42ade16a30666829ac14e60cf30b958c8c62dea0af50efe82d8258630c010b84832c43e6227909418c76744aa20b129018c30042e121fa706338599c3d360b9b062d828ec3b361f3b18684d7461802170904d385e9c3d360c5b0b4d874ec2a7630d09368c30042e1216c704e38771c3d360b9b062d828ec2e76085b1868c54243a121e410bb88a6426ea31e9b0fd349d4618b608f110104ad46192a1e1d0ed448d463b3a1513048982e8c5e2125518a898244c11c60ae310a8c7d4c13460bdc9728c76741626151304898568c174622519a0887d4a78a3219105894b14615c21e409a28c7a6c3a7635909c28c30042e1215090e8485dc411620ab113c8c23243c82173b19c8c2e6c3b352391851d854227b23096904268f7826b2317090634859a4119129918b9882322632325110589486463a4e17270f4d82e6c3f4e1da71548c544c122622918ad18fc4279230b130e9385c9c3d360b9b0b6387e9c3b4e26109f88c238c3ea52f11857182f726e23084305ee49c462e121fa70b3387a6c18b60a3b0f9d890426a2308b1046449446122631111488c54cc3ea531118ece8544c122609a31b08c79f417b926118a898e84664221ed30fa94c8463b3a15130489854f468231f6305ee49046119208b10e844a0463a261e6b058d877345fc31fed0bc94df862bca1f5293f0c75ac198a0b730fe54cf8615da1f4c91f0c21cc16d53de1860085c2479c216c704e38771c3d360b9b062d87b6c1476173b042d8334415a23a211a504f38651c239a112308288c76c20c229470ca98414460c231d1082e6c3c7635611db0ccd8412bd2b618bc88212266c31d9d05898210c148638c09ab0c30042e121fa70b3387a6c18b61edb0f9d8334415a209a110504a986180208a715908316c13420bdb066849186180217090e9385c9c114e1e9b05cd8316c2d361d3b0f1d82f6c794123a18b8482b6c2bb60cd105548594273430c010b8487e9c18ce16670f4d82e6c18b61edb051d8766c3e763ca1866882b4469431e4105e0822442c1230a1855482322414308510b0485f24119137218ec682a324e430a2319e08308a564317090e9385c9c114e1e9b05cd8316c3a761e3b05ed8582419a20ad10be48214411913a218b848576c2e760cd105688214411921e9104af4e08616e208c89410c2dac10e615aa9010c54ec2a113fc18b8487dc410a216091de0c7cc411912bc1852187d4a67831d9d05898330c15860bdd0fc187d4a73830cd105688314419221e409f60c330c17b92ec18b4a830146a8126c18ece8580c3ffa0bdc9960c767416260a2306118310c2c8638c185ee8230c3ea530c18b848576c2e7609070b938334415a20a230b48876e411921ea90bea4d5062d2a0c150f4c855e252830c010ece824642a3238009720c316c3b8d36418f398742a4c830c010ece855643ab23b810f1c8780c17ba16c704e38771c3d360b9b062d875ec12f6085b1cc04ee0618021fbb043d87a6c2b36169b0f3d82dec73031e410e9c83244177121818b8482c4c3f76087b063d87a6c2b360b9b0e9d87dec3f4e0b7b0aed8241c4a023d010bea87c54112a08c90fa985a442c8617510fbc821e27a030b130ad982ecc3ea525018b8482c4c3bca0be50baa823243ea60a51056185fe274030c010ece878e42c7209190a8c8796412b2380185ee8a0063c821dc71000c316c10b5) (ReplayFast.packedGroup 6 0xb1b1b3c4b2d6115209150bc9492d6145e09e90fb74a2d62e120ca90b5485f527e6b367904ce4bcd6167a0c449b9ac5c2417920a290bea4acd610e6154a999ac2e6c18cd23358b6082824578a17729a9ac269c174e1e9b0fcd85a6c2d8e0a7b137c4b8d61612090b06458f71410912a3584a182cf43c7122358b4a87ecc2ce608730f39878ac3e363994981ac75642dc60bc49feac76743d761fbb0e93878e42f8633d5859e82a6247ab2d790b934f75612d225d50f2b8a0924bab21d50bcb89d9253ab0b5518eac21cc3c5521d5860085c24594a16110f08876042c923c5516aa8d6642a122b5517288769c173615db1baa483562d0208730fd94bd5611ca0b549baaced54160a17509daaca6542bcd2b558fd38ed143d3609a711a84b556162616c70f638271c3d36159b05cd828ec134e0c3b0633854242a2609131148877c278ab15450b828a19268ab0ac304618236270ab1793118482daa60ab16950ac287b2c13960873053982c6c1256399499cac5e2c109608730f3982c6c2a5639959b3c82d52532b0c01058987ffc4e2a15ff042b85e7c11fe09691652826cc3b661f530fd38319c2cce1e9b05cd8316c14761d9b0f9d8a0124e2b0c010b8485ecc742a27650b08878442f2e1e5704b485c142ea21edb0aed87a6c173616c717c24e856180217090b4a8767416261e6504b2855943aca1d9f052f879243ca6228504b485c142faa1607048387a6c1736083b0fbd85b1c3d4e1e3b0ed388b1446a215090489857bc17c60c9f05d8877c414c60b7d0f968268413f217ed0bda82ebc3f9a1e99060a89f824ecb28251f228244c12d21d9d05898b29413061583056e8294c2e0a39a50be1855143a4e17270f4d82e6c3a761ea70f1d8a7e417c534658b638a8643d3623e89432c30042e1216110f0885e5c3cae0c1704b485d443db615db0f4d82e6c2d8e1da711624e6963b3a0b1314128f29413061583060f85f0c12d21727145282e6c3c753ca584b48b296713230049a52c7ffc2dae1d030bdb4a2962e1215090e8487dc416e208b11dac82322764b0c010ece828ec12761e9b0fcd85a6c14f629e90f1c8c4962ab21d591f3c4f8967a020a229712c2e6c138d36258b8787b8c171d3a258bd2876943a5d32258af087bda444b15e105e74f0962bc20c0e9612c57842bcd34258af085b5a484b1d2f0af087fda504b1d9d058982c8c2fee3e450a894df1616320bdc93e2c7894182a0b5495e2c29cc181533c58fdd8216c67713dc5850e822a25b8b09410b404d7163c42168092e2c200418c21e610b404c7162c860be5043c4fb1613fa3b049762c2e6c120d36c58ece87d7416261f930fc18ba12458b1d9d04898c5142a2534c5844585722498b0b1318c885f0c2c8621b89062c30043a1215090b9887dc43c813b458ece87e9c10ce1e9b0acd8269c187609130a89877c4628b0ba30b7182f727c8b0c0104d385e9c3d360c5b0b4d874ec2a76359114024b1161802170905e885f44121128458e9385c9c3d360b9b17c2c7e9c3b4e2e5093c2c74ec3e761e9b062d8269c2cce283096c2c7674101a1ff504ba879d455d20bdd0e9e8288a5d0b16c30be14da163a763b591d42c7a6c11e223909942c7e6c174d22858b4a87c94114a1d250fbb8797c12de1fa30b588544c148a15a70acd827ea760b0afd0bae4ac16161216950e898339415ca21589a82c218c3fa52505867282d52720b0a730ea54a4162b3609670fe948416161216950e898219418ca0b549d02c5e9c4ea235d09902c2ab4195a1ff69e02c287410912c058ace8744c150616830b464a016793225589802cb3646b320c011bcc895626ff30c010f70823843c812bf985848744c3a52161d060485e4c4612080a9cfccd64453f33c991c284c7e63e7a0bdc90fcc2c246ef21d12977cc77b4121936f98acd82dea4df329e91fdc878e255f308010ace858d418993cf98bf6858fa59f30ced05848744c15da08490b858307416e60c9b0bc94dde619da0aed10ac4ede63d360b9b0fd385c9c6af13d79853885a025af30b9b05434d5e61446336106114e5e62f82217894bcc79a43d220ad090bcc56843c813e7985ee85c643c8136798b4a8744c156616b30bc94c9e62e121fbb053d87a6c3f361d3b049d8d644119217710a844fee618021d9d0a8c8246477730bdd15dcc2d643c8133b986008a7a43c7215590e8c879024b730b130a898c6a4742217c290dccc8443ea53eb98ace87ffc3e5615eb0afa85bd4107a0bfc915cc56743a260c5d052e85e4a497308010ace820d42a2e1637056f82f7c53b1373992ec8c8e24e730b2b0455821cc2ae6090b0b058ff625a730c0113608771c18b61ee104708216c3c813e398b4d87a6c12b536398b4a87fc4141209250ab84c8e62dea0b2b0f95821cc3ce6090b058d87dac6073099d15ec87a727fb30b090504830242d921d2904244af6616121d13050e830745bb308490b7685e4a4bb316951f6c8744a53b316950e898f3647db30ab30b5985e4c16360873059585bd265b30a030bfe82f7279b33f290b7a4b3662d361d9b0f4d82e6c134e0c67172848366138e389917acc2e6c2e76359093acc250c2f853b598600874ec2e761e9b05cd828ec3b3625598e8482ac43c8129598f4d874ea62b30b050ee748566109217930b8582dcc19352659858485c241626090b0ad58dd246e42088d0469876442e521f5304248ad44199208c89bcccd6642a123c990eb8874ec4e221e9b04d38b9426b330a3b0a9d87a6c18b61fa70bd38b9427d331d9d05828a7a43c720c230b8c8cfa265330ad3114cc28cc2f253c998b84854243a121d711a884e266180217090b638271c3b8e1e9b05cd8316c1476173b042d854243a1208b105588946611921d710f204a4667e5216f504308c7a47fd12e1985e987f926c331d9d0fdd8749c5fd12a19860085b1c3b8e1e9b062d828ec3f76085b0e84878e4403308210f204ffa612d239e897f4c288c184627e994f4878e457d30b3d19f4c55f417b923e98600828ec3f76150905d08a7a273d3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e730b394940e1002159d061a858d4123e175f14084b80e3fda22b89b01c5e8c148926038fd9831cc10e60a73040587fcc40d92c0384c38761c3d361f9b0e938299c7c4920038b8a87d4a7ffb390d1336874ba6ffb161b0f0d821cc14e617ab05f9829ac4aba0b310466497f618020bc10be08791263fb0b130a8e8274c3bd92efd8600876742a6a083f115e8afd44d6a0b869e7ecd9042dd52cfd8600826443f1a0a23059385c9c114e159b05cd8316c16f6155b05ed8f07411a20ad10f8c82a8417c1257d86758a8742dd5297d8fd387d4a62fb3dbd0642485f63ce6091b05094b9f618021d9d0f1a854d42abe1e431bee489f62e120b1304c887e3414461d27059387a6c2b361d3b0bc38dfb43ada1f6d0e864aef62faa1f790e9c48ef62ac216809edec2c5411912dbd85898781c164e17d50b9985f0a637b17330bea486f677e20c4a9f5ec23445d7b08a7062d82f6a4d7b30c116968aaf6173609c7196048af618021d9d0f1a854d42a1924bd860085c24162634cd15f687704161a150d0eb682832767b233d0f204acf63f1a09910e8648cf611a20aa105684b4f610f23d011ba8875ea727b1fa7063387a6c17361fbb0ecd8bd726c7b08450bea85c5419092a3d8e9385c9c3d360b9b0b4d874ec3c763ccd14fc4a0f63b3a087b0593820e42afa17c29beec7e3413222bf49deec7bb46a092bdd917a878e267bb159d05048202c2c161e0b0439855cc16e60ceb04558746c2eba0cfd0afa85ef418252add8b638771c3d360c5b0fdd8216c5eb924dd8f7d827ec3d36159b0b4d821ec5ebb23cd0f1c4dd763c860b8d05114ed7616121ff10e948d8e246bb0b090bf6828747bda363892aec56743a26152306264c57616120a090604820c412520848932ecdbe4164d3a5d8400898746c3a0c08912ec26745f3a1e9c962ec202c16d60a091c2ec75341339285d8ace8744c3c46092304094be7615da0ced111649e763a4e0b270b9387a6c2b360b9b067d827ec3b4e0a450f0985b8c1909219d8455855cc2c152e9d924e82f726d3b2a9d134ec57d4623a1df4954ec2cac3e5608730f398242c3ed6301c924ec5b1c138e1e9b05cd8749c18ce3d0104114dc7619f615fb041283094154a0884918ec21c410913d1d8ace87b7c3fbe175c928ec56742c460cff0bae4c47610020a090604833046c3b08a10b40498763f661673150ec21cc3ce61d0b1c0e4f07613221e43063c4d07613221e4312b64e07610160b6b180ec9eb41339201d8f3d87dec2a720bf89bf6c5c2414d21e6904644afb618021e411f1c82f827bdb083104244b7b63db61ddb0f4d87e6c3f4e150713b6487b62c16278c9f76c300412b624ed19b649bb678da0c009d76c76743e060bdd1b5a8309a79db0c710b404b3b610e6080b0504493b63d820be09c76c5a54140a09e91eda483b611921f530471878741165276d9e8085f5276db08c90528876a266db0c0104ad875ec17c215c1063c495b618f208d105bd8c5b62b3609da90b6c21cc19d53e6d850489c341811366d8ec6898b24cdb16950652822943aed326d852582dcc19553c6d8f5087d6258db0b2b0455821cc2ae617f30b05881b62ae20c089fd6c21cc2f152fad84f287ac4128927ad9fec87a72775b0c1305098ceb62cc623ad865185e4a7b5b150910628e0826b5b0c010b638771c3d360c5b0f6d87eec10b636ad8568833442c7239790f1c4cab61476173b0633858247a021f5305b885c54119209e51fe64fcb62d8e1dc70f4d8316c67893b2d8bf687732565b1d9d05898260c2b061fc29696ca98448c1352d8b4d8766c10b61e9b05cd8316c3a4e0c670ee38cb024c5b1fb50afa4e8b63a261fff1916c30cc3e85222d85848744c12160b1b1894490b62b36099a9c16c31d42be9282d860987ecc10e6161a9fe6c5b1c138e1e9b05cd8581c2e7633cd9ac885f52479b0c010fb0887325b9b087305554d7362d2a1eef065282dda539b1ead0b5687fda439b16e10f204fb36431a15fa9766c8a342d2936cd8ace82c6c719a1f1a9566c319c17361d9b1a664f336180209e11efa4d3361802176116284e33610e61e730bc585bac2eba2f4d8afe8a2326e9b17a50a8949d36162617a513084ad363b3a1fa7063387a6c17361d2704e38fb041845294d999a8f402629b0b95062a855546cf22235058d8326c10e60b73040585c2c4f192c4d85b58c1343ed5244d84d38319c3b8e2d8c9826c21cc3ce61fb304858282c4f1b080105848282418120a310f1888c325b1b0ba512dc4d6362d46161892c6c54f417b9398d84ce87a74143a2cf890c6c7a6c134d3e8d842482e442f622e349346c5a54521a1d77059285b3a451b1765045c4f236109217930b7289236122a0b549c46cadd42f15288d8bf487762611b1da90464482362b3a17e90f4287f743bb1270d840082c242c620c311186c5a042f6208489686c567466ea1dd89286c97d43ea5390d930685a52521b16950e9287c9416ed3e0d84008567416d2380c9306c22943e4a1ff69506c56742bb20ad9061e85862581b0b55047582dcc3a55380d8400856743ad20ad904074ffd67a02357897fac566c10cd37f58fa982f745c4a0c6695facead42a1933f58f4d85a6a47eb1f9b0a834f7d619c21e4096fac3034111935f5948282c9a4beb08c91cfac599c18b61f3a98fac74242a1208b110a44bbd62d361d9b0f4d82e6c1476173b1cfc48bd63f760a7b193c87a6c3f3616690b4d874ec127628749fbac258c2f252f758acd877ea6eeb1e9b0fdd49dd63f761e9b0afd4add610e6090a99bacf6d413fa175c9ebac2c4c2a2609130ed18fc4272eb08870b4387a6c3f36169b0e9d824ec6b2228749d3ac5a6c3b361e9b05cd828ec2e7635910a84491d64b6a0b129c3acdb142bd92875860085c242a121d090bb8823c4119217310f204aed6134e34511d0248ed62a7209f89edac56743bb215bd056c496d62a660b3305164a6d63e36367898dac2e943c7231911942829ea6d6b1e9b0b6349ad66ea23d009d5ac288c2f0e159b059348ad610e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x157305b98562c2c5615ab0bd5833ac16360bf30f45830ac14d6152b0fb58312c11561e0b0eec857644e36239b067685e4c40b6087d05de8b42c1319205b8b4a856742eba17e90b7282d543c2a0a15052c48e6e2b3a169d1b4d85d742fd2163d056685d3416620c4d04e6830226d3716950ace8744c173a0b990acc8586441361e330ff682d5455f2168504664826e2d2a1d130bc9854545ea9271b85518d63276370a1305518a72a6637159d1c958846c10e6178b0b0d8576418261fbd1af94846e3a261fb3048585eac19d60b1b17758b06c1426396b11d64b06e10021e1b048d8546c14e61e730ab9829ac3ed60c4b0b4e877642bb22deb0b4085e6477e52deb84008744c11820ac10fa682b34189a0ca317f04bbae10020b090b4a856743a260aed0676821242f2609151cb58786c1236151b0539879cc2ae60c2b0a958312c16aa1dd90aec85b942fd2356b85f48830c2eb9396b86098598c6be5316b8b4a8744c169e3e0d0bc587e2c10960c4b0439829cc3ce61573058d830ac2a561f6b0a8d8304c14260ca30b518e52a4f5708010ace8e4ac6c960a5d1e59877642bb21fbd0bcc82ef41826161b0f0d8246c10e60a730f3987ecc121617ab058d829ac3ed61681046082b047656169d0fa682b34189a0ca317014ecae161216950576833b45f3a0849115c824547e05392b840082c242d2a159d0e89820d42c6a0bdf0a80821745396161b0f0d8246c2a3608730539879cc2ae6090b058d87a2c14d6152b0625877642c3216a3066685d342d92168506768a3ca539716950e898304c14260ca30b518fd2c2c321dd90bc587e2c109608730539879cc16360c2b0a9587dac72953f4b8b4a8744c2d161e8b04c5821cc14e61e73058d824ac2ed60a2b1ca5c5e4c2c660a3305aa85a7415da16e49b25c20042b3a2b8b1af98586c2a3608730ab987ecc19d60c4b045585d743bb215d917c5c58f43fd209f51dc5c32842d012b8b840082c242b3a1d130f118548c3a461f9d142e8cf0c2c361e1b048d8546c3bb215d90439829cc3ce615730fd98242c19161e8b04e5829ac2a561f6b04558f02c15da08491a8585a0452160ca11685c74742be9350b84008230415820ccc9485c20042d2a16190b4085c8419421f2104fa822a43a9a1e9504c24f02e10020b090b4a85a74119a174d0660858643a621685042487ca416a93bf39af98546c2ae60c4b0eec883cc2bb135f3858485a542b3a1d1305098aecc15460ca30b5182bb42eba0ceb0b75821cc3ce6082b0f158742c3e363c8c9479c2124491a17929079c20042b3a1d130fff8586c3c361d1b0439829cc16e61fb3048582aac2b5617ab0f35833ac2fd60bf305358782c4f1a0c0d0bae85fa41546163d0ff489f0c2d020c4d0b908266419421f210bf682634645a1fcc95d9c56743a260c13050982a8c1946175d067585bac10e61e7305b587c6c4532169c9359c56746a660c5d052e8a2cc79670c4b1799855cc1946151b05094a2ce2b3a15d91b6187ef450592f338e8985e2c189608730ab982c6c2a3617930b318304a6a67159d0e8987ffc4b461e5d04418320c150616830f4182e5c2b6e1e4f0acf87b7c10fe1f7f067f827dc3ede09a515f1821cc3f66090b0ba58332c3b9615ab0f8285c144ba639d29ae9c21d42be925d38fc6854fa73a7096917098f4046da521d38f94821227da70a911769c21443c8136d38a9f8e94c102a3b531269826643b320c6f0e8a8207a49a708010b40857a43e6a1dd91fa9c292c16e60cab0ec6877d276a70b090b4a857643af2084b0637879cc3a2a152b0fb58207c16aa17450672821243a5230629d29c3004161217090b4a8dc4c13ca32930f4d87b6c532608490f14823242e760b9b0ecd8d33415a20cd10548876443c820c5106378585416f12993840082bb44d26168115498824c2bb126938af48744458252a939da18200265270801058485c243a7608c90f148212415da3f431049c212c3ce61f6b15b14dc4e1802170916b18b7b42faa1e9105488581c3d36169b0e9d8d3343c8208c90428833425c271fa7063387a6c17360a3b0ecd8d3346ac239a09609c7764197224139c8287e2a70271d3b17b485cec3e760b9b062d8271c2cce2fa29df1c599c6af12be3840085e2c2a961e2b059582dac2c361dd90aec8304c2bd220630b40831cc2ce60a730f3982a2c3b161f4b0e8582c242d2a266306378e58c16f21e950b0a82ae410921ec915b1c7634133933638b84874ec7042371c96b1cb7b42faa2e6305684e58e161216950f3c82d5419ca2b609731c581c6cc733f51a664998e16121695053c82964168a1d4505aa8339410923dc50b948c18e3b1a1e9c9031c2004194235a297d1c9b046af137a38658879024f47169b042d87a6c18b61d270ee389b04144535a38ec6857d24b470801058485a542b3a1d1319e1877642bb215e91b11821cc3c560b6b0b0d8a17418260a130bae8328c15d616eb0f75829cc3ce60b7305458742c3e361d730bc985a042c660a330f9085c8416aa169d045482724109136238400856743a261fff0fd982aac2b560ceb0bf585a042eba0ca10b908266415261f4306068dc824f87174d066682bb4166133c38ace85e2c189608730ab9833ac2a36285d0bae4c70e15461de90509886f43bb136c39c61820024d871eeb0b4082dcc3ae532c38bc58312c10e615730fd98242c43d938c38eec857642bd220c38bcc85a027e871dd90aec857a42d023b43865085c846e4133438ace87a7c3f3e21050f15854ac728708730f39833ac1096091b0bae8e90c2bb1264390be87daa74871fbd06094a90e42da0b6a9921c78c446692243974e87672788708010ace875a416d21f0f0bc78293c169e09770667827642f16084b0625821cc3ce615730fb58582c2a360a090509828c419460b4d111685a726d070c010b848234419a21e910b508c232790708010b40857a4118216af04d78cf742b5d20838518828227e071d13058d82a6c126617929d81c5c242a3a1e0d0a86830a43bd92d038f9e832626a07) (ReplayFast.packedGroup 6 0xbf111e74bf3e18120a090f90823042d012bcf8f728cf3e3c8623cf913e8b3f27b9f0c4b0525855cc16e6160b065589a72639f159d0bc582cac3bb2163d0efa49b3e7d8a159c9d67c567466860a3d050948b3e6cda175c9e67cd93c2b392ccf840582cac4d3924cf910788c3c6ff128cf8b8487b8c19e217ad04898269c3b4e17a70f4d82e6c18b61d3b0483854ec6b221e090bea87cc47b79214f8b7e8e0b27c9f15d91936857d26c9f15fd0b7e85d72749f38131527cc63c649f1edb05ed87a6c18b616c70fd38229c6af1284f858487ecc2ce608730f398202c3a160a090604821c4471f0a3104244f63e3b9209b096c7c2c4c3b4616130fa98230c3ef9318f860085c246fda29790568833447da608c89547c5a6c3b361e9b05cd8749c18ce35789247ca7a46c6e1e389447c7a6c6c31308f860082ad42e32320f0bfa4dc3e180231250ece4ec3e581e0b129587c290c5221330f930787672461f1d9d0b4d8216c4f461e9b062d8749c134e1dc706118544c541e09129307c308c14462a0f8f3e89632641f17a10f204883e16262bf71607c5b1c138e1e9b05cd8749c134e0c671ffbc308c1446151304898efde3da6291095fbc767471ee1e9b0fd38fbdc3b4e0ba705cd87e6c2e4e168710f44fbde2a26091318c88abdc47aa0c22957bc7674101a27770ffa4f3de3b3a0b130a898addc122538f78ece8221c134e080d0ffa8544c122627778b9e875f417b92b778bd18768c44a123778ece82c4c19c616e310a8495de3ffe17a505d2877dc4b8a1e2e9f3bc56742f4a1ea50ad285ddc13de1e6f1cdb8f6dc10160c0b0b05821cc14e615730ee5833ac13960c4b10468a2dc2eba1ebd0ade87d127b6f08010504830242c623cec9cdbc56743f660c730eb9821cc14e60b730bc587b2c17961eeb104685d74173215d90f5e87d12716f1e9906374a2de100215d90eec8766417d216809b9bc552c3a960873053987ecc12160c0b1f364b4de138e32371ad6494de2d36085b0f4d8316c3b8e36189f1bc79f42d852e378438830226c6f0c010ece8746416323bb8991bc2e6c2e7637ec9e1bc749c586f1e9b0e9d8dfb2486f1e990ebc4e0de7922284519d489272406f1d9d0fd38319c3d360b9b0e938271c6e220a2291ebc200416121fe1060882ae24baf08311ebc4e75e15860a5105fc4c75e2ce6084b0b75877643bd232d6936bc9b0c2eb93ad78561857e255af33950b4a4cb5e2b3a36c30bae4f35e3d761efb064c8251249af08010b4a856743a261fff1f9d8c70c69763f970eb485da419ce09011f0685e2c3f16084b0625821cc14e61e730ab982c6c3de61d4b05f5854ac2a360c1305098328c2f26163305aa833942f060b11065c4fe5e10020b090ace8e39c150209890f00822242d122ce71f0b8825c10e6162b067582c6c1536175d1e59857643f7a0b9905de856641826091b0f39854ac7cf62897860e824ca612f2e131e804825e2d2a159d0e8985e2c3c56161b0aec82d5418260ae50fde85d742dd61e730f8d85e4c146630629f0bc5a542b3a1d130f4a8df9c10e6178b0b0d8576418260a130fde858cc194630178bae85e4c2dd61e730f8d4df9e2b3a1d130fff8592c2c560ceb0bae8f2cc2bb21fbd05cc85664182609390a8a8786c2e260a730f798752c17d617831e73c2c4415712ce78ace82dac72861f6a9c73c20042b3a1d131c03820d4186a16350a8b854042e02165d1d438328c2d463ec710538ae9c44ce169d05b587dac10e61e73058d8246c2f26163306094899e3a261e330bc982c6c2e360873053985e2c2c360a1b0aec8304c3a8a17ed0bb14ae9e2d2a1d13195385a74434e0c13051985e4c560a29d5058d4869e2d2a161b048d821cc3ce6222d0a9589412654f0b090b4a82dac11d6087305b98242c3a56250504244829e161216950e8987c246b8e3bc704398562c2e960b1b111685e4c2d3a176b0fb5823ac14e61e7305b982fcc14d60a0b04258246c3a561f4d0eec8576418260b550598830cc12c6173906048296412520b789de3c77cc18d60b6b0fa685a7457f20b309ae3c2c242d2a1d130f948245470aa169c9f63c744c15da0b4d196385e4c548e0b1a9963c2c243a263d870609828cc2c661e6306198258c6e8e084915238242a6e8f23470aec8292c16e60cab04fa48d1e748e1dd90bc58312c10e615730bf98322c2b16174b054d8582c4f0e0a589d23c891c548f08730595827d2448f16950bf98322c2b16174b054d82964470e0b550a95879cc141627878504825c44b0e1679045448e1e2e7221869ec3c546c2ae608ab04fa4961e3a260a591f43830cc430f179105bc4fa1e4a06093304b8825e411513a87858485a543a260a130b0d8786c1236151b0e8d821cc14e61e730ab982dcc1216158b0ba582c6c17e60a6b0a958312c3c16174d0eec8576415da0ced04f4821242f2627c3048a8302416aa1fb1049485ce414b2174305bc4e01e10020b090b4a856743a261fff143d8f2cc71da1dd90aec8a2cc2bd2087d0fde82e64177a15990bcc87f8418220c890f448304c2c361e1b048d8546c3a3608730539879cc2ae60b730bf9858ac16360a9b0ea582fac2a561f6b04558782c44f63e7b0b898c5ec2f0639db055c4c5ee2d3a1fed153d4f9ee2d2a1d130bc98545415ca0b54953dc55c4181237fc913dc744c194617931c3d830742d39387b8aa6827d250f708010584856743a2633c30bae8576419d60aeb0b75821cc14e61e730b0d8762c3e961f1b06098284c194617930b19830cc12c625a30408830443a020b79052c4d2ee2b3a1d5d05ae8315c3f6e0a5d12d14fcee62d63b3b062b87edc4f553b3b840082c242d2a159d0e898876c15021ed10ae8877443c023b1b0b0d8786c2a3608730539855cc19d60b1b054d87a2c13960a6b0625822ac3bb215d9138d83334119a163d067685d742c321793043e87ef4177a09851cedc57d43d2a1d1d04994876e10020b090ace8744c663608810408828442c021d01064487a247636161b0f0d8246c2a361d1b0439829cc3ce6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x273933b09fa8410e6178b34d08f3f470396761840088bfc2d02381d1fec821cc2c160ceb0ab98f33c18963bfeaeb0c5a54172a0c551b3c8ab5c16361f1b0439879cc165616eb34d05c5862e6a175ca8b0c7ecc2ce608730f3982dacdcc31f1b04ce8dffc3d395661970f9b402ccc3159d36308853c45fe67a11e6785d742e6a1df4b130c5e5c3b6e2b2d2e30d8e845a596c61b4308242c3a1608730f3982cac2dd63ccf27d05a186cf423ccf27d082cac3e5608730f3997e8616361f6b39d053e862b3a214f175f877d2cf430ceb0b75821cc3ce60b6b25d0c7c6ce743099d21d087a72c74336630e9350e8616121d130ff6820745bb14da18fd9875cc10e60b730bc582cac3dd669a18ace8f33c639e15d90afa9068610fa175cbf50c2004161216950e898242c19d60b1b1e678d9e4133a1e9d2e50821242dda09c90bc9878ccb1415ca1840082c242d2a1d130f8487ca4445a16d32c50c2d5455ae152b149f87762a143080105b587dac10e61e730fd9833ac10961f2b1e67877d4bc421dd93590c2b042d014b218ace8744c11060c83054185a0c3d061d9305cb856dc2b3e087f0bce8224cd241592184f48bb32d24352210a9f524863c860991113e8faf4144541218ece822f43b695e2184008212c3e5615d92b10c32842be966218e9385c9c3d360b9b0fd38769c2f5a2830a910d7904d84216ff0b828b87ce7816c21840085a543d6608a50efe97f042d021fb3043982cac16d6161b3010c77d4133a154d050957f066e7e0800b7e0c200412161d0b0439879cc2f160b2b0b3985764771615f4b9e0c20042d2a17e33f608242c2a161d0b0439829cc3ce6080b0ed5859cc2d020875054682c84da0209f70f9283022fd830801058485a54da0209f70f928b134e18216810fd9831cc4c3a08730539831541016154b0ed582824181278c104248287412522c04bc60c2c2415920c31055c97e02e1830801058485a5410ea514104058302c2c1608730539855cc2b5617ab0f798222c14d60c1b062582a3453522af905c885c8410920ad90576828c4133a08cd062a87a8c2b9209e90b885450616120a09060485ec4471d5e41840082804e482176b0fb5829cc3ce61d4b05058212c3e564c40b920d6e0412160873040585e2c2a960b2b2620d3e042dfe1705170f820042d2a6d0104fb87c94141208c10ba0858c419725f818fb78af3c2d5d4f81840085a54114a1dfd0efa82b043bb15b81b8c0821cc1016178b0b828b87cb30209f71c6f9b404144a09a50b7f87dbc3bfa0be90eec566062d2a1f250f1882822e3030b090b4a827cc2fe6174b0ad585eac2e0a2e1f3f8087c24143a088d0f4e85ed43d660c550f2a8abe42dfe6d0104fb87cd47c7e1e310605829cc3de61d4b05358306c793e0ccd0f8887a8c17d23242bf80c2c2410924e0105468b0142f6a2af9268085bfc15da1f350a9887d3414d60a7306058ed7413ee6d018bd28e37a9a0316950f59822943bfa099d1349823b42d5e1e4304c88288c58060b2705068566c2f0e1d0ca700c7e44800217ed0f869280415da099cad00c5a54182a2436a500c20042d2a1eb305ca831543caa0b1d0b7f890dc103e1ea51c6f827dc1062235d16368302c2dea0a730fa08d31280030aed054e4fffe4ba6237e97ffc79cc536937ff85848e4a43a253bff840082c242d2a159d0e89877d42bea16750650857643db21e550b1e87a74133a175d0b75879cc3e363928917fc20042b3a090b0e85821cc3ce6178b0595859cc2dd616811e67877d42bea167506508b0fa46ff08011b5f8b4fc58fe217f17df8242c6cfe1d0a90bfc200416361f1b1b3fc21cc3ce60b2b0b3985bac2d023ccf1ae94b1fe477e2fbf058d87c6c10e61e73059585bac6f7d2fbf9b3c8c0e26f7f3ccf15df8eefe116a1df495dfc5674799e22ce91dfc567412161d0b0439879cc165616eb1e67877d46cda2ebf845a85d726d7f08010ace82dac3ed608730f3987ecc19d61f2b1e67877d42bea366d043a8fcfe2eba08b50b404dcfe10ea15f51f2782cac2e4208730ad582a325a7f0b090e89879b412da0a9c949fc2b043ce61f2b0efa4f8fe62ba235d16024d8fe16121d130f36825b42f7e0a9d15218f33a587f175d0b1e87b62487f0b090b4a8744c3f121fa504328319414ca16650f0b87f5c186e1f0f048f82a7c3d3e099f0fcf8217c15120c930b4985c7c5cbe0a25045287c942cbe17770bd987e342e0a24df970f8e37e12d234cd17098b4b46af216c704e387a6c17361edb0b9d8c63a46bf159d0fd9875cc10e60b73059587bac799e1df50b9a88b3a5cbf211f1a8f8597c2f6617050fff8f33c2bfa0ceb0f75821cc16e616f3040585a2c2f16154b0ef5875cc2f061f8d06008b87c115a3e771b8f85ddc593e09410f208f27c2e5e1e4305118749c3d361d3b1ac88d33454c13c9f8af4822e2593f08010b408788479ce172f0f218288c12d234cd12304dc7e10020c090504824c43c6216810f908f39c5419351f8b4a87acc4d9e0b5518ea833aa423f08ad1d0f8987a5c3f085b17208aa3a4c3f1775100f4e87e2d2a1eb305aa878ac2a5608730f39833ac1096091b1d678b432403f08010ace8597c2f663e7716578b1bc2eee366f0ec685c1455de178b0525821cc16e60ceb065585d742bea1df50b3a8b9ba55df08010ace877642bb2296f0595821cc19d6175d196b856642f320b990b97876bc2d0209ef05f4874543cde1ee50fc6825a413222d6294b7c20042bea1df506508b9be3e6a16809b37c56743f661d73043982dcc16561eeb11674b1be3ffe2aaf0eec857645b5e08730b798202c2d16154b0ef5828242f061e3104988f39c2c312daf8400856743f660ceb0bae85e6410fa16810f1887cd41412219d04fa4aabe2f1608730fd9876347b9d2caf8ace82e742e6a3f530400856743ffe1dd90aec8bd343bd21fe9051e879bc2e5e1ee50a828790c7f9e3c2f043987ecc155615ab0bf585a04181a17210650826643e8637209e17c5a543be61e2b06358c73c16620b550b8e82b327f9f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d3b0aed9b922e19317930b3185d72c193159d0f7e833f42eb95f498f0f8cee42ddd4f49866885f5447ea1ddab3a4c5c2416261f330ad482a52d6931d9d04019e522e6931edb05ed87a6c18b608a70b6387e9c7a0275498ece8208c14460c7d3ca4c780c17b959498b638271c3b8e1e9b05cd8316c3db6173b042d9b926479a318ea724db02410a24b88ab24c7674162608f9062892e24e0920a233e2487ee4638a093d1bfa5f1263af60b7b0bbd87a6c2b360c5b0b4d874ec130e09db0fc3892f4631d70498f6a8b4f2a0934989062892e2410460cd50f6a8575417aa3d0116f687e9c5c260ad10f4d8fbb297130c010e9382c9c114e1e9b0acd8316c2d361d3b04c385e1c17b61e4118c7828343b82150ca4c4dfa2410463c37280458626bbe20b12a0c4c7a4411a17e89866a87b542baa0bd516f682342ad1308010ace85b4416ce08d7061b824dc156e0c773d8458a261002159d0ab482b9c3eae0c8f0f478213c3c9e1f4f3d845e226123e175f1f145a2261002159d05b487c3c2f1e380d1c468f8a2be13159d0e898320c3d0662090b5759c2616e21da8a384cd9047c517b099f148242c3a160b0b0439879cc2ae6178b0595859cc2dd63ccf0eec857648fe2175d32b88830ab2131da306225a4263b3a1fff04ee85e5c3b6e08ff0f7f85ecc2e0a6f70a704c784c14063cd6ab04c5d64104966098584928243a257a09a090876d4d41317a304a2528263fda081d10ac548265eea17c4b104c7dbc496a5921120987762d81317090e9382c9c3d36159b0e9d879ec16f608c90e9c8779410f150098f21826447d7a0822bff8c579477b95ff18ace8c75cb7e247f10bae995c42c3147f184008be2c2b395bf184008db3417d220c2b9f8c5bac799e31d6b1f8c768c3c2543f18bb282d52fbe32e130fa9577c63b6609b30fa9537c62faa0a450b6283212cbe309910f728226418f159f18f33919c412cd49f18584854a416521f2930b885a72fde31d9d05898210c148637f4bb78c2c4c3a4e279d2378c7a6c3b46297cad78c79cc2dd63ccea578c2c4c3ea60c630fb18784a85e30a430ed1827b43fa56cf1860087ad43d820b0caa78c76743a4e0b270f4d8566c2d8e09fb1b0182f72a1e316e30fe2583c615da15c8a078c5a6c3a7678d0afb8c2a443c816f718ece82c4c130615830ea982d4c2bee082304b485e94b8c173718ece85a6c10b61e9b062d8749c3b8e0bdd05018210c14456571840085674189608ab0aec8776410fa0ac104fa585c6161216950e898747415da0ced165a82122ace31d7b05bd919c63d36159b0b4d874ec13b678d0b938c5674165608ab0439855cc19d6151b1d2185d72e8e32fcf0400551c62d2a159d0e899b4c4196617b30f6a857543baa0bd52dd88757416ba1e230f4987edc3f3a0a5d05ff82294a6a15bb18b4a856743a2642b104ae8557411061d9305cb87adc2b6e159f043f833fc2f3a16ff1e80822943bfa1fa70f4d875ec2a7e08010fc68b84c13ee261d1ee78da743bb215d90b0587ba42ae63c1d045595884790542b1840085674a6626731041a830d4162e1637049b8747c2ebe1f5f0b6f85f7c12be16f51e8087e3411562e130ab9823dc2c162a9cb398dacc4116e178f28508b4fad6636ad111bf98b442ced53318b4a82294187e1677066788dfada630801058485a54a0620c81054085b443da21d890bb3820dc196e1eb704db87edc10ee72310eab953842d2a1d372ec894b442ced5a318bc582cacd3414a31852587762e46316950ace87c941412080b0b05821cc2ae60ceb0625822ac799e1dd90aec877d42bea163d20d0540c61002159d35e8820d4186a175f056f82f7c6e7157d1843999f463ce6090b058d87dac5f7d6bd18b4a90b442dce08d7044785e3c3f1e0a4f0b2782d3c2e9e6ad12ce887c94f5a179d1aec88263ab3a33e0d0bc58212c189608730f39855cc12160b1b0fb58582c6cf2099d0f4e8ff64f5a3098f2d68d764412ed6ad18b4a8333c3d6652d1845298b463bfa24d6a168d63442c460cff11bf5b3462f4a1e12a668c7a6c1736169b0e9d8576cf1a334cd18c7563462d2a159d0e89933843c4615230f498264c2cae0c77062f855fc15fe1f9d052e87c4c9b225e510f9289874c6a15351a7c899942c6a369910400935442d026d518f9a98a429aa30801050082c24589a099d0f4e89ce4c2a2087304858874cc3c1615184058b174fca33a5d0b7a579462d2a0bf72b2882294bf215651bfc897142cca308010efe8284c6786161b0a8d821cc2ae61fb3045593e042d015c51840085cfce72216810b82976443f1a2e1f05ff8e37c3bfa33c304d28776417d20aeebfc8d3e44bf230bff37c8d76442e7d4f918400877f4142633c30aec8546c194215730455857d2e7231fb304398586cbb22285d05ff576462e0a1f8d2b30536462d2a1eb305ca831543caa0bff0b8290642d3237ae10518829ac578a0a08b0c8c2e6c3b4d41918b9f87e34dd215e918bda8ecb2dd232e1f35709aa42ed2308010fd9879ac2d020a71053a85f32d523164d364887cd4d9c262918f1882824199a227106055b24610020b090b8487ffcacc20bf716269878410e616f3040585a2c2f16154b0635877ac18120a093d7085e0c3fa20931058882bbc2b4a7a110b40831cc2ce60a730f39876ac3a161eab0424830343c5209290e9482a7411da168d0aa18308c3a4e0b270f4d8566c3a760cbb1bf6823243d2209e50b145e84610020c01058485c243c420b21045087c8414e20c710bd8879042dea2a0d0adf8587c10920a91059a82ae43dc6150b0585829cc2ae61f4b04a5824e414f217790aa18308c3a4e0b270b938229c3d36159b05cd8316c11b61d3b04c385e1c118e1da705ed8dfb4141a1e130468824342ca20c4918fe5878610020b090fd98242c2d02278d0605829cc14d63e8d3d70c2bb4146208ccb570c2cac115608730ab987ecc1216160b13c69b386acc20bf6a670cfffc9642237eaa70c7954bac164e18a898cc3c122578e18b4a87c94a1424da12eb0826743d3a) (ReplayFast.packedGroup 6 0xa6d062485ccc180e0c671b3887d4c3dc663f0b13cc30042e120b130a8e85a6c11b61d3b04038211c3c8e0cc70fd388f346fda0a4d1247831ec14f60b9b0fcd8576c120e17270ba382e9c19a217d505118308c4e423cf70f5485ccc14da36710b28824743dc61ef10ed0874b2cb73151d0baa87b9413ca15910b70894dc6c32248f20dcc7a6c18f60a7b0e9d87e9c2ace0b9b0fcd91ae6120e174705d39aae679ee781905365cae63ab60b5b0f4d8566c2d3616c7043d932e6479a248eba5cc5474da7216d50baa827942bca78390f4d87b6c2c0e154705138749c134e0ad105118308c479a094304cd8766c63520b190acd82e6c14da2add0eb385cec18ce7818b69cc5c24e4720c490f34964e43b8e6e991ad6564e682721e9b0b4d88f34a2730ad127ec8923a82731edb0b038749c6c3208d10bea8308c479a1f610f7c968e6133616510acd8336ae47378390f4d87b6c2c0e74393d9487d845a6e3618ba1cc5c2414d217d50f5482342f0730c010b8485a6c3a7616c70f2088f3411920851124787d449fb34729063d5df66180217090b4a831042c221e11048885b9c172e09810524913643a060ba53a6c82c943fce08970fc69df2411a216d52d6c8566c164e0a2304218290cedb21e9b0b6387e9c6af176d98a8e8741c170e1f470eda8bbe2b5b3151d0fed827ec160e178704638259c136250290ef69e824121974d996269d064c9b3314d0b4a5136646fe15e6bc6cc8dfc179d58d98f66826b478a24ca90a898288c134e0a430f4d9bd6616261e470fd3891d43ea56759a818828ba8eb308011ee7877642bb274710b05855cc115615f50efa83284d6416d598e8985e4c446a0b1b04398b33a8ab32ccf1b4e821cccfa20a0aa4acc740cbcd171598fc68790c132276593f2cc288c92424e49062892e22ecb308fd3a748da742d8e09c7050587a6c17361e7305c38561c3ed60a0d04ce823b456794c598bda8dda2e8b30961053085a02c8b30b0905c4955a2f0b308010ace85a04ed220a750f5e8fae2c0b31fbb0b1c501663f6a3720bfccc2004116e178f0baf8b4fc16d60961053088352f733169505928d732d733086705338566c3f3608fb0abd88ed2fb331d9d0f5d8799c15321f3d0fe95566616120a1d060e82124560a090b159a85ae2e33336c5054c546661002159d061a85d7c49715e998b618308add330c5b042d88f32ed33169505ca831543caa15551b3c888d416360c9b043982dcc1016170b06049e86414114c998aa085a02e9331fb30b399926610e61e7305b58742c3e362fbea44cc2e6c3b363ccca84cd17a487d241e90b6a9cfa2be3308d90b8c855f49fd17719860085c243d0215a10ba8820a42b216b19860082c4cce924d1905ac82e842f42152d0e998778a9a330c010b84879042f8217510f5485942b23320d9117a8bbd44df17119a1f4907a2a23317ad3db45846697120a22a08cc7e3449bd7e198bea8581c120e1e9b05cd85a6c3a7646198f1d993a2f433080105848b8dc4bae0848b90cc202c141662198439879cc12165fa0ae0cc23b43fa56c1985568b134e833099d0f4e833b457f22cf8bc0cc7674162616d50af2943a43ea608e3200cc230c3c2617a305ee5bfa611c61e12a7f4c5f0c17a60942abf4c338c178967e984d38769c3d360b9b0e9d8241c679973e9846a8d6447f9a2784a1f4c28ec2a761e9b062d85b1c3f4e17a71418597a6edd241e8a2f4cf3342d361d9b042d87a6c17360c5b0e938913283d33a050a84823c44da2203114185dba685d266211a6685a6c3b3631a90f4d82e6c2f8609a7063389d3285d31dc73e74c316c10b634ccb674c7b8c19e217c4ba74ccb643b3954e98f4c85762c9d334cd143a513a63b3a0b130fc985c5412860c85179a543a62e120b130bea827942bca20ecb7b4c30043b3a16390f1c825643cb23e78bdb4c767412d215e11d0288bd42c721e391a329f5a62a26091305be8c7e29ad317dd0fda85d72aad30801058487c04110217e10bc48745c2b2e4e690e819f9a282d3367938345f9a63e2e5e698fc696524e7914e6984f3822b4acd35269058d87c6c10e61e73059585bac799e6868a934cd9e498d23ccf0675821cc16d67068a634dc1a416d61f6b0439879cc19d61f2b3434c77d42e6a2bbeb834c744c133a1e9d06768cd22ff5317ed0bda87a7450420c8cbbd4c2c6c3e3608730f3985bacb4615ba984978758417ed4ba984e7875842eed53a98eb0825dac7530bf11eea50ea63b3a1fbb05138a8d2db5309691a668e704180155a9840085674799e2f4d0eec8d5ac2bb149a9860085c242c221e110fa8506a63b3a23cd0f1c8fa6467a94ea985b5967243ed556a9970c82c4acd53169505ca831546cf22235058d8326c10e60b73040585c2c7cd95ca98b828933ad953158d17df532a618463c5105af8e0dac9531d8d3c70512a62dd6091b2854562a611aa37ed04128bdd4167550a993678284ac1531d9b14a68d4b2fe530bd5046a85b5413aa37ed30e48aaf42e75472985cd8576af6530c0113c885c22d6530c010ece878d4126a17f4b194c5984477943299bf682b42fa53159d0e89833ac163670c8ba94c749c164e17270f9387a6c2b360b9b0fcd833ec13f61da70a83937c499915e298b0482b1414894e298b848749c114e1e9b062d874ec17b629790464528a615a2316d0bc3548a61002159d0b3985bac2d0208190bae530a63d2237350486550a614da0912b214c749c3e4e1e9b0fcd874ec2a0e76c8b814c7b8c14d9502985219ab242a1a1d0d18fe826c482420944bbe4c7b6c17b61e9b062d85b1c3f4e08a735a48d5e2e7932a8f11e69d7243d361edb0e938c63c73ea3578bae4c74ec3f4e318f175e8d5e2f3930c5b04535672610e61e7304858282c7cd951c98ae083262c3931fa70b3387a6c18b616070f9d9db266fda17d4ab64c5c242eaa0b150fe9827b411916ac985219ffc2959315e50ed182912a59334253164c25a42c1142c98b8485f542f8a09e51c10533262f661d030f0955326134e1da70f4d82e6c2d36))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f5d0abe82df495e25e050be1524d6180217090ece854742b421651046c87aa413520aa905be85df42faa1d2d048382e6c168e1da72a14548d618021709058987b6c2c0e0ca704d385d442faa1ea90ad0833e42ca20cdb056d85b6c2b360b9b0fcd8266c10ce17bb0503879046e1e08d9054a85c643f264af0b5eac5c243b3a1d19058c82f7493aa1e9b0f6d87eec2c0e17510b1c8923c2faa1ea905ac82564b47149d58600854742d361fc70fd38d8dc491e1e41063d829ec17361f9b0aed85d1c174e17511e7b87684bcaa0a6cb16ac30042e121d9d0589854743c7224dd0fdd821ec18f60a7b0f4d8566c17361f9b046d874ec19f61fc7049387e9c3fb60cbb05838231c2f8e16270aed8241c2e4e174705d385d442faa1ea90464939542ca242550f40856843b423cf70ada829b4bcaa0bdd0bd18db14197a44e90fa9579565b1e0ae32664539563b3a0b130a8e822543df21f530be187b4c3f064cc90a899fe9417b942558600876741626151d0b2887a042b6216290af68274c3ba636c526648d8442f8550559a9a9ce543c721fbb043d831ec3d36159b05cd879ec16f615db048382ee4577a1750b9cac76743c32151905ee926542d361d9b0f4d82e6c3f761d7b0653825ec18ce3a01334a526567f7226f90fdd821ec43021e9b0acd879ec3f4e0b7b055399a563a72469598e292bc2f52b0c010b6387b1c138e1dc7156e87a6c2b360b9b062d87b6c3f761607066d85cec10b616391bf685d442faa15a1067c93462c12b0c010aa8875443ca242150b6387b1c2b8e1dc7156e87a6c2b361f9b062d85f043ab61edb0f5d87eec3df6160705138749c180e15270b7d8216c2c721e410f2c8556416b20c85310a85f54ac2a15b90be18b6f42d8556158b8485644fe8a0c490be482c6495920a9504a18b6f2c42b1eb93b8c508562e12151d3ab29cae4e02a1755041487b942b221d190f1c906e43f7548158ab391ae2e02b5fe52de2878642d3637750f1c57f96180217090ece85474b5ca169b04cd8766c2f361e9b0acd82e6c3f361fbb0b038551c134e0c3b06038251c18ce0a470b1c878e42faa3cf7052685f0416320a6d0ac882f7418920ae305ac8756412b2177d04f899d243a595ae5860085c24491e1fbb043d831ec14f61e9b0acd82e6c3f361e5b0e9d879ec3ef60cfb040387e9c13f6162704b38241c2e4e174705d3854e42faa63650f2085644189217c9061492c943d865f25058c9a822c6cb0c010b84874641782089118be82112eacb0c010b84876741626151d23a294b14b78a47a50f4085f0411221e390fdd831ec14f61e9b05cd87e6c3a76170704238791c124e1fa7048385c9c2e8e0ba70464829342faa28b50ad487c54192a1f531b6282f74bf4a17c30f69933242a267fa58571829b2bf4b1d9d0a8e8c6d44be21e7d33d2c74b414d947a5860085c2416261e4130d287a6c3ab61fbb0b038ff542b2216390f1c9bda42faa1ec30b99830a416b27d990b6187d4c5fea1526b0d2c5c243b3a0b130f2d874ec3cf61f7b04038249c3f4e153922128312418524925043d831ec14f6159b05cd87e6c2c4e0967048385c9c2e8e0ba70bea92c943d865f250a9e87e0c99921d330fa957c963b3a0b1305ee8250c16b21f930f69877e4999216e3054a52c963b3a0b130a8e85f0c2e6631910fa9829b43fa609a305ee855f41986097d054a87bc43f4149258ece82c4c2c721e3937b482d6417ba1f3d059e990943ea652250be185ccc2a6617d52512c784cc3220906a912c2c4c2e4e1f2705cd87e6c3b4e15072664874cc2fa964259afa8db12884b170905898564411920b5b0bad8566c1736087b0f0382c9c2b761e3937b485f5415320c951b6287d4ab78b0c010b848767416260c91137c85a443c821fbb043d831ec3d36159b05cd8796c3a761e7b049387e9c16f609070b93823242faa28b5064a87c543ea61d390b218db142f7217c305ee8fee412fa1fa0a962c30043b3a169b04cd87a6c2b361ebb0fdd8581c3a4e15270b1c878e42faa17c13fa2856e42a3233e90be15fd163b3a0b13054c8ff543eba1733057c85b0a8e8b0c010b84820a4da8a169b0f4d8756c3f761e390f5c85f042b216d45bca287a6c3ab61fbb137c9fe142b217945860085c241626151d0e9d82aec124e1fa7046497114192226f91a9a82f943c820c7b053d87d4c17361f9b0b9385d1c498a0a6d05788ad42b88b7f850ac882d6c2eb61f5b0acd82e6c3f36087b0593856ec3ff61e3937b49c6643fc97f858600876741626151d0be087f043c72087b063d829ec2b360b9b0fcd85fec2f8e17270ba382e9cad521fe50be18c4442ba60a6d2664832f45e216985860085c2496f27f7921fc97c142daa08292442894dc6c321e9b0e9d82324c90a0cd10428879042f820c910f1c821ec18f6159b05cd85fec2e4e56a905115921613b673490acd876e42ff656a8a442c8f342dc2169b3054856443d361d5aaf82c5c241626151d370288f342dc209510b4d8266c3b3660a90f4d8566c17361d5b0b038551c3a4e09a706038319c2b2217d505118308c5b1a0c490b99829b46ce21f530f71978163da61e12b702c30043b3a25371b0c87a6c11b61d3b067d857ec100e09270fd38dfb4110a500505cd856ec18f626f90b1c878e42f820a990f2082cf42b4273490668540161802170905898576c120e1727066885f5414460c23139087aa42e6636710b2885b0c2b4209a1287850fe6a3f275f911e68d864586e4cf8bafcc5a6c3b361e9b05cd87b6c2c0e173b3a1c8dfb4827151f98b8485b5499f223cd0fb085a6c13361d9b305487a6c2b360b9b0f6d82fec3a4e0cdb063382344144627212b54831242ca14cf9929b82b4413b615db05ed9cd242b360b9b062d826ec18f608a7137c906a2fef372b929bc9ede42daa1ee53a5c85b844a6e5138bdbcdb4e4c4f216e1144752de63b8e6e99169b54de618021709058985474cb7262790f4d8581c2a8e1d2704d38d86414460c2311e687b0412a2099b0ecd982a4635215910bea8566c1736) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa090518821241216170b2b8e821cc16e62cf928aec2dac19363f34a0aec9a344ba6445caf2ec5a543b3a0b130a8e82f4ccb3a1e130a89829b415c61ee30416830b417ba0c85378e8310cbf3a445d33ac828bc140a16aea22eda1741412093105b75a17610160a0b0439879cc16361f6b1b3c88972bf3b0c010b84827942c8a08c90fe8826c43b520a0904e082f0414a2080b050582b44ca3a08730f398242c16361f6b3654596763b3a153d04a187b9418c5699d860082c242e121d9d0589854743f1a318f0511880dc18460bd304218790c1986097d0f3e855f43c26091304518318c14da09e50ec287b3411920bc50f149a47411a21ec10f208da0c17da651d2b8e82124de3a5f1db98e8820ade3b1695049287c943d9d571d848585c2c10e60b7305b58326c6cf21e9cb98ec2c2410160c0b0439829cc121617ab053582124189a7ae0b28ec5a54ceb216af0402831bad23b170904d482aa43a59511d860085c243b3a0b130a8e87d4c2bca17e50be982f4c2ba6268d0f098544cdfda1f8d170f8288c3a4e0b270b9387a6c2b360b9b0e9d82aeceb92178705a38232414da0ae30416830b417ba1da936788bb4adfdb47ed051182dbc126274ad050451fb62e121d9d0a8e8749c164e17270f4d8566c17361d3b0be382d1c11920a6d0f1487b3415c60bdd065e82cd416de0b0904988282410160c0b0439829cc121617ab053582124189a33e0bd76c767416260ba52f349a614c12a610d0b6a85d54831a70ad156e8e4f4b2da456d0fa985f9417a615d326649edb43c72083911e685b8416fa169b05ee87a6c3a0e0bc70ada832f2f6db17090ece87eec18f61e9b05cd85a6c3a7609270aed85c9c479a08c90be1930b42ea1456d858987e4c82d9596d84d382e9c3d361f9b0b4d829ec5eb9416d8ece9f6b43f76087b063d829ec3d36159b05cd87e6c2d3608db0f3d8211c3c8e0b7b0bfd82a9c2bb617270ba388f34149a1751343695eb495e20bdcb436c30042e1217c30561874e43f721fe50624859443b4209a125d655eb63b3a151d1908854f414da08e3266452eb61626151d0a9982ccccf4a3190bed6c5a543b3a0b130a8e878e4107223cd0fb085a6c1336179b0f4d8566c3f3615470e938329c3e0e094705238b634ea6a1d750526829b417ba08e30f09854f42f860b330e9682ec4e95a0c09059282dbae95b080b0505821cc3ce6090b058d87dac2a7e6ca8b856c3004ea5a1fa704338319c3d36159b05cd8756c3db61fbb05fd8551c3a4e09a7066d8766c138e794d11e685d442c7226f90ad096632ea5b17090ece82c4c889a774d0f4d85a6c3a760abb0edd8249c3d4e23cd29e687e4c17ca17e505e98574c1192742d063d829ec17361f9b0aed85c9c174e17510be193324985b0a511f1b5d0b63b3a163937b48dc3c9f9a15a70ed38566c17360b5b0aed85c9cee3217c30abe823629f9b0c010ece933242a260b7d046c82f8c2b420ba10416876a2a79b0b130fa9977344df271ccaee6c76741626087b063d829ec2b360b9b0fcd8589c2e4e0ba721a65c7362c726f691b8792b342b4e1da70acd82e6c16b616270aed85c9cee32554d1a2a85f0a959b1d9d226687d742afa4af1055385a9c2b360b9b05938789caa9a17c2a266c30043b3a0b1305ee823643e7a0b3d0ad0933242ea2153305ed9e7242f85774d8ece82c4c3ab61edb0fdd8551c144e1d2704d39e5343ea6434daaa685f0c1186153305ee87cf43c25554d8ece82cf413720942bca6c5c243b3a0b130a8e87e4c17ca17e505e98574c2f864cc90a89879f414da0bdd0416830b42e324c4d04cd8766c2b360b9b0b5d8549c2e763b6d0b6153136180223cd0f209dc642c71444d860085c24162616c70f638271c3b8e1e9b0acd82e6c18b61edb0fdd82fec3a4e0ca704d38336c2a4e173b042d88f342ea216390ad09d4d45282598d0fc985f9417a608c90be1829442d85598d8b8487f9487520c490be185be42ca1418d858987b942bca6c8d0b638271c55ba1e9b05cd82c642f0a0a270e938269c18ce0943266487d4c2a6617c2b646c7674ce1a0b190bc28746417ba408d0fd38319c3d360b9b0fdd8766c9971408d858987d4cda1a1f6311e68784c431a49d4b386c5474727a6d0d11e6878e43f760c7b053d87a6c17361f9b0e9d92052da1b151d0b4d8266c3b361e9b0acd82e6c2c0e154704d38759c2e766ab8b086c76741626151d263a88f343ec216e105a885a6c13361d9b0bcd8216c3d36159b05cd87e6c18b617db045d87aec3f761d7b0f7d8581c2a8e0a270e938329c134e0bbb04138549c2e76097b063385bec3b8e17d516c68205414da52f536fa822543a2a1f5306428768c99920c4505718df12dbeb1d9d0e9c987d417b262750f0c82f7415c65e550f09825f43b462758b0fac76741626083905dc9ebd43eba0b7d141e8784c3da60942bd7ac767417ba08d90bd187b8c999152f58ece82c4c2b6270f5041c9d4d417ba44f51b628800c11b144f585898225415f21f530fc185f0ae1eb08010b84856743b3a0b130f74969d4112a1d150f8a87d4c1192162904768274c3ba64cc90be18298c3cfa2941333a82dbcd2ea0b690fb482c3c3e8a093116768772ad2eb16950ace8744c6e6e76750aaa99aa419061e83176685abaeceb099d130e93aa2cceb16950592824942cdd5a758ece874e4c4ea0a99234a82f72c4eb1d9d05898db14167a2dbd0fa9531d618021d9d05899ea548b6a08d51bf6987243a760b3b0b9d87a6c2b360b9b0fdd8749c194e09a705dd8549c3b3616390f1c89be4ded236371b879d4d411b20bdd0f408db143e7a3fd50fa9854cc999145b58b8494154c5aa6bd52a5a87eec10f60c7b053d87a6c2b360b9b0fcd8236c3a7609270fd387f6c197608c70aed8241c2e4e174705d385d442faa1ea9272a90954119154b58ece854742c7252350f4d85a6c11b61dbb04238791c124e1fa737b48dc3c149a49350ba88276c2bb60bdb0acd82e6c18b608c705538769c114e7535046c82f7470ea4924ba9ac76741626) (ReplayFast.packedGroup 6 0xb9b05138749c134e09c72aa6937f42f8575138b8487e9c2cce1e9b062d8289c3a4e1f3b2aa68232414461e292eae5f84e16266863360985b1c138e15c70f4d82e6c3f361efb0b038269c2e760c670b7d8dfb43ea61da331615b04e18021d9d058985474b1c65ca32eae878a45c6e49e30f719e78c134e1da70f4d82e6c2d3608db0e9d8211c3c8e0cc7049387e9c2bb609070b938dfb4149a091d0fa985f543a5a1d151b6282f742aea58630f205e78e162651e323788784a93c71fcf0ec788dfaa3c7151d045d87aec3df616070aa387d1cb5c608d530e49428ce0523cf6ad71c5c24162617d521718768cb9c6250ca171c784c2d8a0a44ae71c76742a3a1f3d0ed1857b42c521691044883262b1c70c010ece9f98ca6c61e9b0f6d8289c3a4e0c23051182cf417ba1e7d0f098768c12867f290f8c856e4c1523b3ca9b1c2c4c3a760cfb049387e9c6fda1f530ed18784ca2c60b270f938566c3f3609fb0a83937c2a2c71d9d061189c847c6d7e63860082c4c134e15a70ed387a6c2b360b9b0b4d8236c3a7609270fd3826ec2bb609070b938dfb43ea617d5196089c846d8a0c990f409618e2b824d18b431c2c4c3f26772326519728c8f4609a70ed387a6c17361d3b048385c9c944547a3860085c241626151d26fe8308c3a4e0b270b9387c9c3d36159b05cd87e6c2d361d3b067d8211c3c8e1fa7065d827ec118e0b470a838dfb4190a0a4d1e7b829142bda0a6d0bea953c42c260c950f99823243a5a16290aba822443c815ca3aeae87ec4b5b94ca3867185c54a1461e9b0e9d857ec6fda17c50bea82e14944950a38b038269c2faa1e131bf682e14a4120b3abb91c5c243b3a151d0b6387b1c138e1e9b0acd82e6c117616070fa38289c2e7615ed1bf685f545b7a0c95059e8250c119215b90b145248e16261f8d170f9ddf4e97a5cc319e79408ca44616c704e387a6c173616070e9385cec94470c231bf68c6f2a4470c010ece82c4cc9fa42c3059385c9c3a660c950acd82e6c9c5209bb0ed3857045a061e12a811d7f0cb78609a71dbc8769abf870b130b638271c3d360b9b0e938319c57820a22ade1c30043b3a42c3046a9a70c14463579059e87e9c2cce1e9b062d87b6c3d761f3b064c85704631d69c3860082c4c3a4e0b270f9387a6c2b361f9b067d87e9ceb921fdb04fd8259c2a0e1f530ae090bc43b4609b13161d37c43c2542c3b0e4990a46af15cc3858985b542eaa15e50bc292d0c3ea61fa704338319c2cce1e9b0acd82e6c18b61edb0aa38749c194e09a70b5d877ec128e0c470f9d82934d3394b438a8e9350c2d8e3b0f0f4d8551c134e6fe905365350ec9fa172730c89540aca87464304d38569c3b4e1e9b0acd82e6c3a760cfb0b6387e9c13f609070b938dfb4e30666438fc68d5e28c871709058985474b10616c70f638271c2b8e1dc70f4d8566c17361f9b062d87b6c3df616070aa38749c17761dfb0b9d8319c2df6085b1bf69c60c3f1a777d3a5e8c63c18463b0f0511829b414861ecd0fa985ccc2a6608c3056185f543c2626ed04f28228c3b0a08c905e2878a4de3a5f1d35415c60e1626153f256e9a17488ba0a090fe8828c4d50617d5042282514190a5a838ed18800ad5070b090b8482c4c2bca09e50fa98232410661e290424887e41216170b043982dcca2b958838b8482c4ccefa1f9332fe854fc95ba5e030baa9a17488ba0c0926fe82794aa060c230be1975743c521fb1046496b743a760ce30f4d8784c144e0ca732ce5540e2a3a1d270b9387c9c3d360b9b0fcd874ec3f4e156705a38541cd5715e03a56e911749bfa1d9d342e8302414120bb10fe8963f418465d5d0f1487ec4b5ba0ce30b8a97b742f460bdd37fe87a6c14b616070e8385f54136a0b510ea8879a4b15216210bac9eca2dffb0c010b84854742d361d3b1b8e8dfb4119217590bea879043c0e08910acd832ec118e15ed0b14537f63b3a0b130a9990062cbfb1d9d0a8e87e34eefa74bd327e8749c2e4e1f270f4d82e6c3f361d3b0fd38559c168e15071bf68f3dc14da08e30f0985e8c17ba08c3287485d542e2a58fd378e87f44a9fb685d0504593f6184635790461880dab1fb1d27059387c9c3d36159b0fcd874ec19f609fb0a838dfb46c79777d8b4a94df42b39677d8b4a85674e5ba7f3d0fc68b87caafa537d8aae99d64145e1555052a828144c3a757db8ac85abaaafb0c0105899d2f4db7a6f1d3d3e8288c3a4e0b27281e87a6c2b361fa73ae487f6c12ce1f5304e090bc413617a7d860085c243b3a0b130a8e8290cfde208430fa985b8c3f4e086706338599cc3922b4d048987a6c2b360b9b062d82354162a1edb0aa38749c19b6094705638311c3e7608c9048e829b418460a4d18c787a4412fa1d2d046885a842ca16dbd8ece85474d0ba0c09050482ec43fa2503d05118308c6af27ef10f3e825f43f4e086706339872412261e9b0acd82e6c3df6154704a382b1c15f60c470422829b4149a0c850e9682c54123974bd8b4a89a34d0ba0a0904988543c2d9e64d93c70828144c3a715905975fcf62a7e4add222e85c241626151d342e92b7418120a0905d887f44a07a7a3d0bd18768c3ea61fa706338599cc3921e9b05cd8316c11aa08bb0f7d87d1c144e0afb0f9d821142bda0c85058a823242c52169104a193f7414457a3d8ece82c4c2a3a1e130a8982514bdba1efb04fd87a6c2b361fa70ea387d4c14da5add057187ec417ba5d5d0fc18288aa07b1d9d05939dbc42b360bdd04fd9a8229fbb1d9d058985474baba1e290fd896b74bdba17a30ed182f743ea616e33b7887e9c10ce0c67048985f0c3d36159b05cd825f42a8e094705638311c14da091d0526874b2bdbb151d0f098544c128a1ee304fd829b42b361d46ad6ec2c3c46fe1ecea56edf5742d2972dd8b8485a542daa1755288e87e9c10ce0c670b3387a6c2b360b9b062d87b6c2fb61efb0aa38289c3a4e0ca70b5d877ec128e1d9b057d8311c3e760a4d34ce979741446415d04f2823243c525d5d3eaec7c942f9d5d5d85848974cd0ba))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010600876742dea3eb9059a87cd4157a168139b887884479a1e411f9682a4417ba084315fa541ae2d2a1e55326c501ae2d2a1f251e679e3842aaa257cbbd5c5a54194a752ab3d5c2cacc4321f2abdd5c20042b3a43ab041a830d4123e0adf1b9c50eae2d2a452b046b830dc2b6e5ef30f2a87c94194a4b2b342e8fca4b65608010ace87ffc731a0b6b0bb587dac10e60a730f398242c155615ab0bd5829ac2bd60c0d225585a043e6a1e310b7a826f42f6a0bfd0626992ae3fba0ccca255c20041612159d043a8fae42d7a088d1b908287416420849051887fc29e570ceb0b75821cc3ce60b6b0f8d9c1a2b65716731b209458296573f290efa857d42e6a1f350400856746cda0875136b5d4ae2d2a1eb312be983228a570b090b4a8744ca896086506328785c3e1e151f0f4f9c8ac19661eb30f2a855542cbe4c2b04e793684487e08fd23ac5c8ae2d2a542b0f9283294139e165f0bd9930ae3a06742baf3485c7aa857171f2de587ecc3ae6235f043982dcc139e080b059582dac3dd60a0904ce875343bea08fd30648597c2f665e68ade5c5a549e960c0905049b32c139e1f8d30e5823f43bfa243f0b2f82814180a17b30b97876bc92421e4304c883144c23161cb840085a54599e4759043982814180a0aab0ad5878c42e5e1daf060685a043c860991045082c84a092154305465b32ebe962ccf0439833acf196634b0b2f5e32e86961f2b0455879cc2ae61f6b0a8d82674169a0a12afa5c23f48a965e68a7a5c202c2c1608730ab9833ac1156434b30648f33c2cbe09cf31a5c5ecc92b1434b8400856743bea15f50f9a85cd42d0216750bae5152e2d2a15d51e8087e9c18ce1e9b05cd87eec3b3609c711e69ad24491e1639137c878e4ded21e6f1b8785cbc3b5e09ef040282d543c56152b0439879cc3f660a0b1edb5512eb1160cb3066a87b542baa0bd50bd98f4045bda1fa706338599c3d360b9b062d87eec3b3609c70f9d9162cc3160b970f6f854fc2d2a1f8d18c788f34145e5bb10502830142d5e528b06375162e2d2a0ca51ffe9ee64147e155735a4932e2c3171695130e895f4b91616e70b478263c3f1a318f11e68203cf7e66ad105028283ca5171e4304c88fbb418a27e88ae45d1564799e60c9051f8555c117e1d2f3c45c7e34dc91588b8b4a917ccd216470b0b7385a3c199e0ca52b85877f4101e770baf348263aae17098f2f34977ca8e171695268582e5c3dbe16ff0f59832944c3a620b0efe828bcda175e690a9f5342e2d2a5ef306528fff4147e15572f34822fad2171695047e9782ccc1616e705cb9582c2aad5e0b8b4a85a3c3dbe0a3f2b05c3294bde5660b8b4a85674f016155d0b7f87acc194a261d3105cda741416160b0f05879cc2ae60b730fb5822ac3a366020bc05dc02cdfe65ff32af997bcae0171695066783294bbe6098f2ff9c7e34cfe56ff39ffe95fcc4c3a4558abf9d1fcc2d2967f3aca49ad228fe70b9539f95efce2d2a080f0f0783014d5a173f38b4a82acc2d660c550aaa9b562bbe7169506678203c3d663c42aaf9c5a54194a08bea2f9c5f8c2c9a6ef2acf9c756417b969f385898547419c61ee30fa9829b43b461512af79da174d8656ef3860085a543b3a77d92c19878d4126a15350e9a85a3c3dbe15810bc085b74d0ba78d9066c8740c174a6c33052a87954132a17950592824947e521d6f05f78557c2e120b130fc68b9f4115e55b30baa8579413ca54730464878a4f2e61f530fd38219c3d36159b0e938549c184616c3052885964d7317973840082c242b3a083310fc8267416d6176b0fb5821cc14e61e730fd98242c155615ab044582124181a0a310ff8857243a221681045082c842bea3eb90b5e8dc82a8e70b130e9d82cec3e761e9b0acd8316c3a4e09a70efd8599c18461f5304198338c15861e130fd7876142f8a0bb10ff8828c4db66087305b5826743d3a0a1d10fc5b6ce1612090b15b08b8d2ab670b130a8e97ccc3a760b3b0f9d87a6c2b360c5b0fdd8581c170e15470fa38749c134e09470b338308c14460b83052187d4c2e2a0ce3059985f54985209130ef6829b4121a1d2d0a888254417621e390ff887ba4146216b92acc8752c5ee21e9caf99c2c4c6fda5a33319987d4c3f4e086730e487a6c2b361d150e938549cbd3163338b8482c4c2a3a1715067185f545bda160704838541c3d360b9b0fcd8236c3c8e0b470ed387c9c12260c23053682ccc15861d2d0b78823242ca24188ad19c768c14862efd051187a44164e75290acd87f6c13616c3396269936414123f2904ce878c43a9a7e50ac19d724c11fa1d03050185ff4e9d216c70f638271c2b8e1dc70f4d8566c17361f9b062d87b6c2fb608bb0f5d875ec3df616070fa38269c3cce0cdb05dd823ec3bf6173b04bd8319c2df6085b1bf69454c95a61fd13b6989a3488ba09310fb75db4e162615a52ea985f54e1a61f530ed194b4a95a7153f256e953f2a5a70c010b8482514148a4df1064287454162a1d3904649234c9c124b930f409346291a7169118e25c34e2e121715064a82254de3a0c85046496d4cd0ba0a090fe882114b9c60a44ada9c5a542b3a155d05178207c18de32c30602953a2baa71709058985d542bca1ee504f287d4c2a7208c90f149614c95ba4452a8a9c5c2416261f8d18c79ba4c2b4a73930baa857943dca09e50fa9854e411921e292c299114cde3a39d706719aa0cd0ba26ed051887fc417620824a229daa0cd0ba2082ac29c5a542b3a1d130aae82a0c2d060a2f0b5787c94140a32c30aec91d64bf82169914278980c75ae38b6a5c9d4724180173938b8482c4c2faa69930fa99fbc43b4642f12b6482324190a74392564897f413616993860085c24192a0895046487a4411a20aa10b285ba4e2d2a159d13469d2f42aba0a2f0fb7824c41412080b043987ecc8eb2155505029d5f2b9277aed3c49828942b4a44933bbe9d2f28927153f222e5e24e162665432491854fc95ba685d222e8302414120bb10fe8828c4fc2615e504f29d44c3ea66a830e9d85cec3d36) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa870f4d82e6c2d361d3b0aed997ea848f0b1305fa8221c150e16870f4d82e6c3f361fa70b9382e9c7fed6847b5948221c190e0a870b4387a1c3d36159b05cd87e6c18b6083b0e9d876ec2bf61ea70fd387f6c137609fb048385c9c12760ba70b3d8308c53d21e39054c9c61c10da35910e8487e146e997187858996a1c3ea615330b998d15412261e130ed682e142f0a17c5145a857c2b50f1709058987e4c2bca1da326648544c3b5a1fad05f187b14138a4ac91ec785f52890f17a505d2875dab10f27750fe25a21e11ce0cf735035c21e3ed61f1b22835821efc0e17550faa8a33abe0f0c010b84858443c22690704b4823428e0f0b130a8e824342a1a1dd30ef65cc1e2e121d3b055d82324162a6708ae83c763446fd6d078fff8753c2f660aceaa83c5dc4f65165078ac68e6328a0f1d8d17df5e41e3ffe1705047f5a41e3ffe1705042b5c41e3ffe17050aff5841e16e21dc4a083c583410197e078f7199feabc0f16c70fd38f3da9c0f0a3b0a9d87a6c18b616c70fd385e9c79ed6a078426972a2940f0c010b8485b1c138e1dc70f4d82e6c18b60a3b0b9d8216c2a121d090f98832c44a3168078f6d8576c3d360b9b0b4d91862800f0c010b8482f442fa20a7731fd5dfee115a1d8d2a9d59feef3f66ce8a3fdc2c4c2a2615d30ff28318c116237350b6658fee3e6e0969387d87822bbf71d8d045688dfa9bf72e13135e5d7ee2e1216a51ed6597ee6ff2318ea2fdc2e9c122579fb9f668244ab3f71ead32545a7ee5a72318ea4fdc2644ce7571fb8b4a87d94c1e161fb8f528244c46ee1512af7dc7ab48a556efb8bea82c4c128a084504318800c19097afb8b4a87ffc3bee0ca50eff5cbee3a26099d194c87a7285f7160305e18570c3b861ffd11215d3ee7a021fa7063387a6c17361fbb04e38923a91f715e32b045c3ee147643e90f4d85b1ce9d17f7b8e9d85cec3e761e9b05cd8316c3a4e09c71df15edee100216950ace82e5418aa3679156b888d416361f1b044d821cc3ce615730b4582cac2dd673f12ad48f33c3bb215d92ff882274ecf60ac10ff4906843de9767b8400856742d0216190650858f43de96a7b849e8ebb294f71e4304c89f962a4f71e43159e589ee3f760a7b0f4d87e6c3a76093b1ac887422a8f71f8d0aaf591ee3f1a098ea23dc271c5eb23464ac3dc7eec18f60a7b0f4d82e6c3f3616c70fd385c9c174e319113a685f0aaf77366d0afa821d4d6757bbb860685ed498b216bd1f5c5ceeec19253bb8675992642dd543bb9f9496cac9e56434ab6ddc7d342e9a16a30598556ee2baa3096b2ddc2cac3e5679bb8439879cc3ed61d8d332d5c6ee3b1a5198a8ddc5c149d7561bb8f3185e4a83771d1305098304c19463f74a75dd72ec19aa1ed50aea82f547a022ded06338599c17360c5b0ecd87cec6ff27b5aae5dcb87cee763a4ea65dc56743a261fb30b39875cc10e61e7305b98586c3e361eeb1367902ee14260c1305518328ce1914f3b855185d72ee771705170f8dfe2ce771e430fdc899746eb95b3b8bd694262d67708010ace85a042eba60c91ddf50cee3ffe154f05cf8577c3ffe1d052d1d554ee3ffe713b04df85eb4a27622a91a66524eea9c21694b89dcfca4ccc1513b8bd69c462c2771fff05f89c76c2a9e0b9f0aef829fc3efe4f9b0fff9a8ecb477237f0f175a8ee19b216952f7987954164a1fff381d826fce4326a6b39f5879cc2ce6166b0af5999ac16d62dcd2ab55c0ee10021ecd342e917acb656398d05b585dac3ed608730539879cc12160aab0ad585eac14d60c1b06269b76c2d020c0d22555b76e2b3a1d130f9a878c4199a1f4d0fee82b4c3d4569db8f1c8d8dc2c7171db8b829c96cb5b666db3b6d9cb6c2dbe17df3e2d5db6e11060cff3e2d59b6e3f4a099f042f9826ab5b70a8f04a78233cc13572dbbe6d8223c2c9e174f3d0d5f36e3b3a0b1327cd9e96ce6b67c5b0aee82c8c2e461e57053b85ffc2f661d0305d28784c134e0ba70f4d87e6c2d360a7b11e696d6cbde57b5b8fc68c63ab6b71695059282494be91735b8b4a87674162609dd04c18560c2f2e1db70f7f85ecc3a060ba50be18749c2e4e1e9b05cd85a6c18f623cd2f7982c94124a08ef19dc8307aacb70873332dc242c16362fbebd2dd296cf8b6237f0b175296e46fe152eb92dc213c2d3e1fbf04bf9e86af8b7170905899826c3f4a1e6504b285594122e0a37044782a3c3a3e0b1f0b4f8567c9f361e5f3bcd8740cf7354f9bab0585a52ef3717e30bd996e6c174a7b9b91bf8573ab73708010b4a97bccd0ba45eb0f2a82c94124a1f251f9496cac12de15ef0ae79ea6c3dc60c9f3535999ac3ce60b6b0b35857ac10e6696b0b7a87cd42d0278590538825343fe17a9b8f8f87e341802449b05e28c0d42f8a155939b882ec43c821ff10e8c87f4449ba0844a24dc57ec3bf61e9b0acd87eec133623cd19dc5826e180216950ece82c4cf43615690474833a42dd20c8f0f478213c189e1e4f0b2697bcc8bd60a250592824943e4a0ca5047e8743c2e1e0c0f0567820e42f661fbb053d87a6c3f3615fb0fd385d1c174e69f3266496a0c1789661b8589826b455217a1bbff5859b43d2e0ab70bc785d7c11be17bf169f82dac3ed608730f3987ecc19d61f2b21a5823f46c7e60c9041782dfc2f66401baf34878faffd7170905899eeac3eda09970b5b87e3c153e1f5f066f821fcf5d645eab9f5c20042b3a67ab3535877d42bea1e73063a829d42ce616eb1f9f517ae100216952f799a1743caa3f292d95877d42bea434b0f9a833ac2d020873045082dac70ba1ff0bd75c5a5411fa77ab0bbf85ecc80d60c2f05d2941acbde6685d1f9496cac164a09250bb787fbc731a0b6b0bb587dac10e60a730f398242c155615ab0bd5829ac2bd6556b0626820042b3a1fff049f830343f1a44ab393585a043eea09bd0f18992ac17f9556b8ace9a5ac7d7216bd060693162d2d708010ace87ffc3eea09bd053a82ff42d021fdd0f1887fc42b9a0cccb335c26743d3a0ced057699822d4d71d0b0fb592e82e4d7) (ReplayFast.packedGroup 6 0x96918f48f782f2ef080105849f9dc19021ed10fdb874dc972e43e6bf3bd19dc169e080f04c7999dcb28e5ad0b33bd7644a7514677ba3b909dca4ee71c70eb093d1ca38d5277aca393d1c46fd427784e79471c98ee5947323b531de952e55c6ba3bc744c2b264a56b23bc273caa8e1d76bc3bc22dc2f1e175f0f3f8b4fc105e0b6b0fb5821cc3ce61fb3067587cacfaad57b7866c82e94ebae0bf12d9d9006c2b3a1d13215b87574124615230f498564c18ae1fb7052e82a4c2b7e0b090fff85fb42f6a5e910f35825ac2ad608730539879cc16d6150b0b5582eac10360a9d060682bb453520c8d042485e443e8542b7bbeb9b42ce8567e6928e3974dcd16d54b79b3c9a9aac96f0801285b85672f16f0b2b115a8fca2d16f65bb29dd979a4816d50b7841a830d42de940b78ace8257c131e163f1e7c90d2c2f6a571d0b7a920dc2e6a0b6b0bae821cc2d7a0aab0ad58303453515d37840082c242b3a1d132f348257c2c7e3cf90bda996ecae3a483705b585dac3ed608730539879cc155615ab0f3582c6c14d60af306068a6a4191a092105b087cd42a820af50b5e980dc3fba0acd0576833b4109217930494830cc3f994837a63385a52e06f16951606999aac06f1fff32dd82bd417fa09eb3cdd857aaefaf08010584827443ba215890f5b85cdc2f6a17ed05e6879ac12d60873053982dac2e364168baebd8b5cb0ae76d73f349bf9ce3ae56d6b4ebc5eacc9321faab8ebc258414c27fe704009dc2c2d026d0b3a159471aedaf66d72b6bd79a415ed66d7840082c24a5ae1ed104e8856243d6e4fe6a96bd9164ffd562d7854b822dc3cfe6356ae6bc2c243a266d570b36879b412da0a970f4b822dc156e178f0b4f85d7c2f7e1e7f045687634153a0b6b0fb5821cc3ce61fb3067587cacfaae082f05d293b9cc6af16f73fcc9f16afaaf363f38e390d2adaaf1d8d30ab5355e134e15a70ed387a6c2b360b9b0b63826ec2e4e248f20d48288ac2af159d0e899a15c3aba0b5d0ac98315c2cae1fb7063b8317c2afe08ad252bd495cdf220bf6a92bc5a5417e25857049796ea43e4a54710aaa828144c3a09af38ac85cfab0af5e690b9f5a15e10020b0935f382fc4155a4317364b9765c19020a810b6887b44106e1eb70e9b92e5c174a6096a5cbc5a5415ae1d61391882814832e1ed6aecbd725ccb2e0b670adb96a5cb28d6597840082c24fd2e1f01044082e242b2e09e70eb0959a2832f1f8d253d5fa5ef52e159d0e89825741726159f0517875848be57a97be2d96a5e975251c7254bc200412c20a610eb08203c3b9e1680ae4bc2e94fe2d6c978400830042e121f810bf082d242ece16e70f0b82c5c172e45172f7d5825efe2e16d12ff35fc5e10025b1705b38235c186e09370adb9471ce8b25946ad8bde45c10c27c5b058482e242c2e5568a18bc20042d2e0cb70fc782a7c3ebe087f396d9145ea38e7458bc8bd7f9c922e159f36855245ea22e16173f345445e822e1fa53a155045e1002685d28e39985c111e1d1f3a2c9cb6acc2f08010b4a9f16c12c20a613ff385a04bcd26985304a931d42daa175520c69c2b42a1e393d2cb68ab7412620b251418987ec10121d8f0b3882c3affcf5e6904af57f9e106e6fe7af34874da9fcf1ff104058282c10e61e73058d87dac82d16be7aef385b442ece0837065b90f9e3aae5d910e9b5779ee3ce17a52243823dc115a09770fb3827dc2eee51c724f3dc71c46fd71e7bc9383364edcd61e78bf082d9c2c2e16970fb393b9e8bd247a6bb73de39cf5ce342505ab51b9e2e7a1db4bd73cc89495ce2c25047352b9ea5ce15e10fbb54b9e479a169b0ecd8216c3d360b9b062d8749c134e0c670ee3896e2f1cf170930b394d9c132e09490f7b825a468ca666705cd82b6c2bb667670fc6824facecf0c01129b9559c19a26f6914f4856842ca153678b849f59c169255a6beb3c5c24162655a70f3282594bccd55678fdd831ec14f61e9b05cd87e6c2d8e172705d399382c2cf17090aa487524d74d5e678fbb825a468ca17d517629999e18f61da714f496c9c3c716a678b4a85ed42fda571d049f87e34c0ce087305b59319e731a2fbf055985c6c11360a730ab9876ac12d61feb04d59ac9ac0cf0aab0ad583034111a6fa786468550c3b220c23175e833428f4f587b14f49c29c3c716ba785ab8b114b0f60a3b0a9d8a7a43c721e9b062d85b1c2f4e5b26aad3c2c4ce54e08e724ac9a614c12a4c750b6a85d54831a70ad1c9e965b43c722add18da8544c18f615d305cd87d4c2e4e32110be15ca9e180217092c3d8a7a43c7270a70b088784412d217510f6d8576c3d360b9b0b638769cb64d70a78600911ecb64e09a70bd387a6c18b6169b0e9d854ec6b221d0930a385422b64f7d690ece5ac9e1612159d0fff85ed42fda0a9d0606887e453520c8d049485e443f9a1dbd0fa15e49e1002159d20e382184115a7c273213820d4186a0a350b1a82c5c126e091f0e8f87d7c15be15010b80823dc523209691d148ada43abd7c278bf082d9c2c2e16970fb3976443e2d6427a41387e943c2e0c37054f93d1a904f159d0e8990f1c2aba0a830b4182e5c2b6e159f043f828bc13ee71c70639825a414e6513b0ed585afcc78f17b514d450f1ea38e55c70b738235c111e1f8f3d685571ee38e1d770ae785b5c185e15e72ec885f3ae38f632904005471e2ce62fff2d955071e115a46c70b4b87e3c153e1f5f043f88dfc185d46c7b5639631af58f6a6b2d789cfaad58f08010b4a85674106a0c350a8b82c5c126e091f0e8f82b7c11ee1dcf148c85554a8e158c7840082c24818e1f0105c48565c9cd140c7aba387e943c2e0c3727a3c5ddcbb22171eaba3d2d1c172e15b70acf96d1e13ee5d910a9f52d1ec68e08d711bf85b5ac68f6d470ebb825dc46fd5d478f1d85422da8f55470b738223cf3a15547bdcd91364bb22237f0be75651e3d5a613ab4a3c7ffc2e0a1d050f175451e2e5a0bbeb0a3c2e84403141478ef095324b2927a470a898abdc122556478f1c858e48c8f0b192cf95e91e110e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd50f1a824d43a6a1d170b8b878dc2a6e168f0a8f82c7c11be0cdf0f6f8277c3fbe083f0ac085e0411ba16dd0ec685c14a8f64f5eb7afcc7d42e114f5faccf82f3c3a060ba53ecf98d7c165a17ad05af825a42bc25c4eb1afd7e7c2bc2155f173e9557c16be1f2d2e275557eccbe0a2306118290cd4be6f590f4d87b6c2fb60a3b0fdd8269c52f21d090f1c8544c3f0a1db0b32fc5c9c9c520b9b0bb89751ad4bf58d9052187e8cdeb21e9b0f5d87eec17f616070b238329c134e0a9904899986c10721ee304338566c177608d9057c91fec2fa95f9f8589823542daa359133f4874ec3e7609130a8987a6c18b61d270b338288c77ee0c22becfc33dcab3e42472ca387ab4fddd559f85969471cd33e600f21d55667e115a4eeeb4cfc7784d6526847044382a1c3d360b9b0e9d8dfb461814e9f8ece82c4cce3e09830ac18754c16a61d970bcb826dc3b6e0aff324f8540c3a06162f0ec69127c3ac25946b24fd627c893f69090fc6874fab13f79070be18749c114e1e9b062d85a6c3a760bdb2b8f821846ff260ceab8fded6c3a7d671f8bba9f3ba8e3f1e392d93858e2b63f25c50fd9831cc2ce6431f28e358c7e16e22c30a18fc21cc14e61e7305b582a2c3a161f1b1b3c85fb49c3e169d0b869b87a923f0a3104045c47e100215210bf8827342d020b410fa65b87eb03e0b08a70fc2c242d2a25c50f9287ecc18e616730439829cc3ce6080b05b5825ac3a161f1b1b3c85a7415da08490438820243c9a0bccac0fc2bb4463a6170a40fc2c149dcd701f840082a7443f2087104548202412424c98a7f7c2004124208010ace87484b79d7bef8e9083232b7df09e90f9c5afbe2e2a091ca5f7c31ac14d60873053985dacccb57defa39785a52bbdf1695050285a543a26176524a7827a4d29e1585050a824e42f260cd32c90587be11e21e40a0f7c7c6ca96d7eefba4c9803abddf16b50548824329ddf5d073a4c9c71aaddf42ef31d459bbee38e1fb30b39821cc3ce60b6b0e8587c6c5a7e6ca8a177c8364e9d17cef8ece82c4c2c9a6a6f0b1182c8c2e4609530aa98295c3cae0877053b85d3c10be17df04bf833fc115a796f043087634b6dd676f8e8182e94a9921e12adb7d471ce38e600f0a9785fdce20e1d0336688269c3b4e1e9b05cd85a6c3a7615db2d375e5beba0e152f0e8182e94160a1e130ec68269c3b4e59470f4d82e6c2fee169b0e9d8576c799a5a6fbdad87cfad4df594f047e8740c2ffa74e90b638271c3b8e1e9b05cd8316c3db61d270b9d8216cd75e1fa5050b8785c3fae0c37054f87e7c8f5e17050ec69651c2eee34cd2dd751ebe10c217052dd7ded6c2e3d6baf8ace8744cd15e1d5d05ae8788c2a460993062b8595c3f6e0c77062f855fc125e08ad30d7821842e0a7b5b0b9f586be3b1a17050b4a85cfcf6b634cd05fb87c94d3226d51162698abc2aaa0a05130e9c564135d62af858491d64df821fb30424821cc10160b2b050e828243bea1d4d054e5a2be2d2a7b2f0b3685a5c196e1f8f0faf821fc185e08ad22a79ab3c3caa472f8aaa9edeaf65f08010584938bc19020a810b6887b442ece08370f5b82b5c115a1d370b829e4bc10c27b5abc97c76342d2a37ed3dad8d3343aae72310502830143dae53cf04eb538be10020b093a1787c04110217e10bc482d9c2c2e159704f3822b42e0a4c2f04309ed6c3e2d4c2f8ec6959a2e85f6fcf05cb856dc2b3e08ad0b829ff3c2a7e7b5b1a66827dc3b1a76dabfe7c2184f6b6153eb7e7c5a54959e1ff90aaa829549b9e08ad286756f3e2a421e8d0fe6876f4745953cf8f2187e3413220823046882b0cac914dcf845690d3cad9e49cf22a785b9c11ae088f29a75273e1002159d3567875a416d24b4f04ec57b3e10e61e7305b58742cdcc156cf8ae78579c2dae080f2a679ab3e3b1a43baa567d233c3b9e15cf0af385b5c105e080f045685c14c99e54cf84309a33ac99f1d8d22f5875dc699a68cfbdad85f3a919f08ad20679433e3b1a7876b067c7634b28d40cf8b82820042b3a434f32a7875a416d216e7046b8223ca69e1ed925a7c5e2cf376084aa9a7c2184c69f7b5b04c750d3e162e09370e8f9d53c10c271babaa7ded6c12bd554fb2dd82bd2ca9f5d0722a7dc71cf29f1d8d28e35653e2e0a514eb4a7c9f142d29494f8b4a8749487e1514fae6b82cb4d71e166d0b4b832dc3f1e0a9f0faf821fc2afe644f0bd682afc3b1a09693533821842bc2530f06175713e2f6a17ed2b8e9819c47c24836b227c7bdc3b1a4316bc27c5c241626169b0ecd87a6c17361d7b0b0385cec12f60c670bea87454162a17150e9c8232491a61f52b5c7c7634a71d4b8fa4d49df24112d538f8b8482c4cc61e1fa50f32825942c2e0917041b828dc111e1d1f0b4f8567c18be51c72b479c71c98ee600f224387ddce51e17ad064f55a3eb28e1f770bd285eb4193e530f0ae79ca3e2d2a15e104b485f542c0e09070f4d82e6c2d3616c7063d9bda44df269db14f4878e4175e1f2f04b78dc3c100a17650af7830542c4a70371b3c82c6c1936087305b982dac2e164836a987dd83c2d29630f860085c242d2a400f0b6882f442fa20b67046b830dc126e0ab70adb831dca38e7c0f2ca382d5c2f4a17ad0f9b9183cec1f0cd9281885554f58d460fa964828ec3c761e9b05cd85b1c3f4e1727332182cdaf81f0861300782d5c2f5a09690f9b85ed42fda571d241b82dac10e660670fc682cdac01f745904005003e18021709347b85f842c221e11048885d9c2dce1e17058b87a5c172e165704c082924f16e51c7327b8579c174a4ef704309e7dcd92e08e6bcfbc5eb412d20c970bda85fb4ae3a483705b5821cc112e1f8d303353bdeb28e08e70bd6825a42bc2175104ed8576c2b360b9b058385e1c118e0c7b0f1c90484a77640b70fc691c1ac9ef0cd938e39651cda8e08e6b47bc5674af6e677735bb879743d6e0a2f27bb87584b68d4f778a9f9651cbb2209f6b3bbc315c13ce64590eb09f09ad6ef78773cbb858dc123e0bdf0ee79e2dcc96e08610eb0823dc2f4a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9421d21087e342e7da42198f4a40842e6e089f0b5f832fc3b1e3e2904858742c10e61e733c5b85e2d73819021d010b80863f1a1d36d010c2c243a2687c173e0b3f047c521e6d04b685e3d1f81cfc18fc685c7b1f830c9d05b59428410e61fb338e379f063a261d9305c98f8a30f83159d0e898242c2a161d0b0439829cc3ce6178b0595876ac2ce616eb7ee0b3a041506168331e37f706d112667704c7777062fc217670b738785c162e1e9705cb8595c7c5295c184858742c10e61e730bc582cad738316730b75b3a033383e1c17f60aa70618020c415ac0627063a2e61e704f36c7063faa0b17240f8773bc3830c010b2085b5c684a6ba6ff60f7b04a8f6481eef60c7e342f9d9ec18fc68563bdd8316950b2a8f8a599821d0b5b60cd40ce38dd6c18600876743d9a164d4d40a31042ad208e9067485ba415ce1ee70fab8323c3d1e084f0f2787d3c19ba1edd0456bd3058e82acc138e399bbc8e121672d660d741d9983169504aa98a23e983170905898303c10721fbb043d831ec14f61e9b0acd82e6c3f361d3b049387e9c154e15db048385c9c174e35910a898244c7aea0c6304718574c3da617d50be185b0c3df21f1504648f0942e12627b0be485d438e8316950e92878943a1e60870b8766d062d2a1577043482ab5ba0215030ed6aa90410720c0f0f92821353a820a050b07927ec2b1d9d41aefd821844b8a1fb30639859cc12e651c70439829cc3ce615730f15831ac16d60a8b05e58742c3e3616cb04358d9e455f2158f24fd8583dfc8209a7161bb9903fc830b090a898244c11460a631b129eb84109249f10fd882314929e1f04f320c769c174e0b9b0fcd8576c2e4e168705689041c1445aa41858987eec10f60c7b053d87a6c2b360b9b0fcd87e9c154e172705d38544c7aea0c630f698213414458c418b4a99b7c175208690b2a825550f0209f7047382fdc11ee09770bbb85bdc19ee1d570fb38f8a412161d0b0439879cc2f160b2b0b3985badcf028f810596b3a043aee4959057b63e06d10e08ad6740875dca5ce55a6f3c0c740c115ace810ebb61e06180217ad4ac0831042fc217670b738785c162e1e9705cb8595c7c52090b0e85821cc3ce6178b0595859cc2dd68d810e81aba042bcd8d818456b3a056b0315e716129ca9b2b030c010eceb1a043faa1e35049a874d43a2e1e370b4787b7c3fbe15810bc0823742dba928104858742c10e61e730bc582cac2ce616eb7b40aba06115ace81b8e387634d341f68185e7888943a06155f173e87e34aabdc681b87d997a4e9d21dc73e749db7b35030c010b4a829042c8266df043482d5c2f5a4006c940c547c11be3e28d140c59cce38e73f0c140dc71cab51fc81911a9c71b7903160537b477206edfe1d9cce40c7ffdaa021df70556b92043ff294810eb09a51b290359fb34a3792063ffea701051282e943d4a15a50f178287c19de09315a8082c244aee1e610fd9859cc10e61e730b798202c3e16154b0f65878ac3a161e4b0f8d820246cf21fb12ef7821242e2271fad380c76743ffead010f17a4c0411fa0c030481bd40417ba600f28e385634b2920b3ec980f74043ffefd010bc682cfb06030b410b407f4063ffe4147059f774063b1a9d01a8e3bb406c01e5946d680c5a543e4a1d615a807d4063b1a45eada80c7634bde5d5018bd29877c12d216950fff822b4a7fe09bf3bff9bffc2b2a1f95052a9953c3c5e1fff6400bf8042a1278bf281fad804143dfe01851d824ec2a761e9b0fcd8316c2d8e0a7b0bd391c7b6c0308010b4a87ffc3a1215090fe882ec4f17e64bf0f4d85a6c10761f7b0f5387e9c857e3cf704898dd344e9a319106778298c1146471f043d8566c3fb60b7b0ec69471c83de1e7304c582e2c2b9617cb305f85614198a08050f7487e643d5e2dc52bff720063b3a1fff047e8300c12060bdd0b638271c3b8e1e9b05cd8316cc9fd6fffb5bf823f4cdfd77ff843096ffaafff17090ed887f242f920c78adffc7ffcba0e15e10f175cffe8dce1d9ca9ffc7ffcc3fe086136ff9741c3c5d6dff8ece8f3342d361d9b042d87a6c17360c5b04d38319c3b8e76ff1418587fe3b3a1fff289d9db7cca9e1e2f3b7fc300c12060bdcb37fd953c3b3a1fff0f178300c120608ad05ee85b1c138e1dc73b6f87a6c17360c5b04df993fe1476173b042d85424ebf60bb1050f876342b3a78b720f7879cc2ad616eb0bda9edfc15ea0b6338b05edfe2fda17b50fe65adfe2d2a1fff289d826fc2e5a4e7f051d824ec2a764e070f4d87e6c18b60cef0b6387e9c14f617a730fd8287c2c4a703f3ca79c71cfbde77faa73fc7ffc3a1215090fe882ec43b1a51c720f7879cc3ee6098b05c582b2c2b9617cb0b75951fcf17e587eaa3fc7ffcd0fe1e9b325f961fecf7e1e2eb43fc7ffc2d36083b0f3d87dec100e1ea70fd39f77c143e5bbf3ddf878bacf7f71c7249d9eb1af77f71c72efd56efe100216950ace87ffc19b242bf04898dd34bc0e319113a68298c11460cef0b12982fc14f20c15371f9b77c3a720cc50f5785a643f3208590b1c85a042eba087b065a830642b3615850b6082dec16ca1511043c50afe18020ba72cb687e6c10420a7b285f87902c97f1fbb04d391c7af17f0c010b638a8643d360ba1302c542fe17421638b05fc30042e120b130fff829bcded2087b063d8566c17360aa704839e4fc3c821df104a08a2d43e2a0aa905b28574c403a1585063182ce42fba0a18bc9fc30043c4209a105d085fe4102a0895066282f8c157a0c58b71fc2004180216950ace8767414f20c15066285a6410b21f990b1c85d742d020c7b0bee825043a820b9b05ee8790460aa09070fb1875c416ca3a70b81fd1c7c3c5d503fbbef828ec2a761e9b062d87e9c2f4e61fabbefc76742a127ddf0f4d87eec134e09131ba685b8c2b8a0bdd0f9e828e2fbbf169b0e9d9d7eadbbf169504898dd3414c608a30462833143e0a08590fcc85d94a4523054b0efc7634bdbe08ad219d57b7e115a51c738e39a51aedbf16c71d4289b42cdbf0c010ece85ecc9d3e) (ReplayFast.packedGroup 6 0x1fff6e2882e7c2e0ae0510b8f771463ffe8c5104ff85c15c0a2173ec628c7ffd48a20a7f0b82b81443c7de45184909efbb48a31fff6c2887dfc2e0ae0510a9f761462d2ac5110b828f4058d0288910f59b81443a6e1f1777c87814618021f8d0568b504599c20a9130f7854233f231dfd0b6c7be462d2aa9910bd487ea43b2a16551f148242c2a161d0b0b85821cc14e61e7305b9877cc18d6161b0ff982f2c3f5616eb064d8abe54721e39199d6a4583472308010ace85ab54b22959105b487da416021e710ba282c3c19e23a757d48854232b23159d6af08744b4b2308010ace820d4186a15010b808fd243e3a6dbad4c8c20042b3a9e914d48820d4186a16ad7f488773c3bfa1d8d2aa77fa47e9c26b490ac68a4633d2316ad6c70bda44101e6b493b857da462d2a08a50efe8284c2d46150f5970a0b85f5230a3b0f4d874ecc69d9a918b4ab2a44114ae8e0e548c5a55192217250a92af2442d9eb2e14170828ec3d361d3b34676f246d692c8910f1c858e42cde0cf17bb0632462d5ab8910be787e356ec2cce1047e876359ec2b2e10b676e247e9c26b490fc6a038416dec891c1708923b1123c0910b3ba42451882e090c848d5bbdc1230c3f0667a7c438123169554b08255c2caa095543c067c462d2a8f115a8885955aa218f11f388a31043a5ef4e10fc6822fbce231d9d0589a7d8512c22ef52b77828ec2c761d2f0f4d8566c547a6b492c8c8ec95790208db0edd8201c3c8e1ea705ad8589c3c721639358ca8d84989a77192f8c6d4472a22d51184569953b2a23169504aabbf847c51c5118b4a87ffc3f2e0bb70aa78577d74221ff90eea9a51c120a1eaf7f08877fd86c216551f148d9054501fe118b4a822942d5aa2814ae0879cc7c527086c708c5a542b3a1d1305518328c2eba17933e9482d0c3c2a2896dd08c7ffd5422d8115c08877fb542316950fff878bd70221dff30c4b204586c20cef0b2a825547c52090b0e85821cc3ce6178b0b3985bad0501f4118f6d8a564d00dd4118b4d8e9d43d3608f10bb887b6c1476bd60dc08c76355fc1d811b0c4b7204a275e8118fd38ea144061c8118b4a87ffd65c20a3b0f4d87e9cc3123cf761b0b72042caa09551f14878bddfc308ad4ae06bf862d2a1eb30b56b0b842d2a1fff71f094eecc192bbe1067785c959ec1bbe1d970a0b841476163b667087a6c2b3615fb0f238331c2cb695e0f1f0c5a542b3a1d130b2a8f8a412161d0b0b85821cc3ce60b730b0d85bac1936d5e1b064902eb2bc30c010b4a87ffdb1c253bb30649d26493ce1e2f34edadb842a4a0a1f0678a87843fb215591bd1a5b8343c30c010ece854743a320b190f2082f742aea48fb053e854b4162a6beedb70c284dd5c20c12cb70c30043b3a15591b1b859f43c820bdd0f5a82a442c41eae1b283aab8615460ca305b5821ccfa51b2e18e84854243e620cb104789541b85c31fff059f60b862d363a750f4d823c42ee20a3b16188742399c30a3b2668878ebe9c31d9d0ed288bd4edbe5c6135a49d52457ba0c2315f4858e3b1c3161b3cdd8246bd1c316ad5470c77f506c1c8e1ae5d8e04c4d8216c70ee387a6c18b61edb042d9a7eb01c316ad0ec694eecc192cf60cfb0cbbd46d0a68073dad73d862d4626431cc67dd8674ea370edbb0cb87cfef62a4ecbb0c5a550ec216cf0b92874bb0ec316950452874943ddddb61b36f87bfb36c3175d75b0c750c2f25ab6184b482134ab7651471cba9db7c4d822d84f1b0d9b7c2aada36184b49f86386c3164d4e4060d86997671c735676f5861802170904b48742415a20bc10be49eca3eac366df0bff6d5862d2a1e550aaaae583cac316eb58b0695862b3a1d130ab18798c602db9618b4a82e5418aafc813dbd6a5863ffec1610fcb625862b5a368537af6c586123626cf0609645862b3a16eb279d912a382c366df04ab60586e5f60c12ff30c5a542fc68d210456ba1856cc20ae70fb3821a4cdbdb6618b4aac984cdbe08690b2a8255413ee08e705ab82fdc11ee09770bbb85bdc19ee1d5748906c986180216950ece855a411d20ce9057487b9c3eae0cd7064787a3c109e1e4f0fa7833742aeed861043482e3c2b1ea861041c8303cb63e5dfaec30c7b342c9a9b40f430c2fc500c1a861863d829ec17361f9b22fdb41861626172706338308c561e0a22c030c5935bf41ffa1bd63adb0483dddfa18b4aa8285a54266df05d485ea43f521d550b2a825555b42e1c158e0aa7051382a9a17750a768411be0b5f4940888942a160b0b0539855cc3b5609ab060687635fb4317ed0bda9be9c53519da1ab309207c2f9dada1858483365bb82b9a10b6882d9c11ae0c37049b82adc2b6e0c7748d06e687534289a10e8b959843e2da9a18f1b959843a6d89a1e8d08547cacc2171ee8d0e7a85c34191a1cae082123c343eea17f5087f7cacc2173eff50f6a859d421fd51ef067a862d1efdc0f750c7b7cacc2153ee750c2c243a2695c149408f8a49bf61e6d04b687634195e0c9d1698a8a03b54308613444a2a843faa1edf5a1062a86b8c234cd18d48308ba5430c010ece855a411d20ce9057387b9c3eae0cd7064787a3c109e1e4f0fa797e7d2942eec132a7652862e120c0f1e12820e4c4f61fbb063d829ec3d360b9b0fcd874ec2bb6093b066882b442a1217c918506828618021d9d0f66a6a05188215690474833a415ce1ee70fab8323c3d1e084f0f2787d3cbf3e17090ec6bb4852642eec10607820e418f6627b193c82e6c2f9215db056864c86a38e158f24f38303c10720c7b193c82e6c2bb62978f690c2184784aeec111bf634862b1ab621045685a553d8266df04348595412aa09f7047382d5c17ee08f704bb85ddc2dee0cf70eab87d9d224368871f148242c3a1608730f3985e2c165616730b75b3a043aee52e70b269569b6c430bf16b6085a553d8266df0eaa8595412aa99c1066cbf0842da20b67046b830dc126e0ab70adb87cdc7c521f2d0e85adb04ad11fc218456b7705a84294210fea878dc2d1e1edf0fefad0872b829280ea10c7e343e2d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb509aca3857dbaa1317090b4a82c4d1fe21f490f32825942aca088f0e8f8567c18be0c534fe887acc3e3ed109d084821842d5a86f0d084c32b43f1ac6090b4d8216c3d360c5b0fdd8771cd692dab10b4a828942e4a152504b7a4d442bddc6098bbaabbc43eee1da54604825a46b5adab1060085a542e4a152504b7857bcd3b6449b063d82e6c2bb60cd1056882a443c8215a104d08771318130c0135a48780c2d8e09c70f4d82e6c3db60a3b0f5d87eec2c0e1d0705c387d1c2b0e0969066882b442faa0a0d04c882a443b861e410ad0826843fb21609054c85ac43b6a3b02c7f8c5c242d2a0b1348b8875b416da176d0fb687e3c3ebe087f0abf8594dc3a21eb30656b3bc416066b49049f85b1c3b8e1e9b062d87b6c14761fbb0e8382e1c10b6aef10f7b87694799a1f8d0600be7c412d20ad10fe0aebc5cc61f9f18b4a87834121a0b830f2185444155edab1052a85e542a4a1fef060082a443c8215590fec87ba42d72398d17b88752b5de3f6f10b4a73bc62d2ad6f17b78c32942eeae1b0eb78c7bdc3b4a17757678821850de353bb3064a1ac375e30801060094eece93265bb3064a1ac412d25eef0668879043c4209a10b4085424168215ad057a85ed4157decf18b2696cac7e52bd71055f824fdb56216950b92854942ede1fef49a88fcb419e21fbb043d831ec3d36159b05cd85a6c3cb61e470493827ec160e17870b9387e3410020c0153b882ed5cee20b350f9a824342d021e212fb879dc6e7760af4d3b8c30043b3a1d2d0af182f7410860b190511878343f861ed50f5a9cffc188a1e410f6287e8418a216c2c1b8c5eacbd9e1faadeb8c5a5483de666b049f879cc16d616eb048d821ccc1920aab058da5f44181a17250a9285dbc3fde1f8d04b4a4d4418f60b9b0aed833443b227fa8c8b8e85c582e1e1718430892e342e3c5b104af705c74ce20b2d6f38832b553a1de71865699b7dace2f67119028769556c1f671db5887ab58561d6718f56890932ce3e4510400799c78b62173ed338c5dd58b62173f0b4aa86c5cb620bf10ed28578412d2b2710f59b474364e3d1d1060085a542fc6098f29ddb6384c192dab10b928549416de17ef5268a1f443d9a99d106788e63416d60873058d82a6d9f626b490b638271c3b8e1e9b05cd8316c3ab61edb051d85cec18ce085b0b048f40419621f3179d8879042b223fc10ba873ec618023f2d48a8a5945fba20a63041687eec2c121fe30f4d832c43e628e110b4d9cc1c3c820c5104377cec63c321ee5766887f64f09e1fbb063d829ec43021e9b05cd87e6c77021d3b0b638576c12763fc135a496f142ea1e5b184c7a740415edc5b1aff9979a419aa1ed50aea82f547a022ded06338599c17360c5b0ecd87cecf115e1b1e0d8bb4034363fcb10a9f706c63f6616730eb9821cc3ce60b7305b58586c3e361eeb3064b4ac36d638fd1336f82ffc539a1ff73f779c76b0d6353bb3a4c996ecaf75dab1a9ddb6384731a60c905b58284c18260873515874ac702c20a12c958c586cafa2091ad158c2a8db9a1c2b18f96a6744177dfcb18b4a856743a261e5d0aae8320c150616830f4185e7553a217e30f5985ab5de620a2f058287e34bfe65e69066a87b542baa0bd51e808b7b4ab760c670b33827dce3b60b9b062d821843b369f318f9d9ed6bde631695066c822943bfa17050fc6b30c4ace20bf104b4956ed8c629b31170f8d3356ec19b318eceb14c415aa16a504d28207c3edec33138e3b1745ea625f08e198c76743f660c730439829cc2a961f4b2c90968042d5ef53186378790c13223c1d7298d412419866a7ae298d71841612913138e387ecc2ce608730f3982dac3a16f1318f4e8267415da3c04c898c76756c621e4304119b08418fa1f351d76877d4cbe20cab0fb782dcc17d24a30db18c5abcbe120a851359798c63b3a1e3d0eda718c62d2a1d9d058982814180a16af06379065c3c86099128248330c15863aed049e831e584630ad505f29f7c3f8630b8d5e18d46ec85f6c8e0ce18c77f4e38e4f8137e0730c787a209f6c618c30043b3a0b13336f823a419d216e905478313c129e08cf0b878743c181e0b050e81820e43f76087b0f4d8566c2bf61fa704fdb7f443ea617152bf477f462bca5908cfe8d9b7c3cbdefd1b36f859db5fa31fff66e873f46cdbe0c3ec7e8c7ffc2ad2154f336f8333b2fa31d1305098304c194661bac3e8c5475a1a26b490b638271c3b8e1e9b05cd8316c147615470b9d8216c18da35913afd70f462eea1d613e2d7f7461476093b0f4d87e6c2d8e0a7b4b2873746191e0b9f336f8597b6ba30c010fff82105c6c20856d2e8d9b7c16fdc5d18f4c968042bb23fad0ba576746cdbe0bfecce8c57843b4ac650d4e8d9b7c2dfdc9d185ea9862418ce4899740874746cdbe08bec8e8c59351881e1d1b36f85dfb43a366df0582874bb03a30c010ece87ffc11d20ce9057487b9c151e094f0ea78233c19ba0b8f05679b41c181e0ba56c307eb461802169b0fe38790416b21f7cd568c3004110e0a870f4387a6c17360c5b0b4d874ec2bb6167b1bf68dab379a33bad0e897734619467d28ce68fa9443a25ecd18b2c8990359a3096904269898319a308f30579821cc3ce6090b1f149a9ab49a316b16c689ad25a1a215ad5ea8763462e120b130b638271d6aa21e9b05cd8218c6559d0d1860085c242a3a3f2d4b288ec943f76087b063d829ec3d36159b05cd87e6c2d361d3b067d87e9c13f609070ba39d3ec6b2275fb063685ac42c120b710fb8823243c8209e50e8c9bbeb26a30c010b1c878e5eaa215590e8c8a0037aa34a077aa887eec14f61e9b0fcd824ecfbbdf551ab23876736aa30c010b8485b1c138e1dc70f4d82e6c18b60a3b0f7d85cec10b6160905b887dc411921e410e8c8beb322a30c010b848fcb4764a16090f98832c52ca21fbb0f4d85a6c3a761e41046485564162a3362cb28c767453d246470f1c7194645ea2bb54928825a5e822e81151287a9463a16170b0f3982dcc8952e561064db8e4324a309c717ac9db7b44a3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98e98fc6a51a3d1d31d9d0fff877742c460a570ba785f7c19fe15ff4894bd58381d31695051283294114a17250a9285fdc2a5e16ef0f0fb84a5bcd208fd72b4825a599c20801060087634cb7653bb25f79d264d3ae43bb1cc682dac2ed60873053982aac2b560bf30606a032455f21dbf6c54833c44a3a16090fda832c583521e410f9a8d713cad317090b4d8266c3b361e9b0acd82e6c14761efb0b03877ec2e76359160b490b242eaa0b151de0978a382d30cd50f6a82f142fb20c44ef34e19a538d2da690b4d8266c19aa1ed50f4d8566c3df61dfb052298c7c2f8986698aac87dc4b10e29e8ed34e71a42d36099b0ecd87a6c2b360b9b051d87bec2c0e1dfb0b9d8d64485921755058a8b0c4bc519c6986008cee43c82087b0658874642b3609fb0b22651a6100216950acea66a43ad20b690b738235c2d1e1f8f7834822959d52080ef834fdea410c2c5b10407877f413b2178b04258312c10e61e730ab982c6c3ed6151b0ec6b4ac3ef53c5a97cd485a543a260b1362d8a6ca412d2080f1e8087635b1c2cf611cc68284c2a1e0b6b0fb58328c134a08730f3982c6c109641bb0bc985b64161e08330602828143ea61e0f0507857943a2a784f16f69b6a38b5308fd0ec6b2d23f353c5b12ef994ea4101d99a98400856751d521fd5041a830d4162e093750d487635c2e1a1a9cf54a06a383533f29057a606a63b1a65bb057a823f57f119ea98b4a822943b9ecea98ec6a3fc31d5308010b4a856743a2688a90bba87635ba02d8e132dda1bc4a7764bef3a4c9a75cc192dab11cc685c9416d6176b0439829cc155615ab058d82fcc181a80c9157cb62a47a3a1fb5057a87cd42d029671049083074151a17930ede8328c3fc5d8a9840085cd4154627c30aa08333311531695489482894132a17950652822942a4aaf2977948265c2d6e1d8d6a847bca63b1aa128d794c579c2dae3ffd0617825a4ab764119047e87634877608616b647eca7a3120a12dd94c771c4002d328cd94c319c67221fa70b3387a6c18b61edb4f9874ca62d8e09c70f4d82e6c3db6173b3dad7f4a613224a29293d774a617e2c3d0ce94d9b7c3ceded298600876743c7216390bd085df417ba0b751847890b43e0dc5298fdd831ec3d360b9b0aedb24a332531d9d0eeebd5835253c5b1045f724a62d361d3b18c77c4a64fd21d9cd894c58bc2bc215f6c894c7635b561e1298ec6a1623425385894714704a616d61f6b0439879cc19d60b1b048da45844d9ebcd0c714c30042e129a290b08878442f2e69077d14a18a6fd124b8efd14c5a542bce08a54dc4668a63b3a0b136ce48260c2b061d830edb8214d5852aef10afb688a6565a1d27045387a6c18b6169b0e9d82f6cf6b5ac298b2696cac7e5279076670825a5d052bdc90aea8208c3a4e08a70f4d8316c17b640f0f414f80a42c5e1da531308b4b411fa0823066ab00a3c05316950452aa383805316956d588e6350de217250a9282dac11de0c1f043982aac2b560c0d406487afd65c20cf10b04832c43e62f3c90f4d8741c170e1f4773188ec0be7930c010b4d874ec2bf61e410aac8ff04104a082d39836f7262d2a8dc9047785c9559a208fd67b0637262d2aacd1047e82c0c2c5e08a56ba487afd99c2096905d6acb83b3930c010b8485a551e920a2504ca85e54194a08a50b9285495de92d6c905e885f442dae1dd70beb82c14c5920a3b7ee887a6c2d8e6b48eb64da51c1002f7894bb087b3d871208fd2d958fca599c209692add8b84d0de2398d05b585dac10e60a730bf982aac2b56088b0606a03243f9e0cf10b0487f4419621f314c6487a6c3db60cd10568876442a2260f1171a8548412e198c9860085c241626169b0e9d82aec3c8208c91fe082c549e922b511bf060326100217ed0bdaa59c506020af4f7a4c2d5c4cda0b0547f863d262e0afa49047eb6d23ae9341ef3335879cc16d6091b043982c6d2fa1bb4984c8b94c3b69392b105098304d55c2398ce5a4c30043b3a8b897d24855a411d20ce90b7487b9c3eae0cd7054787a3c109e0c4f05c08563d6a921f8d6aa46d526ca9e0c0eeaa4c5a5416260c390fdd831ec3d360b9b046d874ec2bf61fa70aed85c9c7a020a230611b41843c860a430b0787d4c10660ac30b998243c100a37ed066888e842ca20c250f1485c3c560a0c1505aa8ca9cacb61e2afd24ea9243faa1e370b478237db561aa49860085c25f89216110f0882d242e9208970fc6926a4fd12324efe24c30042e12d0490b6882f442fa215490ea48235c126e0ab74dc485b5d5de20b570ed282cdd70931f8d2964828ec3c761e9b05cd85b1c3f4e17271ffa741277f12083704478747c2d3e9b897fc4f54242b9dbf89dbc4859b4196e1f8f0fafbde2537120c2efbc4c33651fe1b789f5c4bee250f12c78961c48263b8f13c3895dc461e2619b2ab88fdc4f0e2412bdbb898e9b85f3d3713c1b124f37ae2787121e3ed5c4e45c5f3121d36c5c4c5f8416ce0ae70b0b8745c2d2e1f1761c4c7e356ec20cd50f6a8575417aa3d0116f68319c2cce0b9b062db56263b361f3b18c77962617061e4311eb8779b0b13086157447e6263ffe16d1041b832dc136e0bb7043bb16c313134f2b383488c252311d189de6893ceb2313159d059582dac2c36099d050982a8c2a9a175d0fda82bd35d131d130fffaea242c4609930ac98315c2cae0c77057f827fc160ad508dd44ff224112e1f1f059b85784d28e1f3f0b8f87c5c3bc21fff0f1fad4251fe259470efb7f227b9120cad6444772262e120b130fff87d243f4a1e6504b2855942c2e0917051b8223c3a3e169f0acf8767c2f3e0a5f062982c15a211c8898fffa02242fc20b670b4b8765c3f2e0a576044c2c158b6180898fffb3c242a9e0b9f0aef829fc3efe86f0e784c2c15da12cb0928ccb4c242f1e17bf169f82dac3ed608730f3987ecc19d61f2b306495eeb96131e17061b82a7c10bec5b0e984d466506120b970adb833fdaa118309de8485b9d0de1bd09c3788235c2e9ed508f684c220c2c9e099f0b6f87efd0de1) (ReplayFast.packedGroup 6 0x95c14bdc82cdc3e7e0af7045f830342f9e55bb1d12971843a0651190611858fc2a8663c6cbdcc30042e12abb905e885f4414ee1e7705ab8d2942f4ab848d5dcc76741626a3b9059185c8c2ffe152f0bd999dbb4773c5b10ebb874bc744a55bb208c823f4e9d2434b0430aeca31b73158d7010b1f643f1a1f1f049f8557c3a7e91b8c2dcd8f1c2fda17b5064e8323443f20c330ba18750cf6fe1f910a908fae323731f8d059bb5084161208494ae087cfc3e2e0b0904248242c2a161d0b0585821cc14e61e730ab982dac2be61dab04b587fac13560c0d057b822fc2f9e3a250bd98740c2bc2513b1e7c858fc193a17b531e3887e4191a17430ea187e449fde3eb8c65cc56743ffe095d0aae8220c2b2e0b970f5b856dc3c9e159f043f87dfc19fe16ff04fbb9f042e0a17b304858742c10e61e730bc582cac2ce625d3579c828bc3a06eea0d79cc7634e38eeea1047eadce652de15d8eb9cc56743ffe17e37a9c825742aba08830acb82e5c3d6e15b70f278567c3dbe087f0fbf833fdcf8217050a9f8242c3a16c5b10439879cc145e178b0595859cc3b1a9c30fa9cc2c243ffe85390fcb82edc2a9e15df549c614e6161281390ab482b9c3eae1e8f549cc212412161d0b0b85821cc3ce60b730b0d85bac19369590c09cef3643b1a0801058485675e472bc390eb482da419ce16e7046b8223c2d1e1f8f0b2785d3c109217050485821cc2f16098f62d8a7e44101df239840085674106a0c350a8b854042e02788910648242b78730b090ece82c4dc07209dd0ea982d4c3b2e17970edb9e41c1092090b0e8585c2d39a208730f3982dcd6252161b0b758326df9b21d3f047e87e354451e039860082c242e1287d9062085f842c221e1105a485d243cae08e734838212539a215e71612a18a58fb31f8d044b61f6777b21d1771f06ef6610020b090b82b8f843fc2081106088284416ce16170b4b8295c3ece82d904f3b04a43e2e1f8d5e18959c4b3e255bb0efea9b64b8c22e13208cb076414260c130b51a8ac42fce087346ac8552c2e361f1b72c4829cc3ce608230ed5a45842a864058e0ecc56743b3a161b0f0d821cc14e615ab06758752dcb1208230aa1831f46e424d691d7669b663b3a0ad50b5282694102e17e70b51912a43ce60b4b046596fbdcb122ec10ef382f9c783abb4920cb60b678b621f16fe6cfeca42b39bcd9840082c2419020a810b6887b443ba209890bb3820dc3c6e0cb704db821dc3aae17050ec6874dc3f1ac5b12cf8b3384ab760ad76094877f5ceb277a97bacaaba414260ccd0b0d8546c2e6a08730ab9833ac11562bbefbacc5a8c2bae09a51709a3563ceb308614d94a6d64142695590b51826942bad9b598b0d8786c10e60a730555833ac16360a6b0606a0d642d468d590aeb60d662b3a1d1306668233411ea17350676a6d846e918d598e898228c194686590bc9655662b3a1d1305098304c11460aa3065185a8d4ac215d70b9ba19642f26171b0f8d8226c14e61e730ab9876ad22c209ab0fda8758c3b7a0c0d05eb8dc8419e21d910b048334419621f310f6d87a6d319186598589820cc183a1f53064e8290c2bca5c18e52cc20043ffe8c59064082a042ece1f570f1b87adc176e1fb777e8876343a6edae9562cc2b5c160af988c62cc2c243ffee8e9442c8315c3e9e09ff6ce88a1742c36091b0439879cc12161f6b0ec6bc4c310b31fff77cc855a419ce088f05278593c2a9e8fd10bf18263cc8f617054a347be663ffea3e95ae8a4fa54c3217b70ea785e7c2bbe1ddf0b3f87dfc11fe1dff554c85634a38e3f29754c877dc2f4abd9971ccbfe84137de3998bd6a720417aa61891566ba0437b331fff0f17a1664137e666b20f782dac3ce608730b7582aad7332a5998ace9eeec869585998bd6b27453901b999b335907bc16d61e730439859ac2ad6090b0555856ac1636e199840082c242b3a1d13060685fb42f6a80c906468dda52ce20cf50b5e85a04c06e15410fee82b3415da0ced042485e4c12520c333dbf7aa66c01e6c18d54cf0b85e532654f34a37ca662eea1fff6e80877dc2f4a0969170998625390217ad04dfb9c6410c2c5290fffad265e933654f0f176d2661802159d0ece83364b292dc810b1c85fb43b1a65bb0bda9471cccd68cd105b5821cc155615ab060683235019237694b388764419ea16bd05b083344c06e09410f6d85f743d360bdd0b4d8aee3ce33159d0bf687634cb7643bb0bda85bd4ccd6571d33d0820f416d6175d043985af4155615ab16fa68c663bc2aad125bcb14a4a9921e390b1ca9464c3121fa706338599c3d360b9b062d87b6dab11a519860085c243b3a9c810ed6bb4a42fea0ab5051082f742afa0b5905bebeb443c821e130f4d8766c3db61ebb0b0382e6c52f2173b04648dfb486520cd104c887aa4153217850bea6986618021d9d63f4823a419d20cd7054787a3c189e1e4f04a783374159e6d070ac787e3504320cd95aa4608662d2a0b13060782c143a060ba57f30820e43f76087b063d829ec3d36159b05cd87e6c3a761fa705538241c2e4ed06105d38308c14461e130f218290c18c6160f0fa982a141586173346188243c100a0c150bbab74042aee1d8d0bd68d644171e17d505b29c0db8fd3a9d16db099b7d9fa29fd14e94b8744147e654f50e8aa4a43a5db3e9d0e8b54243a5d93e98573aa583c7d3158f68e868fa62b3a1fff0bf1a7ba412ba08830acb82e5c2b6e1e4f0acf87b7c10fe1f7f0a9f85c15f8621d8d50d8617a63b3a0b1304ee8754c3a7e1f8d47146a7a63ffe0917051b82a3c163e1d9f7fc485e7bc3d30c01062085e5d11520896ff74f13a51152a4e90be767ba610021fff4974822042fc20b6705738585c3a2e16970ecb87e5c3b1a1f177574b6ba782521dfd44c47aba7811209e6d574c31ac14d608730539833ac3c3650a8c974c20042b3a1fff4894820d4186a1e8f0e8f85b7c2bbef4e90ac685c15c9d1f4e9f0b8b06a58b521dfd18ac793a728d2095ed274fe3a5ef11c4e9858fa63a42abdf8e98b8485524166e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3679342eb0d841636171b064d821cc14e60b73063582dac1516170b4792bb4043bee17ad241b826fb1e4b1fff0ed6821b4137e1df77392dda64e03e0b1d388f9247ccc11bb258fffb6d8411fd9b2585848744c3ffedfc50fd2821942cca0a170f0b87f5c186e1f0f06478247c2a3e0a9f0f4f8267c173e1f9f042f82a241926f0250bf185c143b1a80250b4a8273c114acfc10b8f85a543b3a0b135e18877f54c4a0955050283015ba52172f0ed785ddc13221e4304b4956ec832e5049063e82b0c75da5649049eb08c46839a625cd1287ecc10e616f30aa5877ad38499a25b8e3af09410e60ceb21a5822ac1956157305b98546c14960a130aec82a8ce4e1bc258bc582cad6e719c258ace87ffc3f661d7326d0821cc16e615610b4585e2c2c361eeb05888284c18260aa30bae85e0c3f7a0ab9138d85b63e04b169557e88597c10d217b30bbb85c15ff898025e2d885c7bff8bcfc1643c85c7bbf8b0b090e8987ffd338a166d0f36825b42ada0a970f4b822dc156e178f042785a7c2ebe08df0bdf87efc14fe1e7f04bf85a55fb8a165504aa85c15b38a082f0ec6a3f03fb8ba5d10b4e82dac3ed608730f39856ac2d2a159d0b82b6714105e08a572b0a45842f7a1dbd0ec682233b38bc5b10f1f667162d2a1fff4b82828942caaea4504ff857fc3f2e085705db85edc2a9e1d4f0bcf8577c3bbe167f0fbf823fc167ed8c50effbd2643ffe0cd94562877ddd58adac50b81b7403b58bdd0134a3a8c63d58b158d28e385e35da018ac58fff82fc50b3209bf0af085fb5b98a694704b4b14a56932e718ee62c5634a38e3f293335907bc9e564bef2b8e82dac3ce608730ab582aac2b560b1b70cca9663b18b16950fff85f8c194a08a50b9285494f5f61e2f06778287cd28e159d0ece87ffc12d215e142a285634ca0e51c71f94a0dc416d6176b279592fbd0de20873053998324155615ab05f9ba514181a0a3b049da03243d361f9b04df8abe42d361d3b055d85b1c3f4e0a7b0678b62a4d3b6175d055e87ed417ba2659049e82d0c3fb2165905376151799c259496294bd54411fae9458ace8744c3ffe1d8d1cc693cac97de65bb43589471d06e20b6b0bb5821cc14e60aab0ad582c6c17e60c0d4064826fc55f20cf16c54858242eba1fd10fdaa0d641946eb611ba47a9162d2a1d9d0589a91142bba1ddd0b1182c8c2e461f2304a98554c14ae1e57043b829dc2e9e17df067fbd584114a1f3f0a9782c143f1ac0e8d222c5a541626df850ba985a5c132e0cb70b5b8313c19be087f063f855fdc3a217e30452824fc185e0b056a848563528d1df858b4aa92152d0abb8504418565c172e1eb70adb8567c3dbe16ff0452828bc160acea8ddc2ff61417feb5d147e8a4fa42cee1eff061f8797c147e1e77045f85c158b62654f0e977f6162d2a0ca50452a36142ece1e37562c874db1b0b69476ac28585dad09d585fcc285f8416ce1d170ecba0b6413cdf985d8c2a26142c9e16df057fac4a43b1a85e8c4c2f061418eef8e8d8c2c5b9c162e1657044b87e35c3d1c185df4287f7dcce2092edf42f13a5dd0aa1710ee77ba171d0a158d47f8b7b031d0b946904c787635fdd1d6858ec6aa7a32d0b0c010b4a8767411d20ce90b7487b9c19ae0a8f05678563c194a08a50a92855dc181e170f058285c24784a1f8d04b487f643f760c7b0f4d82e6c3a7615fb0aed8334452f208c90f549841b490b17e30bd9a3f4527d266df0fab82a3c3d1e1e4f04a787d3c2eea17056e80ad5242aee15e10e81825a5fcc217ad05c787635c7d2666b0fc682dac10e617ed0bda9819b2e0b0b090b4a856743a261fff652c82ea42f521fa904348215412aad9050b118248c2a460c570fdb831dc3e9e0c5f0abf82bfc13fe0bf7042485c141216150b0439829cc2c36096b142e82ffc2f6617a52f48a47442b7dd905858487ffdae728cb94902855a415ce1f57054787a3c189e094f0ea78233c159e15773683821242e0a17a504858542c3a160b0b0439829cc3ce61573776082dac2be61dab04b5826ac181e1d037f3085eb4171e1d8d0606bdfe3240b0b090fffb8fe42bfe1f97042b82edc2f6e154f0bcf8577c3bbe167f047f877fc3bee08490bd28242c2a161d0b0585821cc14e61e730ab985e2c16560b6b0af9876ac12d616730b75826adaff2158d0fffa93e4181a1e2f0af0bdfe4137e17ad63287dfe6100285b90e8975fe7cff21d8d7dfc79fe63ffe69470482a8a043d5dfbf99709820043a261fff6740878bc2bc20b3f060696525b02285b904df78fe610020b090aceb47e5f5f21d6905b48339c2dce1757046b8223c2d1e1f8f0b2785d3c199e0977042485ecc2e0a17a50485821cc2f1689f9208c8263b13f308fd0e8185b64101dd1f98400856743faa0835061a8545c162e1637049b8747c3ebe16df0bef830fc11ee17b30bd28c7a43b1ae17160d4823f473d1faf9c6dc9a425c9f216d10bb3820dc3c6e0cb7043b8755c2cee17a50b8285ecd29f274e90b638271c3b8e1e9b05cd8316c3db6173b042d8d334f6b61d36ca7cd04643a6de4f98ec6b13e349f391a10584713e6180217090b82abde4188216110f0882d242e921e570aab8239cbe0e7e890f6d82f6c3d360c5b0b6387e9c114e74e91abc8225b5ef30b090b8482c4daaf21d6d0fb685a5c2d6e0cdf0ebf85dfc3dee08490bd985e942a160b0b0539855cc3b5609ab7abca5704185e15e11ad6894dc127efd290606bf684157e17ad2ab39355c8e3df5798e81a5704185dd579c8bc82d9c2c2e1d17052b87d9c12ae55bb0bd2b45e4e9d21dc7062d8216c699ad3290f8b745e682321f16c8bcc2c242e120b1304248fca41216150b0e8582c2c10e60a730f39855cc2f161dab0b3985bac1356f4790f3282594146e0b1f052f87ddc3cbe17a50bd985f542c0e09070a8387a6c17361f9b0b4d85b1c18f61f271a669d3a414460c237894a57042b9df479c83c820fc147e0cf70bd985e955d020bcf11128740dfcc217ad05af83035fb41c879aec89d3a42ffabb2939b88d33320f3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d4f0fa78233c159e22351b3c82c6c2e360c9b0439829cc16e6080b063582dac1516170b0b82876356a92b56105d28740dfcc2f2a50bd6920dc171df2a58abbb9c9503a1d2a58fffaec95854aa9d10fbf70a963b1ab4a54c94bbf44cdbea5d14e94b67459fa20a3f5cb0acfa3694b1fff04ff857fc176e17b70bcf8577c3bbe0a7f0b3f877fca38e) (ReplayFast.packedGroup 1 0xb26822b42d2a1fff4d92832cc156616b30f5982e5418aa1e550aaa875556ba28fd149f4abf45a54a1f57066b82a3c3d1e084f06278793c129e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103)) (b8 : f 8 = false) (b36 : f 36 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b48 : f 48 = true) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 73, 76, 79, 85, 97, 145, 193, 206] := by
    by_contra hno
    have : (pos 8 ||| neg 36 ||| pos 38 ||| neg 39 ||| neg 42 ||| neg 48 ||| neg 72 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 73 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h73, h76, h79, h85, h97, h145, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R2.H2 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b36 b38 b39 b42 b48 b72 b96 b103


namespace Packed32Bank.L2Data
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

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R1.H2 := by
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
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed32Bank.L3Data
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
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 48 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 48) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 48)) (b48 : f 48 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [96] := by
    by_contra hno
    have : (pos 48).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 96).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek

end Packed32Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L3Proof : Packed32Bank.R0.H2 := by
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
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b48


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof)
