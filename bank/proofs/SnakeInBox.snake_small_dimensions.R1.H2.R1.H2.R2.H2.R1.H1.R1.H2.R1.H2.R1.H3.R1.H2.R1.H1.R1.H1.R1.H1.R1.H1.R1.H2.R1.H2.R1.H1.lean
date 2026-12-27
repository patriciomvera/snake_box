import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (∀ z ∈ ([(35,false,true),(11,false,true),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(35,false,false),(11,false,true),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  (∀ z ∈ ([(43,false,true),(35,false,true),(11,false,true),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(43,false,false),(35,false,true),(11,false,true),(3,false,false),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (43 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R1

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (leaf 2)) (.fork (leaf 130) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 37935634358277) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666230281)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 85221614641283)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 86321394720901))) (.fork (leaf 95118293082253) (.fork (leaf 112710479093893) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 81605370723245044522893318))) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44531361882121))))) (.fork (.fork (.fork (leaf 44533509398537) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 30238650327047))))) (.fork (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 1253401))) (.fork (leaf 13745439023113) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344))))) (.fork (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 6107127819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10537361555))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 14698143899)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677893785) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))))) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 127548389367904913555996806))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241189))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124898317))) (.fork (leaf 33538124849165) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770743823)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 61026049777679))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 1450033)))) (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416622097) (leaf 35737416605737))) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917))) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 130572843752768134553338000)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))))) (.fork (.fork (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64324987297813))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 134702859460757))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 65425170161715) (leaf 65424633258023)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 135802505322675))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))))) (.fork (.fork (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 136617030286625992707948676) (leaf 56630687948871)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 98530627489893313900199942) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 114912455614661) (leaf 128107132035269)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))))) (.fork (.fork (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59928820162629)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232104534087)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 52232104501263))) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))) (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 131405532717255)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))))) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 53331750412305) (leaf 53331750395921))) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132505178579145) (leaf 132505178546321))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 64327135158293))) (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133)))) (.fork (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206611))) (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 117112149942421)))) (.fork (.fork (leaf 134704470319253) (.fork (leaf 134705007206549) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 65426915254295) (.fork (leaf 65427317907539) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 53332287348821)))) (.fork (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769429))) (.fork (leaf 53332287332377) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051161))))) (.fork (.fork (.fork (leaf 53332690051153) (.fork (leaf 70925010313297) (leaf 70925010280529))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 65427854647335) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100659037338362216616))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949)))))) (.fork (.fork (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735783) (leaf 132507192058063))))) (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (leaf 132507191861423) (.fork (leaf 132507192107241) (leaf 141303419363565)))) (.fork (.fork (leaf 132507192107185) (.fork (leaf 141303419363561) (leaf 132507192074417))) (.fork (leaf 132507191877809) (.fork (leaf 141303419347177) (leaf 132507057856721))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057856689) (leaf 132507057660081)) (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013)))))) (.fork (.fork (.fork (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255266907))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816731))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221))))) (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)))))) (.fork (.fork (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4276503)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))) (.fork (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4227417))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (.fork (leaf 4260199) (leaf 4227433))) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4292975) (.fork (leaf 4227445) (leaf 4243829)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))) (.fork (.fork (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489649))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424129)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4440517))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177)))) (.fork (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307))) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 116559507521576)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 98967723868206))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766))) (.fork (leaf 14698266670) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))))) (.fork (.fork (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539)))))) (.fork (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561923440716))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14227824724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))))) (.fork (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))))) (.fork (.fork (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 38119047188) (.fork (leaf 38387613732) (leaf 38521847846))) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 39058980934))))) (.fork (.fork (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 5210681))) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 44162933309)))) (.fork (.fork (leaf 5456529) (.fork (leaf 44834103871) (leaf 5472915))) (.fork (leaf 45505274433) (.fork (leaf 45639508545) (leaf 46310679107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46444913219) (.fork (leaf 5735091) (leaf 5751477))) (.fork (leaf 47787254343) (.fork (leaf 47921488455) (leaf 48592659017)))) (.fork (.fork (leaf 5931723) (.fork (leaf 5939787) (leaf 113))) (.fork (leaf 96) (.fork (leaf 20341569134595) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (leaf 113811198828687) (.fork (leaf 29139004465157) (leaf 33537051025429)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 127005338427527) (leaf 129968307114532419996532878))) (.fork (leaf 35737416622125) (.fork (leaf 64325524299827) (leaf 64324987412517)))))) (.fork (.fork (.fork (.fork (leaf 64325524299797) (.fork (leaf 103915996995749) (leaf 103915996881045))) (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 46734412128261)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 127008023044231) (leaf 99740291233316286277107722))) (.fork (leaf 130305886871693) (.fork (leaf 130306155323589) (leaf 114912724033677))))) (.fork (.fork (.fork (leaf 130306960662733) (.fork (leaf 130306155323533) (leaf 100949364581849158054887438))) (.fork (leaf 135804653084887) (.fork (leaf 135804250415303) (leaf 135804250415255)))) (.fork (.fork (leaf 1777753) (.fork (leaf 136903762043093) (leaf 119311441764505))) (.fork (leaf 136903762043033) (.fork (leaf 53332555800657) (leaf 6778806339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 134705812644067) (leaf 65427854876743))) (.fork (leaf 128108608643239) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 61029808201775) (leaf 139104664461493))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 140204310192311) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727731888189) (.fork (leaf 139105067245757) (leaf 140204578824383))) (.fork (leaf 4309293) (.fork (leaf 4276597) (leaf 4473223)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4456895) (leaf 4456897))) (.fork (leaf 4424169) (.fork (leaf 4522491) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 548883) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 109962840309806) (leaf 109963242962996))) (.fork (leaf 109963377180726) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 112163608428616))) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.pinC 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 3 (by decide)), ⟨(sz.holeEC 5 (by decide)), (sz.holeEC 6 (by decide))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.scStep1C 3 (by decide))⟩⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scIncC 5 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 6 0 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩, ⟨(sz.scIncC 7 1 (by decide)), ⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 8 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.scIncC 8 3 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scPropC 9 3 (by decide))⟩⟩, ⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scIncC 10 4 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 4 (by decide)), ⟨(sz.scCapC 12 (by decide)), extraU0⟩⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x0).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == neg 76 ||| neg 100 ||| neg 107 ||| neg 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 76 ||| neg 100 ||| neg 107 ||| neg 108) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (neg 76 ||| neg 100 ||| neg 107 ||| neg 108)) (b76 : f 76 = true) (b100 : f 100 = true) (b107 : f 107 = true) (b108 : f 108 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [153, 201, 215, 217] := by
    by_contra hno
    have : (neg 76 ||| neg 100 ||| neg 107 ||| neg 108).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 153 : Nat) ||| 2 ^ 201 ||| 2 ^ 215 ||| 2 ^ 217).testBit k = false
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h217 : (2 ^ 217 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h153, h201, h215, h217]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 217/2=108 by decide, show 217%2=1 by decide] at ek; simp [b108] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R1.H1 := by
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (43, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 43 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b76 b100 b107 b108


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xc78347a0a3d011e0e1e830f6043c183d041e800f07f741fbb81f706f7417ba03dc1ddd06eec0bb833ba09dd00ee0f6ef076e036e86b7415b805ba1cdd83370137431ba08dc00dd0faee0f5c075d0dae82d700d743abb06ae02ae8657412b802bbe1e5c0e5d032e86970297404bb0e2e062e8117430b810ba005dc3f381f3a079d0dce05ce80e761d9c0d9d02ce866702677806707a741d3a069c1a9d054ec0538393a0c9d024e0c4ee089c009d0f8e83c701c74363b058e018e874741a380a3bf0c8e048e804743c381c3a061d868702874043a1c1c0c1d020ee181c081d000e87fb03fb40fdb0df605f680fb43bd81bdbc0bd833da09ed00f60f7683bb606ec1aed057680bb073b706760276863b411d801da1f6d83db01db436da0b6c036df0eb606b6815b432d812da016d879b039b40cda1a6c0a6d0136e1c6c0c6d0236861b021b400db0fd607d681eb43758175bc07583b5a0dad02d60cd6826b601ac1ead075681ab06ab705560156872b41958095a18ad822b002b43e5a0f2c072dfc3658165a032d0e960696814b6192c092d0096878b038b40c5b868b028b4045a1c2c0c2d0216c3058105a002d0fe607e6f03e60de682f3407983b9a0dcd817306734139a01cc1ecd0766e06cc1acd056680b307334199b02660c668233401983e9be0f4c074d0da682d300d343a9b06a602a6865341298029a1e4dc1c980c9a1a4d05260126871360c4c044d0c2682130013787e303e340f1a1b8c0b8d01c6c3b181b1a058d0cc604c6e018c1e8d074681a306a34151b01460e46832340918311bf0446004687c341e180e1a1b0d82c300c343a1a0d0c050d0c86e090c010d0f06838301834341b05060106870341818081bc3018101a000d0ffa07fa81fd61bf40bf501fa877d037d702fa0cfa827d403e83dea0ef581bd06bd415ea02f41cf5f067a027a863d411e801ea1f7583dd01dd436ea0b7403750ebae0d7405750cba825d005d43ceb073a033a869d414e804ebc38e818ea04750c3a043a801d61fb40fb503da86ed02ed701da0eda836d40b68336a09b5806d07ad41d6a06b41ab5fe0ab402b50e5a832d012d4316b045a005a87cd41e680e6a1b35c1668066a1d35069a029a864d6093401350f1a838d018d7868d028d4046a1c340c35021ac3068106a00350fea07ea81f570dea05ea80f543ba81baa05d586750275403aa1ed40ed5f036a0d6a82b5405a839aa0cd581350635411aa00d41f5507aae07541b5505aa80d5075541aab02aa0caa8255402a83cabc1ca80caa1a55052a012a871560c5404550c2a8215001570fca07ca81e543728172a03958765036540b2a19940995f806507a541d2a06941a95054ac0528392a0c95024a0c4a82257004a0f8a83c540e28362a0b1580c5074541a2a05141915e091401150f0a838501854342b050a010a870541828082b860502054002a1fe40fe503f2c37c817ca03e50ef206f2f81790679413ca01e41ee50772c0dc835ca0ae501720e728339702720c728239401c83eca0f6581d906d9416ca03641d65e0d6405650cb28259005943ccb073203328699414c804cb87190319408ca186408650032c3f481f4a07a50dd205d2fe03a41da506d2816906694134b00d20f5283a940d48354a0aa5c0548394a0ca502520c528229600a41f25079281c906c9782c900c943a4a0d2405250c92c1248024a1e25071203128689705120112870941848084a18258209000943f8a0fc407c5f0de205e280f143b881b8a05c5867102714038a1ec40ec50362e1ac40ac50162873103314098b0c620462803143e881e8bc0e88368a0b4501a20ea2835160544194504a280510791707220322869141488048a1c45831101114308a08440045f87e103e140f0a1b840b8501c2c3b081b0a05850cc204c2806170f42074281a143508150a0285872103214090a18840885e00841f05078281c106c14160b01820e82834140a08320b8241004143c0a0e0406050d02c1408040a1c0506020202f8201000143ff20ff807f90dfcc17f007f21df906fc02fc867e704fc00fc87be41df00df21af982be00be439f20cf804f9e18f808f9007c87de03de40ef30dbc05bc80de43af01af3815e065e412f201781e79073cc0cf034f20a79013c0e3cff831e011e430f2087800790fdcc1f700f721bb905dc01dc876e706dc02dc866e4137003721eb983ae01ae435720ab802b9e1cb80cb9025c862e022e401730f9c079c81ce4367016720339c3a701a7205390c9c049c804e61e380e39031c868e028e7c047038720c39021c0c1c820e600381fd907ec81f606f6417b380f6077641bb205d819d904ecc03b03db20ed9036c0d6cf056c016c8736419b009b218d98236003643eb20f580759c36b016b203590eac06ac815661958095900ac879603967e06581a59052c80960716418b3022c0c2c8216400b03f320f99c0f3037320b9901cc0ecc836660598199904cc806607a6783a601a6435320a9802990e4cc193009321899044c004ce1f180f19038c86c602c6406330e8c068c8146432301233e01181e19070c8186068641433010c0e0c83064083030320819c00303fd20fe903f40df482fa603e81de906f4817a067a7827a007a43dd20ee806e90d74c15d005d21ce906740274e18e808e9007487da03da40ed30db405b480da43ad01ad3f815a065a412d201681e690734c0cd034d20a6901340e34831a702340c34821a400d03f520fa981ea06ea4175203a81da9e0da805a90cd4826a006a43d530754035486aa4155005521ca9c1950095218a90454005487ca60f2807290d9482ca00ca7c3a501a5205290c940494804a61e280e290314868a028a40453870a030a40852182808290014c3f901f9207c90de405e4f01e40ee4837240b90339209c9807207b241d9206c81ac9c159005921cc9066402648632608c800c90fa483d201d27e1b480b4901a48752035240a930ca404a4805243c901c920649c3490149202490e2406248112618480849002487e203e2781e206e24171203881d8906c4c0b103312098900c40f44e0e8806890d4482a200a243913064402448622411100113e1f080f09038486c202c2406130e84068481424321012120109c3c101c1206090d040504808261c080c090204860202027800207fc41fe207f01bf105f8c07e03be20df102f80cf8e09f001f10f7883bc01bc435e305780178873c419e009e3fc31e011e200f10fb807b881dc61b700b7101b8875c035c40ae3865c025c402e21e700e710338c34e014e202710e380638f02380c38821c400e03f620fb181ec06ec4176203b01db106d8e05b019b104d8806c07ac41d6303580d5882ac405603963e0cb004b10c58822c002c43e630798039886cc4166006621d31c1a600a62193104980098878c60e3006310d18828c008c7870c030c40862183008310018c3fa01fa207d10de805e8e03d01dd106e881740674413a300e80f6883b440da035a3f056801688734419a009a218d18234003443ea20f5007510da8e0b5003510ea883540154432a304a800a8879441ca00ca3c34a014a202510e2806288114618500851002887e403e4703c80dc882e4407203b220d91816406644132201901e91f0748034886a44152005221c918324012443122089000910f88e0f1007110d8882c400c443a23068802888644412200223c3c201c2206110d080508808461c100c11020886040204700080ff083f840fc037c20be180f8077841bc205e019e1fc13c003c21ee10770037086b860ae002e10e7083380138431c38238003843ec20f6007610db0c16c006c21d6106b002b0f0cb004b0805843cc01cc2066186980298404c21c600c61c08c030c2086100300fd083e8607a01ba105d080e807687c1b400b4219a104d000d087a860ea006a10d5082a800a843943832801284314208a000a10f90c1e400e421b2105900190f0e900690814843240124201218788038840c421a200a21c044038420c2102100c108208600201fc107e081f006f07e0bc003c10ee0837001704338304e000e087b041d800d821ac1c158005821cc1066002608630608c000c10fa083d001d0786d002d0406821d400d4102a0c3280128201410f200720e06401a410520809007104188302200c208210400803f03e0f8007810dc082e000e043b0306c002c086604130003021e81c1d000d021a8105400140872060c8004810c4082200020787c003c040e021b000b010180c3a001a0205010c800480e01001e010700818006804140301000e008300408001003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28210a5d85e9c7ec125698f3d82dec29761dbb0b338299c7ec12e6986008327448520ca1050c8c9a641c216349134c58343aaa163505e6891a616a61fff040e8b18260d31e65064e87ee4485208590491855a454512ba98b998cea62f6609d291d4c32743c6a093505ea883824b530c090bf887fc42ce23bc090d4c79ec7d531d710bf84baa618020c0906138589c124e14bb0f5d876ec3cf608fb0add85fc43fe209310e988fca63f1216710f204dca6193a080706538f8a256530c0106138249c29761dbb0f3d8201c2b761ff1042c827043c813e298a918248c485208590e9e8a8a63cfa1edc9914c30043cf608070bf887c8448531e650fdc87e62505316650fff828a45ae20c0114648c724184e162719e4c52ec3d761e7b0b23823ec3c6a38a1045085fc263931e65064e887c43a2a38a10bbd852ec2c8e0ca71164c78d4126a09230a91859f42a7a1edc9464c79947892294919c48ed2412461d1510f84ed2618020ca70b53852ec3d7608bb0bbd855ec128e278894a4c3004184e16270493852ec3d761dbb0f3d8591c11f615bb13c44f1261802166704b38559c29761ebb0edd879ec2c8e16bb0e7d89e26126a1e411c508b0226713358906418910461a21e1e9ac4c79945d121d151c508548c2ef63e898a5d8329a5d130c01064e82d4c3e860b430a9987b74721214bb045d8790467020b55049a8791c2a8e0abb04dd8231c3a4e1d7b0ff8882c413821e1f0f9e87acc2f6939098b23824d43caa2ab09084c30042f4e0c670533852ec13761dbb045d8551c16f627809604c57043fe134098600855ec128e28098bf8822843c692009865385a9c29761ebb06138599c10ce2f2099f8c21b43f5a3df184448b7c613da09d29af8c20242cca1fff0fe4820a4111121f191788303448212ef18ea987ffc3bd60bdb04ba8cbc62dda09d29178c59943ffe2b111c308c54472a21f9f05798cac44d623b7112208bcc43c3d3b718b3287ffc4ae2152305148b5c62c1a29310f0f495c618020c090b3282d4c3ffe20b10ae18787c14521f430a9989ec43c8208bb0b5d852ec3d761e7b047d85fc43fe2097104688fd043f1127b186048ce0412aa09350b238791c2a8e14bb055d826ec2ef608c70ebd85ed42fe20b6d125049ac66c6237311558c82c43c3d32b1860083024194e16a70a5d87aec1176177b0abd88142416316650fff8bcc6145229309b98c30042c1a0c23065385a9c29761ebb045d8251c3c820955049a4a4c63ffe17ad0a7087c746ea21cb49b18c59943cca0c9d05a987ffc19063ed10edc87ee43f860a2918688787c17061d830a9987b74192615d50f1a8591c2a8e14bb04dd85fec164e1d7b05be85fc416e215189f68c5994193a1fff05148c3443c3e160d0ec18248c3dba16a70aea87aec128e1e349868c7ffc2f5a1f1d0a5a8dd4664821e9a93a8c274c76a317f305ed4ad463c1615da99a8c202c1435235185058266a7aa30c010604854c43c6231a09ca8c327459c20b5298a8c30041812166704b38559c29761ebb0edd879ec2d761cfb10284b146193a155304a98744c2e2637910f6e481462fe21ff11a50879026f230c9d05a982cf42ac615330b33852ec3cf616470bf885f342c692991864e82d4c3ffe256113f0884442a3e1d2d0fcf88044181a155304a9890443a261713158887b74167a1563049a854cc2c8e3b118a5d8599a56230c0106138589c124e14bb0f5d876ec3cf608fb0add8ee8242230c0106068904447421e7b0ebd852ec137608bb0aa3879043aaa09349208c75c43baa17f112c0878d240230a671c30876ec3ae2298093f0c79943a2a38a10bbd823ec39f614bb0f5d876ec194e16270ab38d58243c30c270b13852ec3d7617a704b38dc8255c31e65053285fb42f913ce191b08327259c3155304a98744c2e2615330ab187b7241c315550f6e4fd86193a0b530aa98254c3ac6176319b0ceb042a6523618aa98254c2ec634209ab0c30347f0125618f3287ffc3be617151e0087e7c3a5a36a10a8f499862976177b1c504a986193a155304a985d8c73812c6185a687d343d661f6c9c30c30042f4e0a670a5d876ec1176177b05bd8ee8645421e4095d0c2794674309a5044448e8618020c090bf887fc412e209310e988c6863f121e41047d8ba863d7616ba9b50c599c504214bb04b88ca863cf617f09150c30242fe21ff11a50c58c4494309710fc44e28618121e650b14878a43f113f21916082c725e432bc105a94dc862aa609530eb18b08256430b5306138589c29761ebb065385e9c12ce0a230aa98254c3ac623c09710c2d4c194e16a70a5d87aec184e166704338a70258431d130a994d0862e261edc9210c760c3db93821852c87ce250430c090b338559c29761dbb0f3d873ec55813bc1849887e22578309531ee088f0612e615329ee0c32742aa609530ab18e70614fa1edc94e0c554c63833ec110e0c5acc2a653ec1864e8554c12a6093d1d60c544c3db92ac18fc4824c43fe122c185368222279831d530fff8786c17b616cd0e768274a61830b111060c2fb42f913f4184048754c3ffe08490f18824c4185e151f043182e3418360a1b0bf98202c2a960bdb0f4d822242e3a1f1d04f68a9063f5a09d29920c202c3dd522418bf982a2a7883080b0b454b10616861edc9a20c52ec3cf52441864e82d4c3b060b831a804810615da08889fc0c548c430209229bc0c79c43f1127818f2087fc42b82093499c0c300415821ec10ff8824d44b031d7b1cc0c26ec2a8d298185bd85fc263031e310fc44860616860c9d05a987b742b061f430a994aa063e86328185c1854ca4503089304a94f2062cca0aa50a7482ce249030c9d05a985d0c11861edd0ac1854ca5e0316650512826a415b13b018ba187b72560316650e5c8e40246030c9d0afe82bf43db935018f6e8750c2a6539018b3282a9429d21e389080c3004193a0a690b348e0024c031dbb04934e8062d02088906058880614160b4a9e00c799416a61ef30af9854ca70031edd1400c7904600309271000c76ec2b75) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3eb490daca29459c93eb58e7482b525d6b1f7d0b2e4dad6101216650ea9824942a4a28e8915ac200410121665044e8754c3dc216e104448552c3a960b4b0fa585fcc10160a0b0a8585dac2dd60a3b052d8302c3f360c3b0b408274c39d215250f418e76429663b39043a831d42b260b930fde85972486b166504d28569479d130358400820242cca1d530b0883044418a32d50bf982a2c3cd63cb90ad085a043fe60c0b04058282c19360b4b0af68222418e62ad584928279265ab08010404859943aa60bf30aa58226c2d0208890af685684124a0c731e5c8279413161e0b0eb548d5614221e11162a8f9142fe60bf30aa5858ac2d020889062c856842b520925152acf2e464ab1f590b458f15610161d2a962ac20043aa61fff060e85bb43cea1675053a8d65413a62ef10fed85fcc14160a8b06058dc14797135958b32854943d0616b50b75857ac2fe6150b0b1585cac18b21cd8954ac5994113a1d5304818540c160614e105c882a2c2d1617f3040587cac3a561d3904b287362562b1d750aba826f415a93d158b4087fcc1816080b050587e2c139608ab0fed8d0925c2b08010b4d8566c2fe61e0b05f98262c172217910bb087a842d0138158aea82b8c3db930158404859943aa61ec504e2827924fcb16650ea987ffc183a16ed04e9854943d063b39052a87ad253cb08090b328754c6b4a1ffe9772c54943cd936e58ed4859724dcb3441045d4eb9618020c090b068a3947ac93ce58ad48295259cb0c0106048303446ca28e592088591c2a8e14bb04dd822ec2ef61d7b10284ad9652ca236499b2c2a342965236586068aae27acb160d16b2c3274126a1e350f2a8e2e252cb16470aa3852ec1376166706338e5424ccb16670bb382d9c2d4e2c649132c7ffc2fea175e9632c327416a627a5061182d0c3e861edd0a998538c12da15b293d2c327416a61d8305c187b742a661ded199c4d696684a0c1d0f7685bb4111209d30492879243d060ad91780856a4186132a58f7682222454b1d6d0ad94f2961416164a9652c5f84169134a58ad485a02494b09250fb087362514b0c010604875443ea20c89064e87ffc3fe2097b0ebd82dec157609bb0edd8271c104e154705338b14410ee1d2d0e9b8d71448d215550f6e85754181a1e349612c30345b8934258404859943aa61fff058e831b414da09d30444856943c860b390f648f20439d20a7096e2cce14193935c58b068a3624b8b08010fed8b11414160b61060585a025d8b0b5306068d31476923c4910848554c5e4231c106114d31613aa1e350aa3826ec3af63ea89062c200410121fff0b08830447c8a17f305f98552c2d0208890ad0829b479720b1d04c58782c2b353e458400820243ffe0a8b0b4d87e44163a15a105368e802588b080105ed87f6c2fe60a0b05458302c17221f9106088dc124f0b0c9d06068d614670b09350f1a855545b0b1ed50f6e4d616180216470aa3852ec137608bb0bbd875ec6d0b25a9137449a162c8e15470a5d826ec2cce0c671fb04b2161002154b05a585fcc14160a8b060585e445e0b1ea11b82c56842d012705980c895a477f20c009982c263c39ae0c0d17fc4b41616720b75053987b243c421dbd056a48416101216650ea987ffc183a1eed0b768222413a61d250f2487a0c76720ad90f5a852cc29821f7906344bfe647f22bf90aa749fe673020c669dfcc9da44dd12bf996288904470c123f98fff874b42f1e241111d0879ec3af614bb04dd822ec2a8e39389b7cc5b54106926f99b5c8329a75f308090ea987ffc3f5a086d13bc822247b72154b0bd985fcc189616db0b7885a3410a5277984048754c3ffe14c904f682bc413a63b510625495e6100208090b4d8266c2b3617f305058782c17e6154b0b258262c15e216f10a648222429a20c491b4c4a1e6714225a911d0481e6193a30b91c9c4bee62ffe1e5b04ed873f42f252bb984e38209c48d123b98abe87b727b7308090ea98a8e43ffd25b9864e82bd43dea1d7d122087b743caa1db49b5cc52ec298d26b986068df64557316d50f1a4cae6485222b9922c82162797316650a7087ae43f2124b98fa083152717315d50f6e4a2e611c21f90985cc251c3a8e1ebb0edd85a9c3c0e3e289d9cc2a0c2b4614b2999cc324c3a861f729e9cc749429652d398400822743d2a150c9c9cc24d460720c00989cc25543c812139860083274176a09b50f6085cf440b12a398fd6821b451d122398a8587d2a7873164704a38d0e629761ebb0b3385a9c6bb1303991d4880e63aaa1e409fecc2b442b192fd98bf98312a6fb3164704a3852ec3d7616670b538fe027bb315b10b404b7663d7609469aecc548c488209229cecc22743d0614b30b5a852d43b460c3d0b708295275b316d5051a4ab66193a2429042c8c36466b21e7d051a85cf43db928d98b2a824d261b30c0112148216466b20a3504fa8770416421e4099acc3004193a1ed504ea8d5663dba15690f204e5662cca1d530fff853cc39e609d2972cc3024100e16070a5d826ec2ef61d7b1c5087e2412e217f0922cc3004193a16690534881663dba3f99850c879025f331fff05458262c2fe61e0b05ed8566c79321f1c96ccc300448520859040c879a43c813199844e8754c133a159d04e94da662d020a210ec84ea6618060c76954cc59e4653309a90a7c48a66299208889e4cc20243aa61fff0f7685bb4513308890b368274a413308bb0b5d856ec29761ebb0edd8329c12ce09271fc04f46640021e40968cc58446a331f610444494662dda3ce89c8cc59943aa61fff120c859b41516098b0bf98782c17b61d6b04e9831cc13c92c198f8e8d0662e3a2419840485e4477d21f90980cc22ec2d7614bb0f5d85e9c12ce3f609df4c2b241492088899f4c589c5d523de98f5d823ec714135e98a5d897a62f4e09529cf4c30042ef608fb0a5d87aec3cf616bb1374c7fc475d31d310f204aba63ffe0aed0e768f3a610121d530fff829b418da28e984448274c3e96150b061d4bda62cca0a290fff49da64ad217f112d4859c42ef6) (ReplayFast.packedGroup 6 0xbfb0b838581c12f21533042c8e834767a15830fb44ad8e193a2a610bd38319c297609bb0bfd8581c48521e7d0a6185c627cc70c9d05a98a9742f4e0c670a5d826ec3b8e16670b03854cc48520c190f6e8560c144615230bba87dd411260b710b164ae8e7ec217a70fd38319c29760abb04dd85fec3e0e0a870bb382fec2c0e0979042c890a4741a2ca304618750c2e312ca3864e8288c11721d3d0b8c87da43bda331c9f91c274c76a2169a9b91c59942df21dab05d585fcc10160bdb04b58b90a6a470c9d05a98309c144e16270a5d82aec3d7608070bd387fec110e096712148554c12a6157d0eb1854cc16260973045c85c627f871f191f618309c564214bb0efd82c1c2c8e1f270bd38554c11c617630eb189d0c6b8a08429f61c947479c217a71361c52ec2cce35609561c599429d20aa511a14f30e2cca1d5305458262c2fe61e0b05ed875ac72b209d30f52827924e870c9d0f6c857643a7a176891a1c5994144a09a9054c8950e3f960c2b0bf98282c17b6156b1721ce56413c93643864e82d4c7bfa299d1c5085dec11f61cfb0a5d87aec3b760ca70b138559c7ec217030f818288a4f0717ff055f8315c17de0b3f14ce8e60c760638831c504e60e18021e6505a985c542de609f30a998599c12ce15670a5d87aec3b761e7b0b5d873ec6d093883847d873ec3d761dbb0b138bfb25e070c271594852ec64513b03975489c12560717ff050187ff42c9d3d03860485fc43fe215710f38824c473d21f889081c3004193a1e7b0ebd852ec137608bb0b03890a410b22c03840c830646ab12403856287d14195d28038f5d8589a6007089305bb4800e547a08669ffec7994158a14c50aa749ff618120b5305e287f14511923fd9a208309a7bfb0c9d05a98328c533a15529cfec52fc10de299d1140487f610121d530fff85eb4163a1eed0b768222413a636b50f418edf43c1609eb0f5a83234111a1e490a5985b2c2a16153a9dbec2b2c127633650f2448df62f0a0aa504f24b5f6100e15bb16cc495f610020809044e8754c3ffe14e105c882a2c2d1617f304058552c3d961f2b0475877ac17b61d3b0a658772c3a561eeb0b1d88414163a0c6d0536890d413a608890f218b4126b7b08010404859943ffe169b0acd85fcc3c160bf30aa587b2c1316179105c885d8411c216810444820843dda09a50f64482f63ffe1eed0f644bcf63cca17151b508f002767b353d0f324acf62cca14e90552824127a7b164713308d6126a7b17830f9285762727b16810e74878e2627b1fff0b8e87bb464792e3d847e8bad26c7b0abb04bd498f62cba1f7d0f4c4a8f63d7616a6991ec7ffc3e3a25190b8e4b0f63ffe0911170a8b2147dba1ea10bc882a2c2d1617f3040585e2c3d961f2b05ed8a3743b1614cb0e95830743dda16ed115a8a7927dbb080111ce8a3742fe60a8b0bc8856847a2922dd9e708319c1376154706068dfb271bb1d690bfc4a3763d961f2b0475877ac17b61d3b1cac881d276bb08010404858441822168105f98302c2fe60a0b054582d2c3f2208e104444b97639ea36b90b23499763aaa1d3105a64a976193a095315ce8554a78bb0c010ff885fc42c6215710f204a176181a35610f1a8275476912f9d840485994693a1ffe9dcec303412452b9d8bb187c4c3db9239d8fff830742dda1eed115a8971449e9299d860085e9c14ce14bb0edd822ec2ef60b7b1c508da12653b0c0106048754416a20bf09a4ec2224613a0a6d0a7982c72613b08090fff8222479d208e1058e8b11472b12b1d8bd887b22663b0b53051185e0c2a6615130fb949476194e16a70a5d87aec2cce08671fb04b8762ef61cfb0a5d876ec2f4e15671ca848876193a09350f1a877542baa3b490f6e854f42a45201d8b068f0e47ac92fed8ab38fd826fdb0c9d049a878d42aaa38b899f6c5dec73d23ded8a5d886a25bdb23b905164d7b63a62226905f84e7b62a4609230ec18b10243db0c010604859943cca0c9d05a987ffc29721db90fdc821e43a2a0b1505f2830543c2a212d0bd0829842cc2096105c485e2429ce16e70af38785c162e09970bcb8795c3b020be705148e4b4152e31ad044b858342caa35c50b238791c2a8e14bb055d826ec2ff60b270b338231c3af61db50b618760c170617f10f6e854cc16e215d506498546416f931ad8b3287ffc2fea14e116228e56449ea0c0d16e28591c2a8e26850a5d826ec3aae14c70ebd824b42c8a30350b6a85fc4172216f505b882a2c18860c170bf987cac7901392d8fff874b456ca1d569096c302416a62dcd04d6876b43d123fcc9516c30042caa35c50f2382aec3f7608c704e3856d4169a0ac105f04ff36181a2fcd920885b5446ca16470a5d831ec298e1f11057a4b7361812166505a987ffc660a21b50b6287f142c2e17d7041b87ddc3ade0aef04f78207c151217d30ba7828a47e9a1f6f0bfa88e327e9b0c01064e87ffc103a160d1226853bc3a5a161f1eb2890442c8e1e471084852ec15760953045d8231c104e17130f2085db43dba338104aa8760c2f69244d86008d7142c8e15470a5d826ec11761d7b0ff8874c448221e4099c6c26ec18cd238d840487ffc29c22c451cac893d4611a20c5170a82e44590a0b1d0545829b4486a17f3044487b2c3d920cb111b2896042fe1288d9d06820ba611b1d530fff8307467ea340d0f16824b439da14ef0b0f8274c3d063a0d04178bc042a56172b0bf98542c39d615eb0a9a85ad2741b08e305988554c3bf23c0d8fd382aec2b0d340d8b328c0d446ca16450bc28591c2c3e16af0a5d8224c16e21d870b424cfd6113a1d5305c882a2c2d1617f3040587cac39d60b9b0f75854d4396a16b50fee87a0c2cba09d305748590c18e60b38927ac2024113a1d530fff824445c2a0b91164282a2c2d1617f3040587b2c3e5608eb0ef5874ec29961d2b0fb587bac2c762075060e85bb43dda36b504e9822243c921e830a5982b643d6a0a8d061e8f39240eb08090ea987ffc163a0a6d0636890d4111209d30f648790c14e60b3905ba873342f7a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x217b8b3287c642c8a2f5a9b3dcafcc4601267b8536823843d692a7b8400820242cca1fff044487f443dda1cf905ba82594124220bc9fddc20041012089d0b10820441112154b05a585fcc14161fcb0fcd898f273770801044e88cec2f222f3b0b4082fcc3fe6090b0bf98202c2a16158b0fe5876ac2db617cb062d87f447116293b0b2e4bcee10123b4b040887f2c1112333b8bf98552a46770a8b0f4585fcc14163d4b061588baa5277089d054e85ea411fa1fa30b4c82be43f260a050ef44c8ee1002089d0fc882a2c2d161e8b0bf98202c14160bf30e7582e6c3dd614db06158276c2a6a275b10ed859743efa1e9904f485a0417522eda90edc2274107a3c32976dc2004113a1d530fff87ea41182165d0fbe87a643b7a1f9304b182ccc18da1eb4906dc20042ec2231a97adcb56c79d6335a93adc227455d62b5b9c45896aa66b714e11acd855dc44b52d5b8b32822743aa60b23045187cbc72e614e105128a22c29f23cb90ed58c96e432632ca912dc916c145e14e11e758d66a48b70c010f3285ffc79d614e11acd82cbc115e172f041787f9c13ae1e2f0ea7854bc7935359b840485994144a09a914458f2e417221ea1196587fcc6e66080b0e648322c2a213c9b860685b5429861db9140588c04184e092715f9852ec3b7617110b23856ec40720c34918dc238457d6291b050885a046ce62e0a948dc200410121d530fff8b854590a1791044482a2c3dda17f3058e82fcc3d961deb05ed87cd418da16810eba855d413a609210439882f257d70809044e87ffc3d4232cb064887fcc5c2a2c8504058222429d60beb0f7682c743e6a2b149575c7e44792609989175c23f413313ceb8400820242cca089d0ea987ffc29c2382b170a8b21417220a8b0b4587a2c131617f304058282c3c160bf30bc5858ac3bd60b9b05ed8742c3b161d2b0615875ac65960c5919558274c2dda0b1d0536822243b4a2cb304f282894106239ab0ffc829c412421e2105ba87a64148625ab847e8597273570801044e8dcac2f9e0a430ed8859742d0208550ed487302655716650f418549439b12cab86008225c126e0c5f0eaa879043ae215f10b26828b26e5716650ea987ffc70562e1505c882a2c2d1617f30405858ac3bd60bdb0e9d874ac18b209d30b76875d4163a17351780873642f9e09650bf1829ca70570801040488d542cc9202b8400820243ca214d70f6b826a459952bcb8b328d72c171e162f1319856ba6b972c3d18e54972e180215c10ee085fe26397091111654872e16a6155304a982d8c584126cb8f3287d14653a244a9965cbc14100122cb9ade895f2799709a906174b32e100208090b328594412a20ad70f6b8575c567a0a2511d9823e2769708010f5082a642c4217909ea5c20041012089d05f98552c173616810444859743d42081104f48ca4a749716470aa3852ec137608bb0bbd875ec489738a11ec54e12e117616bb0a5d87aec3cf608fb1bc5ce2842fe1278b9e8582d4a771708c30a994ae2e3ffe178f0e968553a7b170c01060485fc43fe209710eb887e242c621e409f45c7ffc3a6e1d2d043b49a2e2f4e266110084aa2e2fe60b9b0b2e48a2e18020c090ea887d4419122bb89c45ccc2c1139288b854585a2c2fe6080b0b15874ac5615270b85ed8274a761714e1152a4ac2e18b21f589985c26642d7a0a989e85c25cc16e61fcc9a85c7f6c72b1250b8ae887922721715551d804a42e16a61cc30bc18f02c2a652e0b8400820243f2217910bb0823843c223a009e05c77b439e92c0b8b2a8dbe2681716471205c5b541869380b8613880725017236513f98c3ca401714bb06134ffce46022365135c89fce2c8e3bf39d888f00257e70a270b1382aec3d761cc70ba3874d42de939f38400820242d36159b0bf98782c17e6154b04c585a0411121d610fc84f3ce2a4608c71a79c2aec154d24f38a9987d0c3c4528f39d8885e9a61e726b91079c8d94184e2f738a5d8591a6ee71f910bc885d8476b92b738bf982f6c72b123738a618ee727ae71ec90ed28274a6ae70c4f04d4874ba72e71e4f04d487cba62e723510f8e485ce44821f2a9f39cf2e42d02367390c982a2a4ce70c9d05a985d8c3ac635009139c2d4c2aa6095315308758c12e616270a99881ce3d7609669fd9c7ae42cc92fb38bd38319c297609bb045d8309c796523b38fd58f6ce2fe61daa96d9c20242cca1d5306058282c16961fdb04448274c2c4a1ea51b994eace18120b530f56856b43a993cb38b038cae2596708090aa587b2c417a08889459c262c79861e0b0e79875ac13c937338b3282fcc181617f30505879ac3fb62e429699c309c140e32b89299c3004144e0927055d876ec110e15bb1519879024c670a2517c94e8ce5bb216a69519c300411720b210b9c4f0ce2c7a0ab49619c200413522f010a95874ac2fe6080b05f9820ac2d021ea10b7482a6257a70ca70b53852ec3d760c271ae9c219c79c125d385b882fc273a716650512826a468a60a989f69cdb4c12ae3dfc9b69c59943cca0c9d05a987ffc53261e030b8187c0c172e1f970e5b8303c3dde0c9f0eef87cfc533a155305148238c165e365305118308c29721db90fdc87b3c149e0a2504228f14a6ca70ca70b53852ec3d76177b0abd8a1e278a715f517c98e7f268a71fcb041585fcc101616ab05d58fe4e2cf214f897c9c20042cca0aa5156187a842b4225c50b408e56417e6259384f28e64e2fe61e6a94c9cfa4c45b931938b408864e2fe60bf29f49c878416a52e938aa98254c3ac63a938589854ca55270b710bf84ca4e2f220a991e49c7a2c14160c2a9a49c2f6c588a17f30bb082a2c76ba17909f89c300418121e65064e85f94142a1d151b21829842cc21e610fcb8255c3d021d811fe18579c6a46251d16f185e9c18ce14bb04dd82a1c3b0e16670b0382164485233e3060c87b7412d21e7905b885a1416263e6299f1cae8c4dc62b6305114b78e193a155304a98fd842ec616670f6e852ec2afa0807121449b8e16a617a70fd38319c29760abb04dd82a1c2cce) (ReplayFast.packedGroup 6 0xbf31677c552c2c9624ef8400820242de20af1056887b44525d2f6f8f088e33a6edf0c270b13852ec3d7617a704b38872a7adf093d0f6e4b5be100208090b4d8566c2fe61e0b05f98552c13161f910bc885d8411c21e110508822242eee096f0b40491be1002080905cd87e6c18b617f305058542c15160b4b048585e44111208110b404b6be3b8e35af8a5d85e9a4b5f1fcb0b2d8e22c29fa099890d7c597429fa2eaf85cd85fcc2cb526af851282362755f17a91e5782a64100a16789e57c22742f5214f90eee82662715f080104048754c13a6373305ed830ec2d0217f30a8582a2c3e9622270bc84b4be100208090b6887344525f1681055882222425f089d15ad826625c5f0c59046c4d8be3ef614fb055d826ec110e1d071c104f0be3b220c4905184d0be18da14b29217c7e2412f217310efc4c0be142216809017c2004113a0b2915674df3e193a1d4d05a6824f416621ee291e7c2d4c136616b30ea64d73e2cca0ba30f12852ca539f166504dc87e3a439f166504dc831da5d9f1d9b0a8582daa4d9f179105088b82a559f0801044e874a415320c769667c26d43b6a156d05f04e33e142239f29467c530c101a16229067c76d429761f4697a7c221c15761e6693a7c54cc3dba280304b34cd3e193a0ca70b53852ec3d760c2704a387b742baa083490a7cf3cc3b693e4f840685ed25c9f0c0106048754416a209370e9b8a63c4b0235c49627c76ec2acd344f84048599458661f611cdd8324465962c851b9985a9411113b8f8604874c4531e09710fc4877842ada0b4892c7c52ec184e3c3894c7c799417e209150af84fa3e3cca1d4512e94da3e3de21e410eea828b2551f0c010b068c23c7aca09350f1a8249c12aa1dd51e8c4c23e7e1e1e649047c29642e713f0f8b238e92c297615151c054ec3e3cca14c51d254cc3e2c8e14bb06138599c78023c389287c5994166a217b17078291461f635f69707c7994193a17ff0597822bc2e5e0a2f0abb820bc3fce09d70f178753c151e152f0fdc85314180633e91e9e8b79c436e2429042c855a47a2d35f78bff8ab5c128224b71f7b8d59c107d3ef78f3285ffc41ee0c5704db8243c17de099f0b278273c298a15b916f387e643fd222e6907bc30243cca0c9d05a98ba5c52ae1fb90a6289edc2f8a0825048b853dc16de15ef060f853bc2e9e30770bf487754485208070f03852ec3b761f0706138751c2e72390b0b1a4c1de18021e41045d852ec2c8e236493dbcf15c18020c9d1adb822a43dce3dc71f834d6de536e280b0fcb8b41a536f095718dbce92c46c921b786008cfa45cd235969b5bc30242c8e15470a5d826ec2ef61d7b0fc4824c42be124b78600830243cca0c9d05a98e95c784e0c030afe82bf4131e1d8f05278253c14ee2b8b06478579c39ae1edd06138289c2c4e09270a5d82aec3d761dbb0f3d8591c3ace15fb05e382e9c11f609670add8e28478021e4119f4875c43baa08150ea2857c412621f890e888ab842d2615330516879342c9a0c4d061a82f0c2b652ad784008f35c6af63e729e6bcb95c174608090b328754c3ffe14e105128c55c1516098b0bf98782c2a960bdb0eb58566c13a609e50639876947e41295784c78f89a62af08010fc887f0417212e5784008db9c3f8222569d2bc5ffc107e0c0304274895e3f6a2d169e2bc300418120c9d04ca856542e2e1d1f0b1a8591c2a8e14bb04dd85dec3af638a111cbc7fc42fe2093112504d65e3c822597845d85aec29761ebb0f3d823ec50f12e97860087994193a0c41052085adc2f6e1d370e6b85b5c298a329d0f3d825ec3af614bb055d826ec184e228b0b038555448523d178ff487b725a2f08090b328754c3ffe14e1051282e441516168b04c58a22c2fe6080b0f05821a42a96162b0e7582f6c3a561f6b0f75875ac18b2153519558295413ca1cb504e9829b43b4a088896f3c7994100e1607172c852ec13761e29045d85dec55cd36e7844e8809c153a26669573c75ec7b1532e78f3c8321245cf1e65064e85ffc157e0c5704db8243c17de099f041f82cfc2c9e0adf0a6285b5467d23a4b19344f59e3a8e1dbb0f034d59e18120b5304d6876b4159e216786068530c2daa2e5d11b24999e2cca1fff19938d69c29c20a251e5c82a2c2d1617f3040585aac39d61d8b05d587dac3dd616790a9a8295439f21cb5053687f426b4f16650fff8284411aa1791054585a2c131617f304058782c2c561deb05ed874ac3ed61eeb0b1d8566c18b214e1051289f9439b20b1d0b9a855d2764f0c851083879ea664f16650fff828947972168b1e618202c18da1e830b1d852ca7c4f1e650ec78293c129e0a770647876e450152227840882222784f17ff062b826dc17de083f0b2785ff4750d2027946385fcc15163cb89be3c59943aa609650f1285c14478f17e304e94f71e12e20c0106048327446ca16470aa38751c297609bb0edd85dec3af61e071c5087e2448521ff10654824c43a3e2ce49463c2024113a1fff0aa587b2c2d561ceb0ef582e6c17b6165d132382844102215350444829b411c21f910b458202c3dd63d869323c22743ffe17910b4587a2c1316080b05058782c3b160bab0f75858ec13b61d6b0acd8f01c2a6a35870536823847b0f1cb50fee85ad26b0f0809044487f447c0e1679043482be27d0f14bb0f834ba1e181a36879e9e8cfa45b893a878f32832742ffe0abf04878267c167e164f056f8531413fa33e90f6e4fc1e3cca14c5042c8b9642c0e1e2904dd875ec2fe13d078a5d8201a5a0f1e650e6f8293c298a3d3d11b24c41e100e21078a5d8761a7c0f16650ea987ffc2d4a1db104f287b243c4a2df09e03c20243aa61fff14fd87e4c67f608890f7682c7418da09d305d985f8c2cf22a7a99fdc59943aa61fff053685894163a3b3919784a7ee113a1fff0bee8577417ba267b0404859943ffe08890fe887bb415f216f90b3c825943b621ec8987dc79942ffe1d2305878207c173e163f0f9f872fc3c9e3d7b8fdc8b5ee1806280a9abdc20042d020ba105f985fcc2e15)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b618400820243ffe0889043687d843e3a159105fa858842a214d61847d873ec3d761dbb0b138559c904159618400859943cca1fff0f458262c14161e0b06158276c3ad6159b04cc87a6418a60a530ad485a042a421e210e7485ba42d9e1faf048985e94d0c20c2504f282e9415da1d1d0b8687b32d0c3369f118097e82e0c31fff0bd6853842fea36ef2dd057e86e24238a10bbd873ec29761dbb06539ee862ace35d8add0c7ffc2fea3cb8a5d0c59943cca1db90b679ac04124a1f610e6c874ac1016168b0415825ac2b221e99051c82792934308010404859943cca0a8b0fe5854ac3cd616db04cc87a6418a60a530f54856a411d215e304d19c8842d021ff306058202c141617cb045582d2ca1421db90b679548412ca09252510874e2a1430809060485994aa420c25049285d64111215910ba487f842c2216cf3590c530c6c5e1f890f1885fe4130e15870a5d82aec1176097b1365554861012166504f2873642c0a1f6119d0877a2e2431e651b4f87c5446021f870623852ec137616670f538d762cc4308090b32828e413ca09252510c5844111172218f32873a42dd216cf0fd7970862f4a6c2185b88b4fc130a14bb05c3879ec15761cbb0fbd89b2a904323011aec5c086120e1f0710475808610121fff0e8e82bb411121f610ac85df06117615bb0a5d876ec194e092711808548a97830801040485994113a1d530fff9250413321e990ad4933042fe61e6b0b4d85b6c697e0c530529859743b46179b0fcd8316c10160a0b0a858272c16961fdb04858274c2d021fb30bd9878842c4209e50e8e87b242c920888a660c2004113a1d5305f98786c11360b9b0b40859742a421e21059185c8c3e4614d31a5f857343db609db04058282c3b161f6b050d8266c8a824341062a58d0639761e40a1a0c20243ffe17ad0f8e8747494021df50504857b28a831fff04c682e3410da17d0a4a0c22743f960a2b0bf98782c173615db1a5f859729c8317a30ed48294c5afe0998a320d110410017a41862d85a042a16090aa520c2274fb0217f305f98552c49de1e4b04a58782c2a160a2b0eed91e02888309990f4c856a413d21680a420c22742dde17ef180a879ac2ad65f818bf98282c17360c2b04ed859748f034d810f4c5ee062f460a5335c0c5b6c3bb617f30a8582fcc2a965d00bec0c22742db621df26c0c76f418a575818e8e859747bbe169aa2c0c2274990217f3062585b6c697e165d0fcd8316c1416150b2e405ba06113a17ff10d75da063d161590ab40c22ac2a7166818404859943fe60c0b04058282c11560b4b044485844134a0b38ae40c2d2c121624eea640c227417e6154b05cd893bc2cba094b1a5f8542c3bb57081844d8326c2fe6080b062587fcc3a9624eea780c20343e860c22ab80cbcfc19396701962f874728e035b010b4987f32b6031f7104165ac06101216650aa587cac111209a50b08874e2ba03094b12775b4063aa60bdb0e9d829cc13a565018ad28274a8a0308090ea98771411b16901840094404113971018bff896baa2030a950f4a825bc163e3cc0af00c530c3e716e018ac8858443bd176018bec85362ac030bf3048585fcc2a161fcb062d8e7fa940316db0f6d85fcc101617eb0ec58286c6f7e17d10ec65d006193a166704b3852ec3d761f470fe38549c194e16270b11859f43dba1d690f9e853d4181209b50eda8752463fd3dff84ea879025bff0c9d0eb48abfa4bff21cf10174e7fe2cca09b910974c7fe16a61fff040e87acc2ed936ff8bf58786c121a09cc957fc7b743daa0a34917fcbdcc2ef53cff84b387aec68123c48927fcd024769138ff9ae2896043fe130ff864e82d4c3e860b4313a74ddfe10121d530fff87c242c1208d318bf4f5fe3f4a1f8896bfcad441455357f860083274132a1d950eda4c5fe602a096b05b58202c2a16171b0ecd879b43e39327f8bc8889fe3ffe0a8b04c585fcc3c16154b0acd8be642e39207f96f3821627f7f1f830b068548a6f7f089d0ea987c8c2a192bbf8eb082222677f08010b788d6fc2e821d909adfc20242de20af10a6887d24111121bf8fff87a2c133634189b5fc2004101216f105788d77c14423c2e9e5fc7c74617e171c9a5fc22743aa60b230b918214a617f1fff043687eb458bd2f3f8f6e8dcfe184e16270a5d87aec194e09671e008788a5a7f1e6505438761c130a158504a2879e2427f1eb104444f8fe113a0a9f05cf859724c7f089d0e9185cfc2cb9323f8a5d8241c3e0e0a59045c4d0fe150e1d870f3c82a12507f16650b5c826a471153fdf8b3287ffc2c4a0a6d05708792257bf17fb0ec38746413093ddf8bf982e6a5bbf1679047c4d77e2de22d2f05784e77e174609d294efc2d4c780224f290efc59943f9616b90f4c4db7e3ffe16db1b2f8276a55bf1d530fff85eb43e3a169b04cd85fcc14160bdb04ed8837e18a60a5317afc778c6ebf1da304e949d7e2fe23b5f9e2e8de0256bf3c011fc04cd7e3ffe14ed0faa85b325abf0c270493852ec3b762d7c94afc327416a617030f818588a5cbf3c2711734d97e2fe60a0b04cd87c742e3a0a6d06368b17e10121d530fff8552c17b63df0982fcf41c1175205f840487e442f2208e1056482222773f1fff0f8e8aba42e39239f862982fcc2fe616da9acfc7ffc17e60c0b0bf98282c1516169b05a58b0626d3f1e6506138589c29761ebb0fc3823ec593f38a10f8a4d27e2a6a169b0bf9873aa513f0c9d05a9824f42d6616e2978fc599c2ace14bb0edd879ec39f638a10ef84f47e10121d530fff82e6c3f3617f3050585a6c16961fdb1b0fc7c742e3a0a6d06368f7c2643f17f50fff4887e6b5e1d869e0fc9abc2cc92c1f84dc85992683f0809060487ffc175a0a6d05a4822245fdf17490fc44dfbe3bda1f7293f7c538458653bef8f3282b142aa533ef8a708d66a47df14e1191d4f7be2fea1f1696f7c7ffc2fea0a5e92f7c7ffc2fea0b8e94f7cfa1c194d31ef96b78c4f243df16bb1f77c81cc78012eef8fa5893ba6ddf168b192085ad275df169b04cd85fcc1416) (ReplayFast.packedGroup 6 0xa0b0ab55b4a63b520998a694c22743aa61fff0b998568ceb0179298400820242db61ddb0bf98542c17e6154b04a5822242de20af13b14c53447bb15629844e8754c3f960a2b0bf98782c17360bdb0aed8274c14a60c530ad187f8c2cb94c2985fa8c9fae8531d5304e982f6c2fe608db0b6d8258c14a5482984cc876a41002089d04cc87a642b520ae90e7491722ef930c0b061587e6c13321da934e456f26113a1d530b4182ccc2cba08130fc950f261002089d04cc87a642b521da90f7485ba48b937a410b2e5e72611861738ace4c950c2cc969c9844e919042cb971c98400820242cca089d0ea985ffc3ffe1e59272091644ba921d290b948739c16ae15011017823c43f96082b0615828ac2fe6080b05058782c2f16154b0f6582f6c3a56155b0ab58266c2bb60c5305298768c13a60be30bf187ecc2f660a7104f2874742e3a09250bd68222413061ec9054885362ba930801040485994113a1fff28848320414a215090a7385d5c2fae0c370b9b872dc3b6e09010f049a424cd1240490bf98222c18d60b9b05ed874ec2cba571104cc87a643b7a1ee90ade82ba418a609db050587a2c2ad609e5212885d6414e616ed0a8885642809316650f32822743aa61fff0fe5879ac2db609990f4c8279418a60a530f54826a411d20c250a928578c3b7a09a30f6b85974f9221f450fcd85eb414161e370fed8274c2fc617b30aeb85c7416e215f506049e2c43cc96689844e8754c194a44890bf987f2c2db61e9906298294c3b7a1fb30ed1932262cba09d30fcd8282c3fb544898f32822743aa61fff063582e6c2cba5711141f87a643dae08e90f7482ba42bae0ba5056b8251418e61db90e8e85c742f5a15f50f1b82dc4298670210a5d879ecf21268610b8a85fc2f2131e65050a85fc2d213089d0b4d97e04133551098400822743aa61fff3b2882254192a1e950a8b82c5c146e0af70eb785c7c193e1d9f0b00874043b3a7f5104d18768c10c60c2f2d38953c4d3e26ff10e8e85a6c133617f3050582f6c13b609d32ff8c7ecc18a56ff184048754c18e609d305ed85f6c187617f304058542c15161fcb060d85b6c2f961f4b0f4c8563418a608890b02831243bd259f1851c85642d3e316650ea987ffce5e21d1d2b788314c2f6609d31b5a8964c17b556f18b3285b6c13b617f305058b17c2ad62ad4b978c20242cca169b0ecd85fcc2a16154b05b58ab54111154f18404859943aa61fff05049b9c492e217f305e587cac17b62c5f04e9874743d36099b0ecd8202c1416150b0ec58286c2c960c2b04ed82dac2b1a09990f4c8314c13ca17d105d985f8c12b20af10ef487d243a7149718fff8562c1836169b0ac6874744ef217d0b738c20242cca1d530fff85b243b4a3f230e8e569c62cca1e650ea987ffc10da17ad0b468787cf36209d31edc82f6c2fb617490bf98202c15161fcb0f3585b6c139617cb04cc87a6418a61ea9047487d14f762160504d2877a2f76316650fff82794184a175921d8828743f2143b1860487994dc0214e90f0287d3c3d921db90ff09ac82f36308090604859943cca1d530fff9574418a615e30bd987ecc17c60bb30bf187abc128a50b104448552c2fe61fcb0f3585a6c13321e9904f285c743d5208e90612857d416e278b1b61082f942fca1fe50fd2980c2a16316650f3287ffc2e9241310f4c87f2c18560a2b0bf98282c3c16178b0f65855ac13361e4b04f285c742de20c250afa829c416e21ec90b0887d3c3b7217a536109a1842c323c011ea88bc7a826308e93918826643f960a2b0bf98782c2f161ecb05e5874ec3c9643d10ef45c8c6181216650f3287ffc3d5277d10bf9879ac2d3609e50b8e830942bea0b71361082f942fca1fe53018d1d843f121e310bfc877c49fa3363d0ac35df462cca178b0f6582f2c3a761de926e8827942ad60a0b0b2590f462de20a713c6885f643d914dd184ac9ac02eba30b830ad955746101216650b6d8276c2bb61ddb0bf98282c3c16150b0bc58552c3d960bcb0b5587eac3a7630bf0f45855ac1456094b0444829e413321e990b788769413ca09590bac9e3442fc61d050fa485642f1a31d530ef49c34417666b00b868da40414e60a710b1c87b22fea308090b328754c3ffe0a530b6d87b6c13b615db0eed85fcc10160a0b0f058542c2a960bdb0ec58286c3d16156b05158252c131a0999043687eb41352088904e9915043b4a0af104f287d242eb21590bb28c20041012089d3a2895c443d326b110ede87e8410c25e910629509462cca1d5304e982e942a4a09e4ba28c20041012089d0ea9925042cba09990f4c82e6c2f361f9b04d485fcc10160a0b062585b6c2f9608ab0fed8314c14a67c910ed185a3413a616f10fd982ecc2fc64bc10430831843c021d390ef451646113a0c5d052e8295c2b6e159d24a091604133209a925e057a4613b60a0b3b4053a4618aa0b7905c655a46101216650fff821b43f5a30bf04448c6643b4a6d00b148cf00490414291862485f42f923089d0ea987ffc18a60a530bd18768c2cba0b9b0fcd85fcc1416169b0fed8cea43a394091844e879648a22099d0ace9ac44ae230a2b31888782c3b4615db05295ac46113a1e992320876f4473d63118ea987f2c145617f30f0582f6c2bb609d30ef18314a8a231e65044e8754c2ffe4bc10bce8780c120615030e8182c0c2f2e0ab70507827bc153e0bdf0e9f85cfc39a61d2f0fa2926842fe60bf304458552c2d561fab06358786c39b60a7925d09c044e0c2080d0f2f5c04610020c010f329c1843cbe7ce10b4085f04f3c216151e008599c12ce14bb0f5d8261c2c8e09a70b5d8589c3c821531118082554146a7401144f8b7fc2ff179e18404830243cca596123b095384194a46e10444821243ec21f890ac883194182216cea370c20243cca0a09358085b3c2f4a1faf0b74876c412097ce18ad482d84133214d93a70cf154105554e1860487994d0c20c2505928bfbc101208890fb0873642b221d2b0405820ac12d61e9b0f4c99884b6c147618bbd8fa249ac1)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89313458254a920b08010b32879943ffe48052c0285a04b742168b0f458262c10160a0b0f0582eac18561d6b1e5787a6413ca1fcf047485ba439d20af3055782d3c143e0b453c02c224cb84158058fd485d8455d548058b32822743ffe0bf30b0585fcc3c161fcb0f358306c1036099904f28b4e4147a163d05798287cccd263f9befc85eb413197df99f69823babbf328f311395b7e6297a0938a6fcc3274194e0aa70a5d82aec184e1d27247c87b7293f3089d0ed4826642bba08d8a0fcc52ec2f760aa0af7cc56a416c21f58a77cc7844111176f98e7485a02adf326c31b9459be610120bf3060585fcc14160c4b05a5993e2a5f308010b7882bc43da23dd8ae7cc329c2d4e14bb0f5d8309ce6f164f98b7882bc43d620ad104445a3e63b520a98a47cc79543b061f632abc583e616c20ad8a07cc22ec2d7614bb0f5d8329c12ce35d8abbcd2a646e5214bb0b338d7642d4e1ebb39bcc281ca6f324292f548216286f30c010f2a855a4cdb20a34a6bcc300458060c9caabcc27743e7a1ea938805e5e63cca5bb928bc905e4158a1fb6a8bcc7994158a1556a0bcd79e4ccd20a1eaf3cc7994c4f21f0f0e629dce2acf3092320d48548a8cf30c01064e8329c2d4e14bb0f5d822ecbf7162798f3282b147ffa1f450ea287afc117e0caf0f37967246e6639593dcc82f6c107617f30f05854ac12565258afdcc309c128e09350f1a8795412aa1edd05ea87902b77375390eab8277c143e15570b0f821dc3f6e1ebf045f8e56417b60c3b0bf98542c1516169b0fa59c6e293733a4b110e5c6e616a660b90baf91d8471423cff2b5c93ae612462a810a9155ae6194e16a70a5d87aec184e0947142e52ae6b5b20b52b95cd12e4a5731523065385a9c401214bb0f5d8dcfc2cce086724ac592e6577e1680a25ccb8843b060b83187f8248a91731f9105b087d84715d60b98fff85eb42fea205f0a8e5bce62cce16a71ab05dce6101e150f2ce4880ba8e735439064e5ece6193a08bb0add9df0429761dbb065385e9c124e09230aa9910e412a5753986048327416a646d90b6282f142f8a1fc50b0b8245c2fae08370fbb827bc103e17d31cac8dccc2fb61fdb04058282c10d609ab3c1c9a364c4730c9d0aa98254caeb209470f5d85a9ca87309230a91910e614fa3d6ebc1cc3004193a0c2705138249c29760abb0edd8201c130e164704d385e9c170e15bb049a878d42aa60953059e8578c13c61579053c9bb64131e49d90b579e7643c820ca1045083212f3b30c010ee09a7662a6209f8a4ecc2004180215050b74877542d0209410f205bb6618022429042c879a4cdb30ca10f2051b6616a654d92d6cc309c2c4e14bb0f5d8329c2f4e09673e6cc248c2a46155304a985acc478154d9864e90564297616673fac9a36610ce0c670f5d826ec2d4e154711645fd662aa60953179095d6474660922abacc3274126a66590f1a5ed66eab20c00adacc3004184e162719e48a522a6b30c0120ac852ec2ef616671c5092564eab30c6705338842413761dbb0aa382dec50114959864e82d4c2aa67a5904a950566193a16470bd3824d43c6a155304a999966167a097d0f6e5e9663ec60b6319b05a9662df216e905e885a02a4b3089d04d48ab0ce2020c590aee8f07a98b31e650bff9a164136e083f0b5f82b144f056859b02c875bc2e3e43e90fcf58166df3216c50e7790fa4143d6f998f3294e6413de0bdf045f82b14fbd17b99840087a64133216e905d485a02a7331e653acc829442fae17370fdb82b147da57599b90c9f2643aae15570b0f854fc10ee1f0f0f5f8dccc6d0e5e9919658553abd3314c50f325ba66100216a1250c5da66180208070b2387e64126a1e350650880e2953308bb0add852ec3b7609271b945f26616a657190f4b8565c116e0bf70b1f82f4c89d2373304918548cccd25f190a5d984646596084eaf8cc22ec184e2a6113fc8e4e2ae3363190bd08239c14ae44e91cac82f6c2fe6152b347458c663cca0b5318798245c106e1f77040f85f4c6e6644e90562924646596098ea48cc248c2a4649e9308cc3004193a08070b2387c9c10b21f991ae2878d43a7a1e7d06508840410854a1984d085a02e4330c01060487994d7d21d510fa8856243b120c89043b82b1488330b530fff82074ad5209230a91889cc2f4e1fa70a5d82aec184e166704e38209c6bb226730ba6826cc3ed96be9a8f48795c103e163f3cf487afa87d366693ef4d5aa4124622730bd38319c297609bb0613986a2f3d31e6505628fc4c760549e98a5d8309ccf5151e986048e56417b6083b0bf98782c1516152b04959b3a4171217890eab999a4ad520923113985e9c29760c270b338fe02d9d30801040497da43f4208610ac8513a6194e14bb045d9c3a2d1d315232474c320cf15170e9865385a9c29761ebb06139a1a2bed31e65353495da4158a153eabb4c7994ccd2161f0f8787d143a8a3ffd0657879bcdcd265690a5d8309c7272796904a38a8f42a45656986008591c8cd179699c9c8591c128e14bb0f5d8599c2d4e09231240979a655860bceb734ddf04190609a915618b8baccd30ac50f32519a6126a1e350eaa8f7fad4d347a922348309c124e14bb0edd8591c2b760c012634c24d43c6a1d553234c77543c814469a7d48587ca0d27068b434c251c727148698f5882bc2e0d337d91c9c541a6117616bb0a5d87aec194e09671fc053ea6cf5216a70f5d8d74acf5349a9049151ea62a7e7ba995e98248c93520c0106138249c29761dbb0f3d8591c2f4e15bb0aa9824d43c6a1d550aa68790411420bf0a4d4ca98418ce09bb30d4c551c5b8941a985c18760c61fd5ea98600832743cd20969102c55aa65c42251d10048dcfaf553089d0a748ab0c15320a790bee8541485531cbd0b2e5f2a6193a166704b3852ec3d760ca70b13890842a4578a98400820243f420c610e6c5c2a62cca1d5304b587b6cbfe209e4af94d8ca43d1d6f29844e82f6c3fb617f3050587f2c3f3677c90f4c826643bce532985748db92c6530a17180a9df24ba53) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4335850587e6afa6b089d0ea98240c16067c34ba9ac2ba42cb955358ede85972ca6b177b0e7d852ec3b7609870ab3857e416c61532b09ad0b5418454135848c82612fc6b1fff040e85db417c217b4bb1acccec2d35563584048754ca46a1ffebd1ada8d410115a358f3895d52d46b154b0f6587b24111152358e7682bb451d1423586538788af86b1d2f1ab99cc54e9c20998ba1ada424af2954358ad283162c86b0a2504f2510d610121fff0e8e82bb439da08891b5a8574439c21e48bfeac27cc2de61532b7eac2c349c824bd53a2892904812147d58f3287c543bf2088504bc52f5610121665044e87ffc144a77c904d48282c13320b4b0ae5855ac13361fdb0fe5820acb39256d50bf98202c11120b9b05d5821b42cba6b550e8e55b5610121fff0464873242d926d550e8e52b56188614c30e9c8779ac5ab4a55369450b56193a0b530ec182e0c4e9d4cd5840487ffc17361f9b0bf98282c2d360b4b250a87472e1ab08090b3282e6c3f3617f30505879ac16962ba0bbaacc3fcae0157558ff685f22ceab088923aac2494f6ab086d0f2456d563b061522b5aac59943aa616250ee8827942df20c7305318c662daab08090b328754c3ffe0a1d043687eb47ae60888b4aac59943aa609d30f3687a942c4a09e4bf2ac2224bcab1cc90464874829cab3d390b325d956101216650ea98274c3cda1fb30b248279294ab08090b328754c3ffe1fcb0415830ac145617f304058282c3c160bdb0b8d855ac133615db05298314c2b4609d30bd987ecc3a3a09e50b24879b2af2b08090b328754c3ffe1fcb0615828ac928217f305058782cc622089b0ab58576c2ea60a532b14916563e66173304f287474932b16c90af65c65618e609d2a8cac224c16e2162d3f4acb6bc12a55e9585b8877c2dd2b1e6505628594aed2b53150f3255a563da216f105c68cd4414955a958fff821b415a21d8cb94ac554c8e720952b14ac7ffc17e60c0b0bf98282c2d3674958fed87c74f42a171ca24ac7ffc17361f9b0bf98282c2d361fdb304ac7c742e3a08090ea987ffc39da0aed144c55c566bd22d3eb38ac554c2e9a1fa7055d8271ad62b1e65258ac2b1472a1731584d48f07aa62b0ac5313258c5610120bf3060585fcc14160a8b05a587e445a321790a28ac329c2d4e14bb0f5d8599c10ce3950a88ac20243f2217910eb093be2bc2b08090ea987ffc72b2361eab0ac7e6c7a3e461585058d42af42b08090ea98cfc43ffd4a1584f682222e42b1fff1cac87c743ffe39591e4c85c72d82b21bf0f8e5305615162b73113f550563ffe08e1053685ad2f02b08090b32879943aa61f090b6287b14138a15c50ee28785c17ae1fd70bbb825bc39de16ef0f7785fbc3fde1609046982b4cf04a0b3534f2876142c8a0845050f87f3c3be6080d2cf2d6d64a6b169e58f32822749f4a5865050f877ccd8ca1e150edc82d3c85ca0bf30ff985fcc10161fcb0a95822ac93f26e810b5e9b7e285cb16650fff9b994daca09e50f0e8587481ca5ef90ad4874ac1016082b054c853a4b20a0aaea072c20042d021ce90608878e43e5617f30ac585dac183608db3d929c40418aa09a90f31823c4fbf217d10bc65b5961002089d0f35825ac2ad617f304058282c3e561d2b061597be493f216813740873a4dbf16e658400969942d025ef905b0874ac78821f90ad32c73a41822179110b9878e2a4cb323f065358996ad524ab90491977e46bb16c658b06999a4e8cb7fa50b339f2a42976171312f4561962cca1fff05799609413ca399305cd501964b1e1646bfd2d2ae472a22003241053e962cca1e65044e98494da4a0a1f0ef9999a42c1a6ca528d282fcc121617f30a8587f2c3cd60c5b0f4c827942cba0ae905a7876e4ba4949a58add8980481f151a58b3299a94ad4a69c905cd85fcc3cd67d24bb52c309c3db956a5a99285992cd4b08010f32876e4169e77c9050582cac19565ef90b40873a418221e38b652c7994113a17ff0fff82a748e4a7b250bf987cac16b66b250edc82d3c17ea77c90ed48250c14161d39059582a443eb14725a0929ac92f64b1fcb0a95927e2d64b16650ed482664a64b0c2b0505855acfa4b09e52e92d3164ea716d258b3287ffc15e609e50f35855ac2fe60a0b05cd830ac13b668251097584962c1a6224a092c20043cca1db905a79df2490520a0b0fe587a2c165617f30bc897be417e65225860885a02c44b1e652a128287c3be60ac5236c96d6443d954258b3287ffc15e65f28bc12d17142edd5825971e82272d04b089d2420828f414a550258b3287994113a1fff0579827943cd6096b0ab587d143a8a17f304058282c3f9e0aaf05f982e6c17560c2b1e578bad4f7314dc58b3287ffc13ca2ecf0f8e517162cca1e650fff85fd4e98a1d850bc285914155e0a1f0ef996412dd8b0c090f328224c16e209530bd38219c14ce14bb0f5d876ec2ef6084705bd8e2843be21f150f188f5fae98b1e650fff85334c48a60c50ef985454143e1d2d179e823bac18b67452dd085a2c3d16080b0505874ac185649f8b3a2df514b7420801054585a2c2fe6080b05f9874ac868b5ef90b405f5162cca1e65044e87ffcb7420a8b0f458262c2fe60a0b0f0587cac3f560b9b0615875ac2cba09e504f482bcc3d320a1f0a5e872f41272150505a782abc3b720b452bc2589163cca089d2a429bc14e70a5ba1054585fcc3e561fab05cd859743efa16bd0a5e872f4143e09390a82999a4169e0aaf0edc95e16112609530bd38219c29761ebb06139bce2e70b0801044e87ffc2fba15dd0eee823f417ba0a1f333495a14dd0a1f910bb085a0417e6160b0bf98782c1836081b169c98fe2dd0b168b0405874ac8a0156858f3296e842d161e8b04058282c17560c2b1e5782a643f9e08e90b74873a4155e780505a7552163cca15152242c5c54780258858b338259c2ace14bb0f5d876ec3cf616bb0e7d8f62ade0b49052dd0859943cca089d0fff82a2c3d16098b0bf98282c3c160b9b0615875ac2cba1e9904f287ba415e60aaf050f82d14b20b) (ReplayFast.packedGroup 6 0x17611c575c47617b20c58a88ec2274b04a212f39968314c3d320a3d2a9a5d8762cca1ee10492879228c3b17f305058552cd43b099b2e7a528761002080924349d8a41111421d844e826643d327b990bd4953b2e83b416d3b76550761632641d8a6185ce2883b66ed0b325e0763cca17a70433852ec3d76177b04238b27a803b4bed37f682854dbd96fedb6f6879942fca38a11b4f8b8728fdb0c9d0aa98254c3ec63420a5f6c79ec16f614bb0edd8309c2cce0a671ca85b7b6402217f10eb88ac4462a23950a2f6c309c2c4e09270a5d87aec3b761e7b30f6c23ec2b76244abf76d67246e667b98b776c224c16e21684bb76c54cc3a2650f4b376c2a2c131617f30f0582f6c3ad62e42b976c5ae42cc952ed840087e442f220c112e76c2d842d016ced8b3287a942d4a58ecaa76c242c3dd2150b062d85972b1db08090fff87f2c185617f305058552c11361e8b04cd822242f221f910524989b4163a0a110af65adb63ec217910e6482222a6db08011b999672413321e9905d49dbe29adb1665145987ffaaadb16650bc2821142f9d796d847182cc48faa1e52a4b6de7242a65716d8b3282894b39243c8a0b6c25b43ac675d0af36c30243cca0a650432890baacdb09ed058e599b64b961f3104665e9b618020c9d0fcc821643fd217e91aac589b61002080905f98552cc9716c6d864e824f42a7a3ab2aa36d13a412465f190a5d8591cd0db09350eaa978b2e0db1edd0633879f4137616070fcc57eb6180270e933d48309c29761647263451eb6135617ab1fc956eb618020c090ba88e83413ad53ad860482d4c3d5a15ad0a978238cce294dad860083274132a15950517820d411c6154719c68554ae35b1fd90a6c546b6b3e20a98b0d6c5b5446ca68ad0f2385d5415760a46bb56c238c2aa63c0d05fc51ab63cca0ac5236c56ab6a55a159b0f058262ce95952ad8fff972b42fea34932f0a572b62a9617f305459d2b6643e3772aa56c20242de20af1056888a62b15b159b2f0a5a2b616a608350b238251c2a8e14bb0f5d826ec2cce16a706338548c12463bef0fa188702b65b1fff0bfa964b2965b210705425ccb63f3609db249658cb62ef608fb0e7d852ec3d761dbb06538589c2ace2b5ea296c5aec7dde2098ac96cdb7c7a3e492dac128294ae25b26e51c9c544b62cca17ff0f1c9c8b42a715e2d8600878d4584a09d51400558b6180231a10604518b674961e34bd16c3004193a09950aca828d2e45b15a504a1548b62cca15250f41852caf85b1ff127e8827e2d85b1ef7160f955342cca1fff05149a734a99a08090b32822743aa61fff30e68cb2c17e61ff306058242c2fe6080b05058542c3cd6169b0b6d829ac3fb60c5b05298314c2cba1de304098274c84a21f330b99827942d921d1cb4e6d609418b6150b04858cb2ac39b54cd044e823c4659615a105f98302c121617f305058542c2b1608cb0b6d87f6c18b60a5306299f336f69a165cae66c22743aa60b9b05ed95ed2a99b32cb3266c754c3ffe0bf3060585fcc14161e6b058d85a6c2db61fdb05298314c2b4617a304e99d9542f661d1cbda6c22743aa60ae90ef187af4633266810f998768c174617330fb0830c43c91554d8400820242cca1e650fff9d13429721db90f3b828a4b51a78f5367a8282cb04a1f7d0f4582d2c16560c5b24a08542c1216420d0492822242c2215910bac82d84edf20a98ba26c59942d725a8d050582d2c3c560b2b0ab58d7c4f1ea7f8d367a94232ff1b1e650bbe960943efa0c5b24a08542c12166d8d2b4685c547142177b0e7d852ec3b760ca70ab3983d2db1b08010404859943cca1f450ea2855dc16ee0a2504d48ab0c13ca0a99062c85a942dd21f590444873842d01568dac86879dc2986588d254656a363f3658253be452a363cca78f5284685df4b04a23730fcd8329c141614bb05a587c1c93ea15e50b9c562363cca1fe51e008bd3c2e71508d840485994113a1d533be49a424af2a43c93b288282cd622166b0ab587c6c3fb6165d353a82e6c2f3609e50bf98202c2db670a905298274c84a216c9269456436d9ea177d2c1282e6c3f36085b062d85fcc14161e0b0a8582a2c2a561dab058d82d2c3fb615ab04858d7c4841a0c2532065083610025865386a9b0363ec215910608820e48689640d8f329afd42be63c010b33852ec130e164704d397fd4581615f6affac5994161a16e30afc855dc144a09a904318ab0c7f256bf58b328799493ea14bb04c387e1c194e09a70f8a8548c194a586505129a9d42aee0b0d144f857e293eb08090604859943cca177b0b33983d4154e1ea7055d826ec2b0e0c470f8a83294b0ca09250512822242aee174918c0827e2b9eb6c150fff5b3d6ef920a0b05a58d7c4f1ea743524145e3d611fa4e41316a5a3d613e21f050efc5c3d6118e09b4a87ac7d0c6fdd60f5a75c82d4a81eb16650fff85494124a1e6d33805ddd6113a1d53054e8778c13a6742905ed87f6c187617f305058542c18960c0b17775b5d67d121e22a6bac22743aa6154b05a587d2c2fe60a0b0a8585b6c3f360c3b06298294cfceb0ba33bda579d6794a156ab73ac79ec2af614bb0f5d8309c2cce16a72f5a8ad7ad4eb16650ea985494124a09d30f3693352f8eb1ddb263a8542c12954c75a4349e4a2e8eb08650f8a82c943f121e712d1a827c42a624eb4b83ac30243cca1f150b4282c946f015fb58f32877cc10061652bbdac7e8caf6b09d30ef1859728f6b16650fc2829142cde2d9904575ced62ee220c0a9dac20242cca16db04ed85fcc1416154b0ab58d7c4574165b58ee087da28b6b1f47295a8231ab36b0c010ef082db4169215c11f27586d63fc60c52a0dac302412920be0af5ac32742dfa44b4a75ac300418121627049387aec3b7608fb0add8790416221f88a95ac52ec15760aa706138599c78020c9d0f118548c10fa44b58efe87b72f16b1d530fe5828ac2fe61e0b05ed8576c14a60c530bf18204c13a615a324a055cd63cca7fd505a951cd6113a1d5305298314c3f460ba30bf18204c9911))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x567d0eb28239415ca441caee1c7ffc2daa41c30a9f874b411be45c38b2a820d4b3871e47055d8231c138e15a730e1cdf3c136941c391b29fb0e2c8e15470a5d826ec184e0c6710f6988e28d871e652ea199d0cbe861d1530619d30aa58716470f238251c29760abb0f5d8309c4cc974c386008302459ca1d5105a895d0c4b021df0a461d2fb43be170c38b6a9030c106960c391b29030e2c8e200b14b257d0eacf240653a329dd0e8cf2574396058fa2ace870c010604879942e2a3c010b33852ec3cf63cff21a1c754416a21df0aea1c59943ffe7643047982bcc3aca08e505729c50c9c8642430f325c50e3cca4e430e8a9b90cfd3a0bb731415b90e3d7e7e9ca721d3164f2f17643a5ee95b74ff7a7c830505879949f06404330219f10cd47a42438edc9b60af8871e652b4185e443f221fe10ab09210cd1fa17150f79857ccdff948438f3287454162a6b82b021d93f42cc94043855b82edc39ae5efd043b53e0e3cca1df329c182adc176e5bbd0e8a9ae0e17ca0c150edc9160aa7071e65314185f94142a1d1534305b60e113a1d5304818540c16065ddca2c1d060c39ae16d72f7e94bb410ee4e3d3541874da830762832b419da0cbdfa52ed05e75da0ea5da0c8eab41d38f4fffa5efd391e85e3ab5072f73045d5aa0e2caa16d5236e8a59410696283adac8bb1285071ed50b7a5f20e16966a1cae41c7ffcda061e8b04c58282c3c16159b0b8e823b4c10641fd0a9f97bf4109d608385a99cc0c2a66452d0b338799c12ce14bb055d87aec100e16470e638589c55b17303860482d4c3b5a1e891ab3877645f996d038bc887e443fc2156137fe82d4cf406153322968599c12ce14bb0f5d877ec100e16470b1382164485232b921bc94de4c0797a0386008302416a61ead04d6876b4a00614bb040387d1c48520bb50ada82b0c12aa1ef529768731c159e0abb0bf498d02a00714c70f7a8530c80f97ffd8a9f9c8f413bd6ffd85a99eff4fdfa16650a9f963f4109d7bfd86008302416a645fd0a5d822ec298e16671e00826b43b5a08df057a8e3fc13aa3ae8a2fec302416a61f4720fe87ab43b5a08df0b2a856d283fb0b533f7ecf3fc2a655efd8b3285914a2394efd8bc887f84a5da1e7711b98a7bcbc015afd8f32853143b314afd840394974140d52fd860083274d1fa09950aca8227c106a74fd8b2394974128d64fd8f2787afc2c8a34beac7ec5914a67968fd860496ef4a6fa17890f2b90194acf24a5d065382a9c2d4e14bb055d87aec298e0c270b338231c140e6bbca9bec30243cca0b5337de87ab4135a15ad0ed6858fc2d12527d3f3e8213cacfa1e8b0505944742a7e0ac5343e5f9f63cca14c5254c97f7494fa567d8bc894bb43fc20acf0a619a4f446e54a7da71e9c9f6545a08dea93ec5994193a1d85343e859143f0a0a45042785ebc2a5e2d5f254c973e473d9687d8a9f924f48cf24e3d11b9901f6a5da0acebfdec5b6c8c3a09dab7ded19e4acf14fbd8bac82792ef7b6ddd044455ef6100217910fc882844b9d95bbd85db92af2d77b0c010604879948cf20a610b30825849d7a1d5730de82a5c9c7a71bd0a62890a44b7208ed22ae93772e37b15e72b5e94cf2c37b0c9d0b2a820d4429e1ed5121053af63cca0ac52a6c55af62cca1d850b22821143aae49590ff352af618020c090ea887d443b125679252e8329c154e16a70a5d82aec3d760c270b338271c2af61fff3a9e8735cc67a5b3d0b2a9da54169a1f4d043b82eb413463173399656cf63cca1d37258a821dca67b582538e458cf62cca1d850b228211410ee72b904eb5d4f63cca14c5194e594f6f16a421ca29ed60949ae9793da71e9c4f2b27b2f6f286e5a4f64df21ef4a49edeea411bd713d8bc887f84fc7a52ed0ba75f8f6298608b914f78248a9c7b1fff05458262c2fe61e0b0acd8f2fab47b0c0d351ed8cb4947b38a116725c8f67a7a5b591612588f6bfba40652b3c8329c154e16a72e7c852ec15761ebb061382fec140e2429042c940f686f2603d99ac87da412aa0a34afeecfefc194e16a70a5d87aec5a6567dd8f8e973742e397bdd85d58202c3db56bdda6b694bb297bb0b9b0fcd85fcc1416169b05a5973d2bbbb69dd0b675b776494a1664a6eec20243f223519040085e443f2208112e765a7762cca6315297682a2c2d1617f304059ac043a5624a4a76ec282c3d161790ab6ec7f2c8c3a0c2aa36ec2d4c184e0a270b13852ec15761ebb0eb387d9c12ce741cae6ece464e6396cdd842c97aa43f3174dd9b9082d4aa9bb1fff0f8e85c743f5a086d2b1a5a3761696099b0fed9f272a1bb1fff0f8e85c742dda675cafaec302c44026294a7aec5f7429f1775d8a5d8549aaebb0c190f6e59d763dda3db8a3aec2d4c184e16270a5d87aec194e096719408548a86bb1fff06258592c2fe60a0b05ed8266c72b23cbea2aec7ffc2a961f4b0bf98542c2d360c3b1cac85c7282bb080906258292c2fe6080b0aa585fac143608890a8696a52b4bb08071a1c8281a94bb17a704339497629761ebb0b3385a9cc1e95c5d85a98771c2cce278b0a9955176157a165cb22ec7f2c1856785d8bf98282c2a960bdb04cd97852a0bb1fa305d19733280bb1fff06369be72bf3b16ed05395be763d060ba30a595de7617e60c0b0bf98282c2d360b4b0fed97852973b1e65045288a92a73b087b0f7d8b292873b0c090f3282d4c2bca17e5043287e942a661f8905c1966d2b33b0801044e82ca42e5209390b3b586762d0e178719735fa762cca1fff0a79873cc3aca08e505729e4728d3b33bf1b5f85a02b53b0a8b04c585fcc3c16154b05ed962b2853b0be11f275f276c12a1ffeae4ec2bc4943a16f0a64ec5cc41691749da5f69b7b2a93b09250b32592763ffe0a8b04c585fcc3c162c5f0acd82c72a13b0ae112855827615060c630a595fc763fc6335eaf8ec20243ffe0a8b04c5910742fe61e0b0aa58566c111216c9058e5cc7610121fff05458262c883a17f30f058552c2b3608890b6485c728a3b17410b405e476883a48b8ac8ec7e445172) (ReplayFast.packedGroup 6 0xabb0f5d82a1c3b0e1dc70b7d8561c138e084735f987f94d016740b0a99879cc2ce6440b0fe6875c412e20b710f2087e2412f209f90efc85b04109a4c9cba05c2d4c39660ab304665102e16a61e730b39858b2d0170c01064e82d4c2aaa1d550f6e879043ae25bf304bc877e439c60a4d0a99879cc10595bf38549904d2d7e77df33cb694bcae7e7259719f487fc49fa26272bef9d68cc18021e650b068cfa44b2e33ed0ff88f4f46d4223010f3d825ec2af616350a5d82aec3d761d5505438771c2df6158704e382d9c108e1e410f8a875c482e552f38600830243cca0c9d05a985ffc167e6bb319f48965c67da1ff11e9e8da843cf6097b0abd852ec15761ebb05438771c2df6158704e382d9c108e1f152a39989cc82e61d7104b882dc43c821f8904bc9e76413f21df90b1a85b043ad21ce3264e87b742a66084d063e85dcc3f994173860482d4c80e615330e7191f542ff2162d05e487e243ada22a5050693274ccda5b32b139c3004193a15d50eea87b743c820ae31c6e551ce193a0b530b2a9becca0e615332f368e05480e550738e71825b41199407385a985dcc3ae6162cb7d9c300418121d7104b8879043f12156d0ef093272d7671e65064e8cfa44b2e33ed0ff88f4f46d4239390f3d825ec2af61d7b1e13852ec15761ebb04dd87c64168e14c70ee385bec17f6158705b3829ec108e17270f8a994ccf9661655061a857542c060ae30f1e85fe2f9670c0106048327416a61d350b6a830d42aaa1d550f6e8790410fa0c7d0eb885bd478160a2d0ee4854cc149a1f8d0fc492e742ff24c9d2d99c5b64a7396b33906d934cc65960bf33bce85fcc587a0a8b1c1582e429a6731ef161e8e0acb7456533860083024193a0c510428877243f1209e10af0879043ae21721061a855543dba0b69063e85fe4149a0a2cad19ccfa44b2e3d3d11808e4e2a4671e650bf2858a43c5238a11b4f85dec3ef608fb0e7d852ec15761ebb0edd879ec130e1647065382f1c3ece16870ab382fc4193a0b530bff875c416e2562d04bc9e76413f21df90eb48738caba617030f8182cfc181a1e22aae9c327416a61edd0a998324ca3a615d50ef687f32a3a70c9d0ee682f343ee6087d0b1a5bb4e2bb209d93b69c5b042ed156d38edd8299acda71791288a8c0baf5a7177b047d873ec29761ebb0edd8329c2c4e7ba0be69c79942a2a2f3cb669c59943ffe1fcb0415830acd9da17f304058282cb392171b04cd858943c4a1e6d162f82c72dea708090b3282894ef9209a905058266455d61e8b05a59adb4b3915353b92988fbac6a708010404859943f960c2b367685fcc141659c905f98552c3d161625044487e442f226153840885d842d017e53b6ba85deabca708090b329083412ca09250444858442b220b6131095a94ed9ea78f528465c94e3ffe1d2d38e45894e101216650ea985694134a09d30444874ccca260c8314ef5e14e3ffe152d2e4e5a14e113a09990f4c85ea4ea696053844e8218c13a208530b788204c18260c4b0525916042fe6080b05ee85fac143637bf05c658e4e101a56790653852ec184e5778a6c9c7d84efc57593840087a6c133625791d778202c1416455d0ec58592c8d396193844e85f7493f2711d054c5ba4e6b9e4e550f5a85d042fa166939fef822228d270c01064e9ec4c10b21f9917349124c297608bb0bfd9e9b49af21e410b8c877043afa1634a249c79943cf61ec70fe387fc43c5216291af6958b281270b313d8994de4117616bb0a5d87aec3cf608fb31895ec4e100e16070a5d826ec2ef61d7b3189ce2843fe14313a00e87992fa27089d0fca8777413194d13956f9f242ea270a1912145544e2caa240ab289c5994124a1f6136ee9b84c13c949138b6a9030c3c6951138b3282a2c3cd6710127de85642dc2708390ac85384e17c609d2bb09ccc3c6df156138fff85fd4b53a1790bd09c754c14a60c530ed188f1ae4271da32b1a5484e98521ffeb109c20042d021ce939b15704e3ffe0bf5286e5304e113a1d5305f98302c121617f305058542c2db61fdb062d9609414a60c530bd18768caf694fe38bd185972efc716650fff82b448ea947e38400820242cca74632eb18ebbce10248e30b408304489c615910fb099b8c12ca152505ac9bb8c1112154b0ea585fcc10160c4b045582bc43c421e38b771c2ac44ef20af117ec9e8d2cdc71665397182694156209e52f3a82bc2e5c708090b3287ffc1112154b0bf9879ac13ca15a51edc9938e2bda1d1ca271c2a2c3d1617f305058b3ba91c708090b3287ffc16c21ed10b788312c1496164b0bf98202c1416154b0a6587a2c2b22161133aa5cd8e15321e390aac82564883a1590aeb1c20242cca1d530fff82fcc3fe60c0b0bf98202c14160a8b062585a6c2db608ab05a587f6c2de254ad05688747411121fad0b46826942c2209d304298dccc2b220bb305ac874e2b8c71fff2dd085fd4b53974638fff82fd412224c150bc85e18e2caa16d52961820d290c71e650a8a8f0042cce09670a5d87aec2d767698a7d1c53846b9657a3981a82e446476325b054556e8e9dba5a8cb5d1c2fcc2c1637330bf98782c3f961dab3880856ac755d4da3a2d183002eb47482104918230c8eb945a38f1a824d43baa3138b4d1ca02c3cca1e1530615468e399e1daf1561878bafd471e653991876143c2a15153651999a489465679233c859943ffe0ab7043b82bcc97ba56dd3fde94bf2d9471e6505629128c80ca77432b3c5128e18121e6505a9826b43b5a0bdf0b1f8213c2a7e567d054587a2c2fe60a0b0ea287d1417360c2b0bd7854bcb04a421cb991c30243cca0b530fff91b0c3d5a09ad0ad6876b4116e0bdf0b1f82f4c3fa6084f3d11823cc162a17150ef9854fcac461d2d046f85b548b855623a5ee95b74ff7a5c82bd11c59943ffe5dc32611854fc15e66223a5ee95b74ff7a7c83050597bf2984716650f3287ffc3d264bc30edc82b3ca5da7e9d0b6a82a2c2d16098b271e946542fe6080b0f0585ebc2a96171b0acd85e1481ea67dca5e1c5994d0fa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df30562830343cca0b5335d19c56c106a164704a38551c29761ebb04dd8599c2d4e0c670aa9918ec119e1db90a918248c2d663b8aa31dcab0c99b609af38a58747a94770c0d0f328327416a6703b065182a8c12ae17b704df877cc158a6e953c1dc5e9c2976177b1c509ed62e0770c010604879943ffe71db0ea882d443ea209890644821dc3be60ac535d19c56ca0b617f5049b9676c3a2a1db90ef885b5c3cf62ac30a5d9336c184e25690e9b5676ebe8644193a6d874dae3b71e65256d8755c3be60ac535d19c56cedb54edba9a596c6aedb71e65236c876e417ce2ac3266d8db4c152d4adba42d9f36c85b62a8f113250b6ee0b61e64be6dc79943a2a1e1516725336eeab6575aba6dc2024aeb61fcb0415830acb39217f304058282c2a961ecb05ed8532c133656d5044487d848c35575b840082a64507e099937408598c86b60a0b0bd59a9648f59435b8b32878ac1656156b30c982792eab716650ea987f2cb39234530bf98569414c6270ab8adc59943aca39592ce482f6c3fb6083b141f826642fe60a0b0f059ba042a561dab04d5824ac795e52590b3c5096ea5da0a8b0b4587a2c883a17f304058282c2c561d2b06159864c8c95485bbf4e9416ae0b71df323565416e1122589b264d96a6cdb355f9b8b328289413526f5335d195ef41516168b0f45910742fe6080b050585aac17560c2b141f9da6adb371e6528cd824dc10ee7ea30ef982b146b3e5f430edc98c542dad519b8f329a46cad36175f056291ab43a2a6282bb4dceabcdd01569b8b328289413526ba33f5156a6e3cca0c9d05a985c0c3e0616b70a5f877cc158a489b06115326e13525a8d2b008282c3d160b4b26ee5626ea6961fb52d8d5226e194e16a70a5d87aec2ef638a1127f57c6e3ffe092d0e968c8ec2ec208e1123796094f4355b1ba28d85994144a09a92dd08cfbc29c23b0b220e820e4134a2c85170a8cfd45f39451b8ea987ffc18da474ab48dc79942a2a711b8b8a8f3fc7801611b8a708c0d467e97e1b8b328289413524a1b2c329586e100a0a98b30dc23443be1461b8ee89a92af437217b3a568f24cd0a54a1b8b32828946531521b8bbe857f415fa1ffd064e82d4ce6d61d23065182a8c2d4617b70ee9826fce4a61edf0606973ac3cca4beb048a8e2847a7a1f7b055d82f1c85d6166f210e8f24c8ed54beb8f3287ffcb5d6166f210e994f41856092d050587a2c8ed616470f238551c749614bb055d826ec102a177b0ee385bec138e1d7b2b759cd2c16bd56eb860085954771e368f0fa656bae3cca1d451e81879ec29761dc72175c2dc42daa0a2cae75c30243cca1fff040e822ec297616470f6387f1c4b2e1d450b379087418560a0b0f4591dac3faa160d0ea687d342a921f6ca3b5c7ffcaa260b5f0bfa89b3ca6a5736b860083024cad61d5105a885adc46020c270a5d879ec531d656b864e82d4cc55617030f8187cfc297e72530e6f96eac181a1e6521d58e284d4d608bb0a5d8329c4b2e15150f115a9ae3cca0c0d37d5821bc843a0c2b050587a2c80d63d8b0a8a820543c460aa70b5382aec3d7616fb04a39832cb742095ea035c75ec137615472bd55beae3cca1d451e9e95eae3ffe6f530bfa9544c12bd5bab8b32879943aa61db90f679bca4cd9543ab8f3285dec29761e7b0653926ac3a2a1e150edc8f40c3d9e2ac30437526ae3cca7eab0b8a8788c2bea6f52bf55c7994ed56086f0ea28f40aed571e650fff90874ca7a092d19f6854543c4615f531a99b34ac557089d0ea988c04184e0a270b138249c29760abb0f5d876ec3cf60afb0efd82c1c2c8e0ca70ffd8221c398e0bc705d3823ec2a0e174704b3856ec8a560b230b9187afc3f2638a1209585b6c2bb60a6f0bf98782c17e60a2b3dcc514aead961e653c158e28482561e6f3715876e4bcd1412b8604879943a8a275eb715c79bc3cb20a5915619c5b4179e0ca50a619907454660b18b915c30043cca3d8b0b6a87514186a09550f20875c4145a082d0ef685a4af0571fff39298e2848396602b0bfa9bd4ac0570c5f0b06830043cca4bcb0fc18dcfceeaa14c30f928596413b276d31d9e52f2e2cca0a590512826a4ef9209990505967243d160b4b0595855ac3fb616d506529894c186a1ccf04aa9872e29862532a0e5c30243cca1e150edc85fc476be51a2ab65c2c34a59566cb8512826a45586482929b68569473be3452a965c7994714233e9040a87514dea615f53065874d4c9970b530fff85fd42daa7e8b061a8574c2d262caab065c583481970c010b2a8ee3cc8d20c34a7a5c7854e985774b8f3287ff4158a2990a3a5c274c2cca0a2519f79712cb741734b8bfa98d4aa6970801040482f6c3fb60c3b0bf98282c2a160a8b060587d2c2f2228b90fc89854c1111714b974982d4aa29717f30bf55852e150a414b910f8254afc970c9d1b7c8cd3c2c8e09230a5d82d0ced49464b941f9ba02f497094711b25692ee9fa36f8b525c59943ffe16253daa5492e193a09350f1a879545b095c4b8ad291072d8970b530f838599c92d9544b8f068dfb2c8970801040487ffc40be0889058e820446326169ab025c799411c608c50aa957e2e150614b2b7c5c74943c914f8b8fd1853e2ef176e992dd055e2e10a6678b8eee8314a8f171fff0b8e85a6c2fe636fea5c5d0aa414a5738b844e82e6ca8ba7d8aa1c5c308439a97d8b8bf58243479816d8b8fff85fd4ef39758b844e8754c17c61fe304e98568c2cb9698b8600830342daa290b1b9f8530cad157e8b85a9854cc61fe3c0aa745c312cf0ba164aab45c5964dda5668b844e9f9d43aa57a8b8b238802c6fb16a8b8b328768413720a98a945d3c2c2cc9628b9180878d285170c9d04fe85ff43db96c8b8ea987ffc3e3a2ba90b8e5922e2bfa588aa245c57f41046588b8f618770c15fa5700b845cf0042cce09670a5d87aec100e162729bc53c2e13726b32bb85c59943d1e09b93c0a51c2ee7e62597258556c2e2fea6b3311f752c2e18020c090f3282d4c67d233ed0ff88a6746d421e7b04bd855ec2976) (ReplayFast.packedGroup 6 0x9d334e39864c3ec2166d054c859743c9215a9055e823442d021df10608832c43a4158578400820249f2e1fcb041585fcc1016154b0e959b03411114f97a113920a2ef2f16653b13824942a4a5d972dcbd4e5c2fe61fcb3593920a2a72f080104048552c3e564c66aecbc20041012089d054585a2c3d1617f304058282c2a961f2b162f8742c185677c904449471c2c220ae90e7483264f46a6e810b40832c417ba0b61330d87302a52f08090b32879943aa61fff05f987fcc1816160b048585fcc10160a0b0f058542c15161fcb0a95879ac139608ab043582d2c3fb615ab062d96e8472b208970b069e85c6e6609250a928222413a609ed0ed99945c17ce1db9395c5945e3cca48292f6385844f55208e90f6485644182e0cb105ac9cae43a720be5062195c543e264df9309a5e85e101216650ea982d4c194a096537f382f9c905209a50ad290d6cdd02088904e9822f4ca261d3326fc8320c18464f01187f854cc91f2775d0b335bf9e3cca1db93f1e5df9e18120b53226385f143f8a08370af78307c3ffa27fd0a77859943cca5e670ba7876e4aace70e704b2875941012089d0ea987ffcf6ce0a8b0b4587a2c131617f304058282c3c16154b0b158226c17b61d2b3be48566cc3266e810e5e852f4ad2275670fb785fd429c24e3d2f8e82c7443fa1e2d0504831cc2bd970e78b3287ffceece576704729fa743c3a15f52ddc5dd9ecece0bf2abb3d6d9ccecf17f305459ed9eb7427d66adb3c59942a967167220e824942a4a5d673eb3dd59c3edd5d678fff85eb42fea649cbab3c5834fccd55678fe5830ac2fe60a0b05f98552c3d167167add0937743ede15f53f33d19e446e55e678400820242cca1dd932938239412ca09250a929e19c3f960c2b0bf98282c17e6154b0f9587a2c98cf08890b088564416c20b591c9e5e19e10121d530fff920a4934e0bf30ff98302cc62a17f304058282c2bea17f52f638272c16961fdb0fb7823a429d2088904e985abc2c2209ed0f64832c4190a1d8705c3852ec1576164705139492a934f0801040482274fe4e0a8b0b4585fcc1016154b0f6587cac2d561fab05cd8b17c3a16088928e39eaa42c2208e90574873a4193216af0f649ba042d020cb105ee82d8439820c8504688761c29761e7b05f85fc9e10020809359385fcc2a961f2b04449471c2c221ce93ce35ac9e1002089d0a9597b1c15d21ce9064c9ba042d0215dd05b09d8042b2165278b329389c3aca59279cac967246e660bdb0bed9bca42fe6080b0a95822ac9f8d4e27b9139d89e2cca09e52ce48dccc3cd648290bf987cacfb8d72278b3282a94c44f6fc70b575089e10020809044e9ff1c2d020c110e748564415321f610ed48556411126e810ea5852f410165680bfe3c56a416c251acb7e3c224c8e754fc7840082274a38e0ae90e7483264dd0216810aee983e2e78f0bb10f6454f1e10024435291298082fb8f08010b3282794a38e441d36b2873a42fb279c78b4082d842b2169c7857482f6493f26e80a8e3c2004e6c60a9906088d292bd8f56c7054c830443b525112ab63c20042cca089d0fe5879ac90520a9904f2876a42b520925374085a04297a6680a663c5844167174c78fe59a3e4dd024828a263c7ff4f4f648c70bdb9a11a918f0c010604859943cca1fff2dc38754416a209d722a3877c4142a1d152dd6874dcfa8e1d6504729fa743c3a15f527215f51e3ffe0c0d30a394ae42fea2e212b3c824da8a8f1e7b05bd852ec3b760c270b338299c92b161478f329391c126e72b90e8a9230a9c8f1e650fff96e84a69614e10bd682a2c13164e3d0bf98782c3c5a154b0acd92fb46ede21fd058e877c48a2a611b0e8a88dcc2dad6847860083024193a0b530651822bc77de17a70533852ec3b7608bb0bbd82dec71424f06adc3c799486261d153a4e5ce1e3cca17ff055f8315c136e090f05f78267c107e0b3f0b9785afc118a5987bd438300418121e650b8a95cd42cce09670ab3852ec3d761dbb0f3d85aec39f64f06bd43d2a1ce93a78872a4352a1e3cca17e5050a874547142369f3c0e873eca90e2c4f24ac5521e193a1efd05fe87b72f10f0c0106048309c2c4e09270a5d87aec3b761e7b047d856ec9e0f17f10ff8878c42a623f28a383c59943cca0c9d0ea985ffc2af208450512826a49ff6177d3be4826641416082b2ce487f6c10161d6505d59c01c157e0c5704db8243c17de099f041f82cfc2d7e0ac50f7e82ff43dba0c270b138249c29761ebb0edd879ec11f615bb1c508cfa43fe2412b056f8234418de16f90f528298c13a57007b00387ff4111d60078ffe8217c2a7e1d570b0f9486a9ff70c090f3282d4c2ffe56fb0f56826b42b5a1dad0acb822dc3fee089f0bef820fc3c7e168905e9854fc3be60ac535d19c56c181a1fff04489bbec2fea165f2ee19d36ce4f96efbafcd93b6cf446165eab7dc79942ffe637b048b820dc29ee0b6f0af782fbc183e161f0ef982b14d746715b0606903ecf6725fad0a7795d6c18560a0b0f4596e848ef61f6ea07dc79943a2a1db90ba78ab0cbb7609a33dac8efba8ef77b392fd6919e429de23730ba78ab0c99b5637b8f3285ffc9cf60abf062b826dc121e099f059f85afc158a7e7b248985ffc2bea5f9b276d87fd42abd7e7b8f3285c54b10a5734a73dc3274b4f608dd0a6e87e5cf4f70c0d2d4d569ee18021e65064e9ecec94760ca9055485aa42e1e088f0ef982b14d746715b0606820043ffe6cbb0bfa87bdcab764a5d0aa98268cbb762ac30f3b88dcc194e14bb0f8399074bc020ca50ff088d0c883a37230ac885ba48a395dbba3d68d14c1416283f3e5d556ee3cca0b5305f2830543b721e7715619336c16ee15f7255d8268c77de17a70fd3852ec15761d870b3382d9c150a416d1d4952aee8f5a39d31a298282c15d27cbb84cc90d6cdd016cbb8f329bd4cbf364edb0f7b9a2ec3b72425b0f3b5a2ee94ba4efd0aa985a2c3d16441d04d18202c14160bab061591eb4ac364a1aa39dd052cddd97b3b860087994193a09950aca85e7c10be))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92504448552c2fe61fcb2f635c47e1812166505a99307c2976177b0b3387e242e9243ef05bb9087c2a666c4b0ed9879dc6d6a7e8f05529d89a843f1e650b9282d8cf03a3beea60fc79943cf61f870bd387fc4f03f1f150f7c8554ad03f0c093bf7857242fe21e7b05bd852ec3b76166705338872aefdf0c090fc485dec39f614bb0edd85e9c97df156710e55cfbe3cca1e3105929f0b287df1e711d9385fc2bbdf0c010f3283274b35e09950aca876542e2e163705b78227c2d3e179f0ac08757410be0a2f0562877cc3ffa0b533c7796e84123e160d041a8591c2a8e14bb04dd8531c2cce0c6704a98554c16c615330ab9825cc39e978ef8400820241812089d054585a2c3d1617f304058282c17e60b0b0aa5858ac2d561fab05cd82f6c29961d2b06159df2414f23959263791074c3263e3f1c4585af4397a14bd055e856a42d026c6f0444821243ec20c0d26d6820d43a3e16470aa395a44297609bb0f2485dec3af608d11c5087e243be21e71065882c14135d6c6faf2a8202298df08090604859943aa60b530612824942a4a088904e985d243b6653af0bd387e9c29760abb0bbd8599c17f615870fc4854cc16d21e3105b185fe2a75f0b530aa99812c16c61d1f0a999759c2cce091f0a5d858342c8e0834acd7c2024181216650f329ea3c2a7e1d5706578587c297e087704df87d14a25e08f3058a85c5489163c010b338259c2ace14bb0f5d876ec3cf616bb0e7d9a4bc1516168b0f458262c2fe6080b05058782c17e6154b0b1582e6c3a560c2b3be4875aca65e09e50492822242e921f890f1887fc2a65f0801060085994113a096530c985974711615a90b4085f043c8215310ff85a4beb742175f0b069a46aa25f4e8f33c79373cff1e08090b328754c1516441d0bf98309411ca09250a928552c17b609d30444876cc2e92642f06069fff4d0c25d670baf590be18020c090f3282d4c2fca0c0d3ffe98cb48a5a5d670fc485d7c3c625679065382a9c2d4e14bb055d87aec2cce16fb0463855ec2a6609f105c1966d4db9f1d710f205373e2cca0ca504b29173acb9f160d24d25173e10020809044e9c13c179e6b4f054585a2c3d1617f304058282c17e60b0b0aa5858ac17361d2b06159df24c3260c590b2e97be42d7a0abd0b4085f04fcaa084936ee8320c181a0c0106049df042a461e41065385a9c2a6214bb0f5d85dec120e157b1c5087e2414b209f104e49f8f2d69f080106008202418121e65044e96e842ebe160d23b092694d0c20b250fc485d24f09e156105b087d841112154b05a585d2c2fe60a0b0f0587f2c2a560c0b0fcd9df241256168130c985f042cba71010f20822f43d52153104aa9f2a4178275a31a7982eeaf09f15910ff088dcc29865264b827c5994134a0aa53bc79fe3eb742175f0b0691d849479778f84009ee3c1139678f8f328745459c97b8f854585a2c3d1617f304058282c17e60b0b0bc5858ac17361d2b06159df24c32669c70b2e82a64157a15a90b40830443a4214cd06385fa3e2cca1d6504729649a9d1f23010b1387aec11f638a13c435ea3e3cca0b530562877cc916e09330acb822dc2fbe1e3f0a9787ff4bd6e08df0b329623c3aca76b6ac47c20242cca1e65064e8754c3ffe79f705f987fcc1816160b048585fcc10160a0b0f058542c151608cb0fe5854ac3cd609cb0455821ac16961fdb0ad58316cb742165f0b069a03c6e6609250a928222413a609ed2c0782b3c90525ec70b089eaa411d215910f649444c2f5e0b590658827743a720c433c078745417ca57150f8987b74184e14bb19505e03e8cf20922ac07da2dc3cc9680f8b328799412ca58b70404859943cca482904d285694d38e08891edc9d31c3ec26513045e8792419064df904688548c3a2a0c9d0ff89ed643cf615530a5d87d8ced4979f78b329dbdc83ee0acf2f7b82594134a5856a0fbc79943b726eb6af7bc5994ec4e09252dcb5dbde2cca1e65054585a2c3d16098b0bf98202c14161e0b05858552c2c561f2b05cd82f6c29961d2b0b1d830acef92159b3f3b874543b720acf39bb91074ef2e09250a92879ec3af65d670a5d826ec2cbe0c270aa385834a49573778400820242cca089d04b29864c134a15a534e38597411123db9054c852f4157a1f610ad4879242d0208d13fdb5f9de10021665044e98edc12ca61930b2e8e22c2d7a1cbd0a5e82af4ad2215a90b4085f04181a0c010ea987ffcf6721e410a989fedc159e0c593f338597c2fea14e119559c65416397fb78b328754c2b4a0c1104e9854e43a421d590658852cc17e209a305bd95b4c77dd63b78b3283274883a09250a929759c58be165f0b06919e412461523062182d0c3b066d010f6e8578c6bd20c26af5bc2cc4a7596eb7add09d59c2cbd76b78b32879943ffe08e51cac9fa746e6659c905ed85f6c3fb615f50bfa85fcc10160a0b0b2f854ac115677c927e3962de159e68b78edc9f99a916f0c010604859943cca1fff3bf385e042cc21e6105c487e5c12ae1fe70ffe9151ca52e41370eb28239472b27e9d0f0e9672417b617db0fed857d42fe6080b05059390c2a5608ab3be4876e49f8e0be6a09bd2d5cec6e5ba1044b85834e57176378400820242cca1e65044e8754c1516168b0f458262c2fe6080b05058782c1616154b0f65858ac3e5616ab0fd582e6c17b61d3b0ec58532c3a56163b06159df243ad66ed704f2824942a4a088904e98b17cc3ae77970b089471cf55217e50f64823a415d21ce9064c8305c19625715374085a042bc615dd05b09c6b414e561d785f383034fdaf52b9171088dcaddaf0801040485994113a096530c985974711616bd0a5e82af42b5216812a6b83164fcaa6ddd064183034a57154d78404859943aa61fff04d2856941822088904e9854e43ec2166d0eac8792429660c3104d182a3477de5aad060692974112d4b578400820242cca1e65044e8754c3ffe1d150edc82f9cef2e096504d285694b0ae0a8b0b4587a2c2fe6080b050582c2c2a96162b05cd82f6c29961d2b06159df241112) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa941c5808802cc471894186069416be28309a90fac6c50680ca35c4e8a0c305d28821fe6f0a0c52ec15760ca70f338ad7bfc8316650eb28239472b23733220e830ec4472af80fb20c7ffc165a779d374cbf1043ffe17ad059687c74ef3a5a9d3ac96690610120b9118ab8784482be357af920c200410120c91047085d841112357b041087b23f88316650fff853cc39e61d65047285b94883a591cfa20cf59460024da2ea20d7e743ffd94418b3285ae5488316650ea982895008209a9602085be43d4a0c5904e982ccce629f041860087fc42fe21d3136e7781063fb68f80d020cdccc6595c04191be85993008316650422990d37f0308092b1a822242c222b1cd7c0d9b4c1001cf81ba8987b731f033959346e7de063aa617ff0a95876ac12b63c1f0a7c82ccc1305fb8184038281c2c0e14bb0f5d826ec184e16a706339ca53670332cb69c0c302c8c2a5f5cf1c0c7ffc2f5a28b90bb087c74ec6a644aeec0c274cc13a165cf6c0c5ffdd90215f56ac0b1604181a0b3eeac0c5ffc5606154f060185afb8b0317ff74c083034157e090f041fb2603d30317ff06068267b930316650f3285ffd95021515058a8303418ae09b705f785afc2c9e57350b338259c29761ebb040385aec2c4e7a6d366e821643f3209cf0b97935e4144a0c6f055282e146e666bdce540c5ffd7902d281060682fbba5031e650bff8303418ae09b70b2787314b70dbc818bff830342d7d9c8199f49024bd9031e650bffb3c04111e085f0a9f8755c2a9e16bf0b0f852fc10ee09bf060187ee47ffaaf01254c832757e020c270a5d877ec100e16470653821642a461d3d4c006fc066e5214bb0b339ea2c50b9af01b88d879939e031e650bff8ac0d5a020abf062b826dc121e0bef04cf820fc167e164f0e629244c2e2a3cff2b9a62c06180208070b239056410b21f99049a878d4124e1dc106508f463ba0308590fccbb40612d2575cd680c30043cca0c9d0ef9a780411520ca90a7b87fdc2c1e170f05ae829dc3f721cc50ecc8301c140e1607055d87aec137608a70b538319c2a464afd05a98210c2d661552cf00c30043cca0c9d4900826542b2a0b6f044f85a7c2f3e1d8f0fdc87315f4030b53041a8591c128e15470a5d87aec137616670b538319cf9b192018f328327416a688010b8187c0c3f2e16b704ae8293c18461fb90e628329c154e16a70a5d82aec3d7608bb05fd8281c128e08594c00c30043c6a0935376c996d310031e65064e82d4cd3fe0ca305518255c2f6e155d0ee98253c3f721cc52fda85e9c3f4e08670633852ec15761ebb04dd822ec17f608a70b538581c2a8e1523042c8210c3c6a0935376c825543ed169ff8604999a4c5fe41ff0bc49f9fa83ff1e652b7f87ee4131e1cd7042796e1aadff1fff3d7f92bfc3edd7aff8fff91b642cbe4affadd085fd483865a9cb17fc7994193a0b532fbf8565c116e0bd3042787ee4f01e7b392a36919e42a461d833abf852ec184e706d311c57dfe3cca0c9d05a99f9fc92fe08370be98263c3f72780f3d9c97eb48cf215230ec182d0c3dba0c270a5d9d5fe100e164704d385e9c3c6a3bef376c8278a92ff1e65236c874543f721cd731415f9fe18121e6505c48579c3f7246d8ab3fcc41c1909667f988387a128cff4a992e7c8b57cadf16a7f8f8c9d1fa94ff16470aa3852ec13760c27063391fb2b8ff16a70f5d9e92a98ff73c73ce35d1fe18020c9d0bff823c48e0e505f3e5f85aa43dce08d70a7b87fdc121e157704479817c2cca1ffd3ecf85e1416ee1e6537e38579417ca6ec4a9dfc7ffc2fea1ef73edfc799416a66ebf05f283054d37e589f05429ca7c16266534b4dfc2d4c3b0e0b870a5d82aec130e17a70f339cc7add7f1e6505a99297477de095305b182c4c2a6615670edd873ece53e1fa53e4f50afe166276acbe5fc7994193a0b530bff9f97cc17e1cdd0619828cc12ae17b7055f877cc3ffa6846b05fdce1c3cca1df30606988fc1812166505a987ff4fb3e1785231f98cfcda7e17c50fe29889ac67f0c0905a9826b42b5a635eb69fdd4fc3f2e5a9aba9fc300418121e65209f938fc2cc21e6105f38305c3b7217a53f1e504fe3cca09d70b6b876e4fdad4e3f8f3291ab4b3ca1db90ea7518fe18020c9d04ca8565416de089f0b4f9137ac47f0c0905a987764f07e17c50fe2859943ffa7d9f0bc29889af07f0c9d05a9900fc11ba16330fcb87ff4b535403f8ffe83004181256df2e6f821042f121d810ff39151c2cca1e653ecf85e14182e51df0e8a82f94450217a70a5d82b1c3b8e79df059897a52f3bf1d0d044982dc4145a15d515ef5477e193a4ab9295c8b88412460b430f6e854f4e18556df8600830242cca1e650ba88762413ae5b9f0bf29f67c2f0a6fc70eeb5737e18020c9d33af826542b2a089f226fc28bc2cca0b533ecf85e14106a09af0b238551c297609bb0b338319c12a6631f0aa959d7e1812166505a996e1c135a15ad3ecf85e14c6bf595f0bd750d7e168615230ec187b74184e14bb0b239957e3c6a093504ea8c4e2b2bf089305b89fa541859715f8f3287454f5a638a0a0afd427411117e5f8f3285ffc10be153f0eab832bc2d7e161f0a5f821dc137e6c5f0e8a9897aa4bf086d0e8e5897ee0be2ce4a12fc79942e2a47611c505b17e181a1e65242f85c542fca0a151c508da7c4602632ca42fca02ce0bf788711805417e48061e64b02fc79942ffe090f0ef98223adf3f08090ea987ffcf93a72150b8e831cc93295b9f86008302418820a410ea882d448a8e1df0becfc30043cca0c9d39c3977bc11520ca9055485aa43dce08d70a7b87fdc2c1e170f0abb8223c3e8a1df30ffe9dc7c2fca0a150e8a8e284f03a1cfb0edd92fbae53f0c090f3287e24164a689ebe4fc79943ce2589f0ec3852ec3cf61f870bd39e07c3be1589f8f3883212d13f0c090fc4878c413f209870ac3852ec157616670fd38872aee3f1e6539f79a07ce23e1db90f3b9fa3c863e77eeb98fc57e412a6631f85b18ea4a863f08090b3285d2487de0b770552853a4ec4e) (ReplayFast.packedGroup 6 0x1dbd04d485a63aa2381110fed654462cca1e650a8a877943e8a1d450abb82ddc13721d530606a84443b2617e304098564d302284117a08684476c22dc114088c282c1816be119965a0843bc2316db0aed85fcc3c160bf305158cb2cf731b6118404859943ffe1d3305d18789537c20a0b05a5855ac3c7609e5602085a943cee088936258530c2cda4e550a5d8320c84698211861587e6cb04a7b98ee08c59943aa6156b0fed8274c3d4a8040fa08c754c3b2617e304098564d3022eb21210e6104613a61fdb05058302c659598118b32822743c4a80110505830ac2f561f9b0b2e85ea49f160a050b4c6004610121665044e87ffc16961e2b0ab5878ec13cac0410b528301418b208890b3693954a45a168304d48aa2def019be18fcd8276cb04a1f92e5f0c223cc0becee0f9f0f4f84181adde0e9f0c59943cca1fff047982bcc111e1ffd0562bb583bbc316650f32b87842c2a15150b8a9817c3be63c010b228599c297609873976bc784d85a5b2d04d1857e42aee08631b50857dbe3c336a14f30857dba3c31f9b5070647867142af20f0f0c59943ffe1fb5577087a4c2c8a6c2d4f70c5fd5ddc36d8b61706bb86111ecee18ffea3b86ccd2ed60fb70c22743aa61fe305f193223cdc31fff0bd68768d71c186e18b32822743aa61fff33458204c2fc6165d04e9831b43c4a5f8ae970c5ffdcec20856f170ccfb55e41a2e18bd6a338385c3166504dc8cb2cc445bce19b6f964b4773e0c530b4d8ed44eb158ce18fff87c742d36099b0bf98282c173609db2c129344bf1c35b5924dc6e3863aa680e104e987ffc17c61ced0e8e85a6c133617f3050582e6d41c309db2c128314b01c30bdb0fed85fcc141616db0fcda3d84b04a61b4c7b0c22743f364fe3399675d862c8a9761d3b085993cec3d9a10aab69d8613720b91054587a2c131617f305058782c17360bdb04ed9ccb42b36582549b0db22c18a5e36186009269480cad5c1049a878d43f320955336c7b5863d260c0d060085994193a1fff0514b66842c82098105aea39857cc1f9618404859943aa632cb06058282c16960aeb0fed822242a6a16252a0a823846e661e8332808d66b7cc361ad3a7e88d933cc31fff05faace05eb41ce618514b66831cc3b6617b30cbda5b341b661860085994193a1fff0a94822a4195216a9057387b9c2eae08d7047b82bdc2fee0a0f0587828a43ffa16650f32a118429720be50fdc876e548c20a770f3b85e157f420aa519658dccc857e0a250abb691866006614b05bb611876e4236a13a6e85e9c14ce14bb0edd85dec16f6af20f830c59543fea36f8e830c799417728060f030c2a1c3b0e1e790f426018645721f98ffd0e56842cc9bfa1c81085993bf4316650fff9de743e3a6f9f04f2824945dc9b7a1b74c85a443d220bf30ff98302c2fe6080b05058232c2d3609cb05a587f6dc7818ba18b3282744188a16f0e9d0c56f42a8593a18f3282b156b42c5a10bf2828547142781d1b4f873ec3b7615672a439ac53eb43cf2149e06d6863cca1d1562d06568748820a2504d48b77b8b435b872a43be686184e3ded15887668618021e65064e877cd9242089504ca856543b2a1d170b8b830dc39ee156f05b787c7c113e0a9f0b4f82e7c2f3e15810eaeb2c85de4214b90e8a878542f721fb90edc821e43b1e08cf59e08cb2c3d420bf30605897143ffa16350bf98282c72b216470f238551c151608cb0a95876ac3cd60b4b0f15852ec157609bb0b3387eec118e15a70ebd8319c3fe23bef0468906d501421d1f69c0be084123e160d10e58d5fc170609e2c050dc52cc09609af2ab6a5104145def218606aec835e432397060473c862cca0ae50b72bf9036e431e650bf2828547142781d0e7d8b13ce9b9fb219a1787ffb76431e650ffe82b15f401eb2193a887f2b56431ebd04a172c862bea1ffd06048799416a61fff040e82b14106afa010f238551c3a2a17b9043c82aec13761fbb04638209c3af60c670bfa8efbc123e1ff120da8d5fc2b6a16b30aa4825342ed9c92185a9b84842c661e330fcb87ff4f4f5e12186048799416a61ffd4010822b4135a1dad0f4b8565c2e6e08b705fb873bc2e3e0bdf0b1f878fc3d120ac55810a70842ccaa2210b2f9b62de44209b969107c887c44232cb6910c213c181ae020f110e6f05a041a2218600832742c1a46793c079ece486bd9c218f32852e43a2a17b90fdc876e410f2084f353f8cb2cdb16165f0b068bf33f04308090fff853842fea0b91106285844183af021bb0e8222360430c0d20e174086181a493cc810c26e56781e0218f32873159581c0219b5c8201b00430c9d05a9ba70419460a3304ab85edc181aa7c0c7e0c79943f7208591fdfa60032f835a9d3bce9de2b4f831e6505629e0ec77ddfbc18bfa878db77832193374c76f063ce23d50cde0c7ffc2fea534b2b0996a7472b2d3c0d9e0c7964d4fdd3c1f1c087e432783593d290978f06101216650ea987ffc72b2f5c10e8e82bb439da088904e982b44df15f5c18404b97043ffdd5c184038802cb4b9e5c18436884fcdaa9c5c1840085505cd81f9c1b6c59ba6373831fff0f8e8d27c5261e9c186048799416a669a30b6285f143f8a08250b0b8245c2fae08370fbb875bc15de09ef040fbcd047f66666976608263c3f720c0d656079b0616821cb4d360c5a6c3d36159b0bf98202c3c16154b0a658262d3481cac1864ebee04f672a941042c87e9c18ce2fb3055d826ec17f615474c0085cf41269ecc18606859943cca9f410e8a876e42e9e32cb05f987fcc1816160b37e39ed642fe6080b05058782c2d5e09530f35821ac3fb615ab0bc282a9429d215e31caca010414f21504cfa0c5994f6725fad0a779bf1c2d5e15a1196585e150e821f6f20e19b62b0e834da3233c929fcfd8615230417b4e0419061e9116197cd062cca1e6505629bf1c2d5e1eb97ea09a9fddb01fd418b32879943ffe17b94ca08263c2f0a0c0d3d9c97eb429dec5410fb785fd50a81c541a33c8fefb0a83fc4111b29fb0cef3a793ccca0cbecc181a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e650bff87ffc3e321fb90adc8273c145217f536c585384b53a5ba118ab82e442d021fe1048882504168216d541b882b7c5cbe25977170879043cf61d71050c907e306e31fff0bd6ae7037ae31665044e832743ffeaa710f8c8b79c749645ed2145881fc3f320a290bfa9b62c7a3e5a9d1b6fbb9c42f5aea310f8e85a6c3d3617f3040585fac14362d393e8985974117a1edd0b9e85b542c69ee718400830042ffe2365056f8965c7f6614e118ab85a045cbe09411fcc7e9c616964335229e769c62cca1fff0514a7b8354e316650bff87ffc8bda0a290bfa9b62d85c23ff30b27709c78b821680c138c7ffc3a5acc70de38c5994137216650fff828a4b615cc718600830243cca0c9d0bff8b79c749608914ad8917b587620abf056f8593c784e37ed12cbb41845cbe16d50f2e858d43aaa1e410eb8828643f3217990e8a82f94182a33ed7170879ec12f6157b0a5d82aec3d7617bb05438761c3b8e0bfb0ac382a84b7e61f690588823d412f20b310fc4820b43bf2084d29ce70ec63ccaddb10fdc8253d7161ddb1d6d88253ddb630c0311b26b6c63ccaf0b10bf2be5445015b5b190db874c48d2595b18b3287ffc3e3299310514879943ffed8b10a5c87454182af9a12c4285fd410120c090ea982d4c2ffe1fff5c5882b7cd666e2e119f6825ec2af60abb0f5d8561c138e0c87625882cc447de1ea1196582fcc3fe60c0b0bf98202c14160a8b0a9585a6c19161e2b0fed8796418f21dd90a7083164172232ab0a8882b2413a61749058e876cc3f120bad0a9994e7439c6666ce258c5ffd5a6184b1b59985384af45b8b19180887b3b16317ff4598be684b10ab0b1056fbc2c6181aa950d858c59942ffe33ed190f8ffcc13726b335698830243cca0b53059891c2c47de1725059287a84659615330fc482fcc3fe614e10ed985d242fe6080b1f228326c2bd9cb3191808b39316631e650fff85c542fca0a151b4f85fd42cca17ff6c9882b7c13726b337298ab4c62e5e5f1b196582fcc2fe61e6b0b75a94c3ca630b312919694c62cca15797cb08943c134a8040ec98fe5444d71993186008327416a617ff055185a8c157e1edf12cb85b54181a0c350eaa879043ae20a2d0ee382f1c29760abb0f3d87dec50f1b6318f3285c9439c61df8f318d7ad5b46208590fcc85f3c16e2d430ed18e28c4a6f19a318afab0b43d4631fff0bd69344b9463428b366e628c61176384b0a5d875c412e21e7b1ea887fc384631fff0e968218c2f5a56151b6f8214c3e3a169b0f4d85fcc10169cd0ea18ce12c9af194318f32853143a8a168ee218c599429d20aa52ce485a63b06336df239a660c63ffe1d2d51706a0c63c8208d10eb88a63be06316650fe5879ac2db6169904f2878942ef2e4d10fc96ff4618020c0906588a63c12621d310fc4879042e9217c1043865f465016e7d18606971fc52bdc7d18400820242cca1fa10430831842fce09e705c88289413523254d9e8c599547a20a8f05228553b47a316650b2282114195dfdd18404859943aa61fff065682ab42d2e0b370efb82c7c2bbe0c3f049f87e3c539e092f05d782bcc163a169b04cd85fcc14160bf35f087c7462cca1fff05eb85ddc12de0a1f3b8582bcc659630151cc982fcb3da3167705e7a1b44191dced18e87b5a450da2094edb68c30342986280b0b888d9eb4da30a4f06018b41b0da3166504dc885edddc1dad1ecd0852fb35a31fcb0415991742fe6080b0fd582f6c17560b051be38564c29f1c2d18b3287ffd59a2172d04dcbd34339a30bdb0b1da1b8359a317ff0ffabbb842abdf4d18fff874b571a28750ca68c58142d31e4d18ea985f8daa2209d2c268c5995d1a21d52dc68c5994144a09a960687a346b04a586505cd87e6c3d4a17f30505828ec3fb6405d04e9703462cca2f93264d8cb2c2b420bf304858dccc689e17f30a8585a942db60c5b16d996094b791c7518e9887d330ea31665044e8289413524c9b19658568417e60c0b0b058242c2fe60a0b0f058542c2b161fcb0a95876ac3cd61e2b0fed856ac18b6ffa10b3c960943fa24f8b0b4c87d842cba0ae915857e5463cca230122458da7c142af9a0d4a8fe685e2a22301348d7c5467496f9a111808887322a36d8b1965785462c1aa151a12f8aa3df3422300ff28f66843aadbe518f3285ffd20a2d651055f8315c136e090f6d28831bbaca31e656128b4945ad22d9a10eab821dc3cdeda518ea282dc5c0c214bb0f3d87995112217e50bf8749470082c8510f3585fcca0b9c251860087994193a16a90f738235c16ee1d4505b887a143b0e0b870a5d82aec3cf61f7b1bc5711463cca1ffd04a9bb5842f4e0be525967a14667d223011b43721462cca0a2504d4a0104ba5247acc828c59943aa60ca504b287ecdf32209a30ea9bee442b260ba3282e8274c2fe61fdb0fe585b6c14160c0b0fcda1e4665965efcfdc8c30043cca0c9d51c885aa416ee088f302f87514150a1d870a5d85e9c3ca5a3918f3285ffd2b220abf062b826dc133e0b3f063785afc3a8a343f0a5d879ed2d219591eb48b66843aae08774748879bbf323089d5b48872f5032216130e6d82b6c2fe6080b0ed587aac2f36167927ae859738323ce910fff60646b04a0b9b042d85fcc3c161dab0ad58aa639d231fad554863a47b1221e64fb48c2fcc6595b691d848ab243ad23d9a104df65a4727421e650b8a95cd412ce15670f5d876ec2d761cfb20956aa461002089d0fff85dac1836169b051d953743a3a14b30566826343b1a1f410fee822d418a9ac918a66822743c261cdb056d85fcc10161fcb0ff985e6da1221dbd196587a63b1231d4505b88d0fc29761e7b4448d86747bd217f0d848e8245ee21d0918489a0c447b661cdad048c7ffc1736179b0bf98202c3f9616db056d8294c125a8d1104897dc47e62217f30b558736c2cf287114588a34430e23089d0fff85974122617a90496853e4f7ba0a52c588c26a468a5f3118fff87f2c3b5616db0529824b51a228311844e85974122617a9056d853e410161eab0b3c63446113a) (ReplayFast.packedGroup 6 0x44e90f2385c541576152304918271cd8da2c40d0d4c7995b15214c56f54a7aa47d15dea9f754a7aa61806cea8f754c53bc152ea848e754c300418120c9d515482d443ea217b7194e879ec12f61d7b0a5d82aec13761dc7061388a2c2c0e15471bf6855542faa2ded0fcc68aa61812bca905c48255c5015bca9d2648307d39530c0d7654c7995a9521715254c9da6440162078ea54cbc0c6fda16470aa3852ec137608bb0ebdbc103b1530c01060485995fa52d52904b082e2412ae15e7054b859142cca1e652945af1c4137232cb05f9830342daa280b0bf9857f446021e6b0b758309c144e16270f13a94c429760abb0f5d826ec3fce1e7b04c38731c12ce1e870fa282cc47d1e7e8b04bcad8c3fa530c0106048754416a215890bdb8a63c3cf614bb06138ffcbaa5316650f3282d4dbc520a3304a7a93242c8a1f450ea2822bd0252166ee494c30042d7615c70be3b04a43c821dd50eb8828b382531d5563a8604a62ccaced104dca4b23bc530c090b3282d4db7921fc504128263c29ded6298b22a28a32c531e650ea28aa4b4c531e650fa282cc43fe1fa298f3d875ec297609bb06138551c4602544ac514c5994a516bc7104dc8cb2c3d4215a1060685b5417e61ff306058582c14fe17f304058282c3c160bff05458562c11961e6b0b75853ac16961e2b0575856ad4a6214d50a9a829e4105e0c31043f87efc166215bf0b3f879fc12fe1d7f73e4874d418fe15ff0f7f82bfc29fe1f7f6be4c5efdf0420c58f3e4c2d1c2e8e14bb0f5d8591c2c4e628aede4c799549921d850ef287d143a8a82c94f688fecda392fac94be888c04184e16270493852ec3d761dbb0f3d823ec2b762bcb5e388cb2c17e61ff30b0585fcc10161e0b0f3585bac3f16086b0ad5aff454a620a79159e85f3ba3930801040485994151e168f05528289429c209e5220e87e443cd6096b05c88c55c6af617f30405858443a82154b0a6599a4bf59316650ed7878bc29d20aa55e388cb2c50160bf30bbeb4b262fe6f030c964c5994144a09a94268b10c3059397d1057e88c04144e1627055d87aec3ff608870a838796414b216d55b6895073499316650f328327416a617ff0fff823c5509217030f818220c167ef649190fa45243a5a1cdf47a4852e43f721db905148293c3d9e164527d173d262c8abc70c7a4c30042cca1e650fff8e92c4b2e0a2953688591413726b335e388cb2c181a16d505f98302c186a17f305058755415161e6b0b7585a6c16961e415298875c4165e0b3114c7879ec12f6157b0a5d82aec3d76177b0a6385bec2d4e38a10e7a85bd43c4608ed0ff085854163a0b910ab08d07b22933a4b6d38bb6c4149dc149844e8754dd4623fb30e5e82af4297a31ef0429aec246ebdf6498fff824b42feada48cb24c7ffc2f5ae6e15c709ccb414161e3b2916769262cca1e650fffadfc5b8920a4f0fdc828a5f89217ad7c04853942aca0b656fc47f12639be3d3d7624771262cca16457a047b1262cca1f190601bf424148a1f850597821bc16627b130fcc8b664103208bb0a5d8329c89261622d424c599569e214e50b22829143f0abf88c824c2004139a15cd15748308584e1ff89f984822737f13c2897ac477e263ffe17f52d4e9de74773e169b0f4d85fcc1016154b0f65873ac3dd6cb88c3c4c30043f32085955c4820643cd22800d5c4f74041939cb898400820243ffe9bc16b44854d58b82168118ab823844082f240dec4c32742ffe0adf05988cfa4784e7b136e807d6263cca17ff64c482afc2c9e172f063782dc45bce45ed1c2590a2cd9ba1d156078726263cca818904a7859bc16e20c030fdc8b79c709647b4c0c4e4a255b61fe8996afae3c4100e0a070a5d87aec117616670b539c22c6ac1d689840487ffd3782a6c104708ca95e481fa8996f3917b440fe1f9973188e28411f61ebb0b5d94de49af217cec944c79943a2a1fb9687870a263ffe1d2d0f3285ffdc9120abf04a7859bc115e1edf16f387ee41806259716cc792271112f88922f68e92d8761f8898bff82b7c2c9e172f16f3917b44b2eca30c444c30043cca17ff0e8a82f94182afb09056f8593c2e5e0c6f1e138ec3c4b2ee2e1059882dc43cf673f30a5d858d43b0e2e5f0eaa96fcc3c81fb09fcd0ae2c3761316650fffb51042dda096505ba832453481f3098ff1a4c242cb9d309abc58227326131d5305f19d62c13a60a837d907f4262cca089d0fff828a47a3e36df346e8ee7c1416169b0f4d87fac2a361e5b0bf98202c121a154b0f65873ac3dd6163b5304854d4fe3a14ed0b2ea8424eb16678ad084c5994113a1d530fff8214c14a60be30aee82f7413a6fb21063685d9412ca1eb579208c7bb4c13089d0ea987ffda4120853052982f8c3fc609d30b2e831b415060bdd0a5a748261012089d0ea985ffc3ffe758b06298777439fa738b055e82ccc2d9a541510207d02779e235f14178750267a7a33e91c9c9218c9531c409de78b9bc4b049f809844e8754c3ffeb7f147f88f47c6dbe68dd1dcfba8c41416169b0a8d85fcc2a96eff13ac5877743b46d9f10b2e7bfc610a60be30ff1befc31fe3166555f887ffb6fe30bdb061d85fcc2a16169b0fa58d7c4773dfbf18b328754c3ffe09d37ef8aafc610521f651af88552c169617f3050585a6c2db60a3b0fcdb27c3fbe30801044e8f47c6dbe68dd1dcfba8c42cba0a0b0f4d8577417ba0b8b0b0d8202c2f1a1eeb0b1d9ba4bb3e309d30a5e82af439dafef0e4f8c7ffc2f5ad1f1390982473a3e3089d0ea98214c14a61cbd05f1b7603fde308090fff874742d9a169b0f4d87c342fe6080b36808532cdce2f020f378c20242cca1d530fff82e6c3f3617f3050585a6c2db61fdb0e8e82bb439da088904e9874943b46c191042960bc6892a58255e706f3c616961f4b05058542c3f36732d68f0830eceb15b4f18bff8533504e2e8f1055fb69c4129e0c0318db6e3c6193a2429768082163d1e31e655eb8852e43a2ac0f168786c3c646022364e878c5ffdb4e2164f5078d17b59661c0f18400830042cca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d1705b78227cef3a4e8b2d4ea9e64773eb7f1060185a6c3d3617f304058552c3d961ceb0f75a2b643a3ee6d95becc5994148a0a2f0b1a8591c2a8e14bb04dd85dec3af638a153147af662ccaf1d90f4b8e95cef3a4e8b2d4ea9e64773eb7f10b4d87a6c2fe6080b0aa587b2c39d61eeb64ec8761429ca156505b287914148a1f850a9785ebdd0322d5f74ec8b09411bde9d98fffaa7662f5acb88e4ecc7ffd69b2e6d8f8ece65642c2e779d274596a754f323b9f5bf88300c2d361e9b0bf98202c2a961ecb0e7587bad55b214ef536cb9b67deb2fd08d36cc59943b0a0a450fc2820bc2d5ee81916af8b09355b316650fffa2b662f5aa2d97c04853942aca0b6565c468b662cca1e455e0c60b66e116467efe6cc20043ffe14ed1367bc9048f16082105c8878443f61b4d98bd6af065f01194d98beb830dc2e6e1cb70edb8b5ebf1b3e0d9586ca956521b20a510beb830dc2e6e1cb76fac6c3662cae1db7486cf71254f31e0d98e6b8293c109e094f04c78763dbeb3a5590a66abd63deb3f9c13c296bd662cca1e65572c8535c2c8a98310a9ba1d643c2a0c0d2d1961d66181a16d50f328a02c460215fd06138289c2c4e5a3373e4852ec15761ebb0ef2820543a8a1f450e9a877ec160e16470e638541c12ce698b061a880ac14b21d5530e569566100208090b3287e8410c2d76104f3665667af61e64f4acc7ae41721a959847b877bdb3420a1ef8acc30042ffe1f817f288315bc2b317e5050a8da7b82b31fff53cc824b4643edc48ef2cf6684127d9e59ecd087afbdcb3d9a1045f6b9662cca1fff0579a9e63ecb316650f3287ffc145209b9552c85f943a2a38a10bbd852ec2c8ef95111b26a9663ccaf0b10bdc9d1fdf6129150e92cce92d61e19259c8a88cb2c3e5a0bf30bf98746bf8b317ff055f8315c133e9058f62cc79942ffeb8590a7b87fdc2c1e090f0b878223cc0be0a770401be1663f728ee0dc2cc5ffdc0b20abf062b82fbc133e083f059f85afcccd29059bf3da4e83c0b3af9917b4b6685ad22b7990a5f8217c2c3ed58114056be662cca1fff47ccf39842a7df799ecd0854fb6f331e656cd087ee42a9de799c9d085afb4f330c010b3287994193a1fff0f49bcfa5e83285990454832a43dce08d70a7b87fdc145217f56d38829dc3f720c030b3287994298a5afd1f83afba4f6262e5905b8878c416ee15770fc2b08c30b330c01060487995a3320a410ac4876242d6e17b76d388f5ec39add1998f32a7a643c2a1fb94e0cb69c5fd33084f04c78763d49919e99860085994193a9b190ec285914148a1f85714c826542b2a171705b78227c3b1e09af05b88300c2c6a16470aa3852ec1376177b0ebd8de2bc5330c094e4c82e242f121f9704ab8b5ec2bcd9c9986008302416a6909904d6856b42fbe1e3f04278e95c2a5e17af05b88b57d0f12210304038a63c29761531045d8771c3c821dd504166426618020c0905a9a93242f8a1fc50af78307c131e16af04178300c16e22d5f43c48840c100e298f0a5d854c411761d870f208206419099b19e10c8bda542321e650fff85fd5b4e2a31905b78227dbad1a3198f32ab4642b2e17df0f1f8213c74aea519046f6b4663ccac519048b857bc183e14ef04c78300d4a3314c54e54714673232d9190fcb8255c5af5d919c5f48799332331e6504a78293d3832a4c90fa2a50c4151ed831708cc5df45015a119844e87ffc2f5a17f56d3896a747a3e36df751887c742d361e9b0bf98202c2a961ceb0ef585fac17b61d3b0a6587bac14362d391fd99f44d3782165d60a4854d58b82357b0a708c55b843316650fff830a59831bc198fff85fd5ec819c19ed388579bd833096717509c22b98331fff0bfaa5f03e83317ff055f8315c136e090f05f78267c107e0b3f500cb69c52032164ef40cc591c3a8e14bb0edd822ec184e1e076518640663cca14c57478680663b0aa4c8e00cc837c3aa580198f32853143fe1bfe984a38751c3d761dbb0b538781c60d18fe98f3d875ec297609bb06138551d61e1a7e98ea982d2c3e960a0b0a85b4784e65a8f61061d8bd7b97d30927118062fa6298aa4c8f9f4c7ffc2e5a1d2d0bfa859943cca0c9d05a985ffc3ffec1e90fae8237429ba16330f1987e5c2d6e0b3f5264876143c2a14c50fa2875152fa20a4f0597821bc2efa0a296b34826e46596250f05f9853a4154ad2c8e0f4c59943ffe0a297b746fba618020c9d0454832a411ae15f753b4829dbedd30c010b32832742ffeeb690454832a4155216a90f738235c29ee1ff70487857dd4ed20a770b228303414fe0bff0eff85995acd209b929458cb2c3d4215a105f987fcc1816160b0b6a85fcc10160a0b0f0582a2c2b1608cb0f3585bac29d60b4b0f15856ac29aaa531053c821fc2aee0c310fdf827fc166215bf0b7f859fc39fe1e7f04bfbdda411fed7c8fbb4c5dfc16fe157f05df822643b7da7698f3287ee4298a0c032d7e9ec4c12622e58f5b4c30043cca0c9d0bffa45a4132a15950b8b858dc16de089f04cf8747d5ad2dd698ec78531418063c56d6b4c59943cca16456b34826e4a51632cb05f9830342fe60c350f3585bac2c8e15475298852ec13760a2f0bbd875ec3e8a91e0c8b4c79942ffe9669062b826dc17de083f526487614298a1f450b27859941372528b6258759a79e921664cb34c799570d214b90f0a87ee43b72aa697634ac9a5c4d2eea8d534c59942bce0be70b22a12c364d317b7194e88ff57161e26986048599416a6a8490fe282094183ed62904c77b1a618120b5304d6876b43c7eb8b10606883cc144e09c3055d85b54398e1cf4dc34c300418120b5350d487ab4135a15ad0ed68565c116e1e3f0f4487f4c11be87a9057e88c04184e0a270493852ec15761dbb0f6382f1c174e15bb132e879043baa4700c3d4c79951b5215150606883cc18020c9d22748dfb42a4609230b238791c29760abb045d8771c138e265d3636879043dba1dd5053e87f331b531e651079a16a412521e0d7d14bc104b50637ecc2d4c7994193a0c0d34368859c5f9a) (ReplayFast.packedGroup 6 0xd1455ff4bc5161382b1458b8aa0063a28b0c01064e8591c3a8e14bb0edd822ec184e1e0767c087903dc8bef390b2f6b9162c1a35c50b2a9670bec8b1fff0e968e95d0f5208def322d12145051a6458a8d85b338c8b160d348db8d83f48b1d855e426e9163cca14c5474266916beba435d65226a91643de65cee522c7ffcdd3224ef1d779157475f21f1cf122c7994298a0c032d1e609162cca0a450fc2858bd05b215aef622c5835588b0c036622ccc3c8a5a623d1e009c22c2cce09670a5d87aec3bf608070b13821643f3232b9281e6a1163aa617ff0a6c87d6411660982e822e4d8414a59045d0228304c5a71a045844e8754c3ffed3090bd182f742fc6ef859520826335f0b16650512935d410c60a530b6d8276c2fe60a0b044d82f6c2ad6099b37cf82793370b0bf30ff98302da70217f304058282c3cd60b1b0b4d8326c16961fdb6fd07f6162db6325b3fde77616b4669d858f3285454102a476158a0bd61646020c270493852ec3b761e7b057d8591c2b7660cadcc2c59943ccaee850ec287855bd0a1f1904dc875143e8a1faf60c2874bb430b7a8b3436706165016177d3e9a856844fddde858f3285314189dee858b3287ffc1452e684c742c300c761e33e976548b79d6b61e6858404879943ffe828556d8852e43b7216cf0bfa8aa54d3ba1611196582fcc181617f30505854ac169677bcc142c79947af60c4ede42c23c4180216650f32832742ffec2057f82854a4195216a9057385d5c11ee14f7057b85fdc3fee160f048782c3c2e1ea70504479817d97c21fb9053b85e1416ee300362287fc162ffec705498285b142c2e17d70fbb875bc15de0bef040fa9c15ce0bd9a10b0f69c17660a1ffee382c5ffc3ffe17a10a7385b9c3c2e0b1704cb8315c3caefe515982c7a4da60b092d79f464c162ffead050f5b826dc3fbe083f059fbb415f8b216bef682c7a4d9ff1ad058b3287ffd2c0a1e930b22829143f0a092d0e96aa3e5020a9905045687c7d5c099905e882ab8143d2e173705fb873bc2c7eae58e882c745c186e1cf70ab782e7d5cb1810585288239c3eae1fd70f9b82edd5cb1ae05e14482e5c396e0c0f0f778777d5ff19605ef2cbe5e5e3f2d2e16b48b6b453cb2d9a10fdb87e7c10be08770a9fbb1643e32f658e902c7994e0be23012245b8563840b0801040485ffd480a0881064087424161217570f5b856dd280ad405ecd087edb280b1e93190fb9ae3480b16650f3285ffd7ff208ad04cb87cdc2fee0aef0f8f8777c3fbe0a3f6f2c85914148a1f850fc7824bd4af20baedffcc7ffc2feadbf8cffcc79043cd269d8d7fcc7cfd4031cff98bff872fc10ae0c5704db8783c121e1def05f787a7c133e083f500c76fe62ccadef978acbe5e5e3f2b9f90422a37e5fbf20ae7057b82c3cb53a91512dd07f7e7a5c29e596cd09de743f3eadf99965afe839bf391514de0637e62ffe0abf04db8243c17de099f041f82cfc2d7e59870b976e7e62ffee9f904dbbb163d3f31e6558fcb668410eeec58f8fcc5ffd52b1b1f98a7b87fdc2c1e170f0447829dcc0be08035f7cc7ee5dac1def98400859943cca089d0bff87a4c2c8a0a450fc2a73e42a521f290e7385b9c3eae17770fbb873dc17ee0c0f0f078543c3a1e0c7704bb8ea646dbe4e8b2d4e991743f729c816e7cfa5e413ed9cf98f3285ffd06f2ef79547cb9ae43a461e5705db82c3c103e0b9f0b1f87cfc397e1e4f0b6fa7de43e5da8f98f3285ffc112a0b17051b82bdc3ade171f064f87a7c3b3e158f06178547d3ef31fb95f5c7bde610020809044e87ffc2f5a1f1d0f4d8266c10160a0b0ec587bac1436b379735c832542d2a1e950b00872d48522158cd9bcc22743aa60b230b9185a742b3a2fb8c1bcc79942ffe16c50f0b87f5c11ee156f0e7787bbc3bde1fef0f4787f3c155ea5798fdc8300dfd118579ecd087e7bf2f317ff0a948783db3421f0ef4bcc2004113a17ff0540854a43a520b290b948739c2dce1f570fbb873dc17ee0c0f0f078743c140215010f4e82e74299a16650f3287ffc2f5a1f1d0b4d87a6c13361d9b0bf98202c1416150b0aa587cac3f5617eb0e6d82f6c3a560a1b0f858796c16d62d394a3c876142c8a0a450fc2831dc3f723a997d44651e62ccadeb957dca7ee5c0f21765743c82e85c2321698f43cc799520f2202f06068ea64298a691b7c70641e63e3225fef03cc20242cca3fb304f29b9c4111208e10fac67ee63b46e11905296bee6101216650ea9aeee42ea61da3042996a54122608890b5285ac41209bbb98b32879943aa617ff04e99aa2c18eef9b90e7e8ea642eca09653d098294c18a61d7704318578c1766154504bba26e4b33a87890f4685e9417d208070e78852ec19622d3efcdcc59943aa617ff0e7e8314c3f661eb904f2626e61012549d04448538506e21e1105c8686e63aa60a5306298768c9c25beb98601a7203bd7316650f32852e43b7216770a7087d64172209650b089cbc3cd730c010b3287994193a17ff585c822a419520ae70f7385d5c11ae14f70ffb8243d21b2779d274596a754f323b9f5bf8829dc2d361e9b0fdc8300c2fe6080b0aa587b2c39d61eeb556c857dd71721e4577ac6e2e62cca1e650a6296bf4f6260b310abb82915fa11b0b98bffbbce410ae0c570f5b826dc17de099f041fa43653e73d9190b277bce6180216650f3287ffd427208410bd08539c3f2e0957486c8f47cef3a4e8b2d4ea9e64773eb7f170208579c2d361e9b050587ee4180617f304058212c3fd6151b0aa587b2c39d61eeb0b1db27643b0a14e50ab282d943c8a0a450fc2bfe243fce0c177e1caa764121a0a9705988a63c196209cd7e6c8817c2a6a9048d09cc7994193a0b537c6c87c643f7294d96b1c8737418660a330b2b85eddb231d63986008599598720a41047385adcef3a4e8b53cc8ee7d6fe20c030b4d85fcc2a96c9d90ec2829143f0a09d70eeb8ca75f8731e7b0ebd852ec13760c270b03ae3c398730c9d05a9a90e411ba16330f1982e5db231a439860085994193a1fff75ec826542b2a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b9180a96194da4a325b0f356ec57b3420876ed8ac327415bad690f58ac300d6fb1ab158f3287d154c52788769028f4f4e259931586008327411520ca9055485aa42e1edd1585aead1933a2b1e6504a7855142cddcd158b4d8266c2fe60a0b05cd82f6c13b68f612c12b00630a2b16650fff85fd417eaf11505678213c2c8a8915c2f2bd393e22bc3e504a7897bc39aeb014f08ac2004113a1d53550a8274d8c2a165d0bcd87e6c18b6080b05058542c29d6091b048585b34871687e4e30ac22742c860a730b9db305414160bbd53226a8561012089d0bed87f6c1876080b05058542c1156091b0fcd87d2c2d9a165d0444826f4177a4cc6e60ac202416761f3b04058782c3a960aab266382223882bc0190b2e61056113a17ff0b2e8babc39f9981585ed830ec2fe6150b062587d2cf0a5b015f4288b39415fa230106138289c2c4e1e270493852ec15761ebb04dd876ec3cf6164705e382e9c11f616c70adda31938fcb170d0b6661f96100208090fff87a2c16961ccb0ae58266c3fb653c7050e821b4111256d50b08931fb87cb16650b22a17946596ede54ef2fd3943b9dede5eaf2b1794e4a6177d7a7285b5c59c9d5e5b529bd3942efa16d7391e71797e9ca1ccec2f2c20242cca089d0ea987ffc17e61ff306058242c982617f304058282c2a161e6b0b4d8236c2db60c9b0fed8316cb04a64cd05298314c2cba758b33458778c8b2a0962d372c5994113a1fff04c785d3c2c8a17f505fabd39417e60c0b048585fcc1416150b0ac58232c2db61fdb062d96094d4a664cd05298314c3b4215a13e667d39665966a533c7a96a34b04a1f7d24a08282c3d160b4b0595832acbca5e8e5f872b4395ce0af36504c77c397ef32f365042774397eecad9a15bcc821dc137ebfa148a88cb2c2ebed3814dc28277d47a20b3170b27dd963d26f36504a7a8d95cd720b8ed3b2e9e95524aab88c3b2c59943cca1fb969b28293c2c8ad5a4d5b2c79942e2a7e531c507cd962cca16454f5274d963cca1fb961708293b46cb0c010604859943ccaa1650ec285914148a1f8544b28754416a21cd704eb8775c3f72996504f885c541806d5c153d2ae3c332cb1e7b7e1c852ec184e5eb4c4b2c799542a21d150fdc9897d67a1e165b82f8e3fb42cb8165773270597bcca1e64c0b2c79953d4a1cd76f32c7ee41806d464f732c799574ca14b90e8a878543f729ea5742885e3d0cca177d1672619975f0a625f05476e99734cad464ed32fd194184d9a65a24588c0415fa4761212f8309c144e1e270493852ec157609bb0edd879ec2c8e0bc705d385b1c2b7655134632c7434e455f4658a5d8d02b68cbf3e1053b7519618020c9d683282254132a15950e7b82dbc3e3e089f6432b9ae4123dc8658406828d42c8eb12504a3741961812c06505c485e245015c065860083025c74a0a510ea882d442b121d890fab828dc3e6e9ea50e6ba4e942c1af3a4d3d2c309c2c4e14bb0f5d8329c12ce3c012b3c7ae963cca17a505f4959fc4851f3a58f3285314dcea0bf0c9d2f58e4126de3a5ced285f5c3eee1d6f0577a7a95f44a098eced2ca02c115a173705fb85c7dd34a9ea504277569617e60c0b048585fcc1416150b0b4d85b6d8d49d9a58fff8266ce929e9a58f8cbd313534b0801044e82cd5cd724e8b1b6f99174b53a1f296e7c706962c1a330f146c7fa963ccae6450a8f77a96661ef440cf52c59941372fd85617082fcc1816090b0bf98282c2a16169b6352c7f6c18b6582568226ea97cd721e36ed52c2c7de9899aa58404879943aa614c56f9287b14138a15c554528300c2cca98a50fe787ae42cca089d0bff827946efe096b0ab58218c10160a0b05d58796c13b614f904298294c2fba1cbd0e7e66296c726e8a5f60c8f003514b1665052287e143f9e0aaf04069b9d5464a5eb50b138249c3d761dbb30f677c96100208090b32be8943f4208610630b0c9429ca156505b2829143f0a0b910bf38205c1516168b0bf98202c3e561d2b040692b5491d2373f2f5aa8c97524a8788e192c5994101add254e92ba563ba4b177d66226749615161e8b04c585fcc14161e0b05eda6493aa4b1e650bff829442fae17370e5b87adc3b6e14c576226649613b6159b68226a496100e3bf3257e62496100e0a075892c52ec3d7616670b538f004101a60f4c092c2004101217010b84b9ae43e2dee258bff8783c107e1d3f52648557b6c4b17a10b738785c162e09970bcba7094112dfa2586048599416a61fff7a6282f142f8a1fc50fbb875bc13de081f0544b9c143d260af36e128300dd849dc258fb7a70974e0ae6b8f612c79943ffe94250e968531429de160d765465096101ad7c5045d856ec29761dbb0efd8201c2c8e0ca7049397ad43cca0c9d1d6c8795412aa1edd57e2a43142a2a08590fcc87da43cfa1f830b116bf163cca0c9d0ba287e643afa1e34ebe2c7994180614c54562830043cca08915d62820bd7b8a0955049a8591c2a8e1d470a5d826ec3b760c270ebd8781d7fd2f145042c6f71618021e416ae28201c3c0e14bb0edd8309c3a8e524aeae2c30042cca0c9d042c87e647f6675130bf4820643e42174f0b5782a959d8a14bb0613b41843dba1d830f2a90de4144a1e4726e282aec175a1fbb046390a739d8b1e650b3d879ec3bf616471ae290de411621f6904f885c54bfb9bac5f40cbab14ddb21e34f562c201c29760c27292562b1618021665052287e14105e16af16afb28c4100e0c070a5d82aec3b0e15874ffc820642ae20c84fa62c30242cca0b530fffb89143d5a09ad0ad6876b417ee171f05ef858fc3d12f7990f4982bcdec8a3a5743a26431618020c9d045d856ecef8214bb0edd87e0c3b061dfb04038591c194e09270f6e8248c3cfa167d05cc996d4146987458f3285315b689bb4585a1873d3b68bee450b06af513d68b1665064e829143f0a152f0bd7a1e245abe0c070f6e82aec3b061e55387a6f51618021e65064ebd1042c8e1e470aa38751c29760abb04dd876ec11760c270463875ec3c0e08590fcc884e43a7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4f5537a85fcc2a960bdb2b48893bc3a3a0a4b162f8202c29964d92d37ac20042cca1d530fff8312c2de20af1127787b442d1a1e8d056887c3419621d4b0b408747492e2080b0510826c42bda08ab0b37831cdd74a8b750ee77d3d63ffe0bf3060585fcc14160c4b05a585bc4a95a168d0e8e763d610121665044e8754c10a61cbd420a82f754aea166f79ba82fcc3fe60c0b0bf98202c14160c4b04e585f2c11560adb05a587f6c2de20af1048982b441962f4d505d982225d74a0ab10fa48773c2bd28b75855c82ce3e6ebe39541ba8312c149617f304058286d3ae983758b3282bc41962eba545da675d62a961ecb0bf582f6c49de2d3920ae8263410220ab136aa695d705aae39504d882bc418960a4b0bf98202c2fd60bdb050da4113e2eb6e990b488268417e61ff306058582c121617f304058282c3c16150b0bb58306c2d36165b0b6d8272c15b60b3b05a587f6c10360c5b169cb29d410a68c754822b035394eb0809044e8754c2ffe1fff0bd18768c13261cfd062a8274c297af4d50539827b4143a3fd90444631d61012089d0ea98214cb52a1cbd0489822244c7e1fb30bd982f743d9214f105c66a1d6113a09d10431aded4dd320bf30b058242c2fe61e0b0a858306c2db6081b062d8214c5a721cbd05c682f744c7db7b5844e9ae051742085306258292c397a17f30405916042fd60a1b05ee8b4e417198bb58ee782ae48fc5b3b58f3285d153a2a6053045768ed62cca1e65645aa26d42e2a09151c5085dec11f614bb0f5d877ec100e1647065385aec12461eb95cda8d7143dbdb9b5ccdaa3f04129d99b5a609a1a55e9ca14c30ee7626d7fd6a2ce4f8dad957c1801b1b58600879ec3af614bb04dd822ec2a8e655eff5ac59943cca08150ea2853143e8a166f04a7bdd94115e869504dcbe9c50bca32cb329ea0844b04a1f7d047e8282c1736179b042d925042ad6099b0fed85fcc10161e0b0ed585dac183616db056d8206de96aa455169ca3d53e96b1edf1ae28591c3c8e15470a5d82aec137608bb0bbd8771c2df6e8b584e3875ecadd5c8b58b32879942efa0c0304a7b3cd43a8a1f450b37822bc8e6a16db0bf982fcc137232cb290d73cd62cca869504dca1795f4aa1edf0b2aa9cd67a7a240ae39ac59943b0a1645052287e14129e08af0b37879941806ad35689abd4d411761cbb0ff28585429760abb04c382e1c3bf2dbc10b426b4d610321571333f890a3ea6b1e65689a822ec397616bb0a5d82aec3d761e7b04c387e1c170e08fb1c509c1d42bca1fa51ea89a3d3a26b0c0116cc87904180e15310f3482aec2b0e0bf8ef1ae38d42dce1f570e7b82fddcc698e35c61a82254162e0a370b8fb98d756aa425f6f5282bf44602448b06138289c3c4e47610a5d82aec13761e7b0b2382f1c174e16c7554aa3193046b16650f3287d143a8a0c2f1e6587abc144ac430c61ac3004193a8fd504ca85654113e1fb50b32ba0d5006af0350601859143b1de8359e008599c29761647061a7c0d62cca803506018763c137285e51965bff53006b74fd3d167ff575faa16670a5d8591dbd2a0834d7eacf005bd2a5a4ac7eac30242cca0b537b6a876142c8a0a450fc2b3755c7aa1ead04d6876b42b2e08b70a9785ebc1806eb4543c4b0085e329e3d5860083025bbaa0a610b3082585ada9ddd5d6228275c3bae0c0353b2737562bce1cd70427a85436bab0c0106048799416a6230122458309c144e162723b0852ec15761ebb0f3d82bec3f0e1f470afd8259d9daa15330b928da7c3f4a439d0fc4879043c62157104f873b56181274750f327db578b2a0b0d69aa75b56193a0c0353d2b3a55b5aa1edd0ec187955ed29dad585a190a0b35ab1d530fff99be5302a52f904e98292c3f5a080b0e8e8286c159a098cc16ac2fcc1816160b0bf98282c3c160c1b0fed8206d2089f4d584048754c3ffe56d506399497c1111c4d58b328754c2ffe1fff606a8768c132609d30f52874142a0a16e90a74821c42a8609ed05397035610021d530fff8214c2fc609d30fd68263449721d8cc7aac55e410c608530af19f86c2cca1d530489af9443f6608e904f282a6417524e90d5aac56ed548a1dbb65f47cd562db6bbc13e3a74d5794aa177d060188c0415fa0c2705138589c3c4e09270a5d82aec3d7609bb0edd879ec2c8e0bc705d3823ec2d8e15bb5d2aa5954109e1cd70e869097ce455c955844ebb954dd32099105f98302c121664cd0bf98282c2a1616db0fed8316d8829ee55b5c09ee0418a60a5322c08768c10c67774cb2ad304df4a9e655860085e5412aaa83105c67e957d4aa1664dd2ac59942bce4c13752ac26e465967252e52ac302564aa1789634a6c95618120b53634a826b42b5a1dad045b87f4de88216d50b23852ec298e1dc70ed3bc6543f9a082d05b885a4bc8ab80e1522ac59943ffe09b919659c94ca67a1f7d047eb10241736179b4fca828743f5a17f30405bdb842db614eb048d8214c39aac7e4cfcac20242cca1fff04dc8cb2ce4a6533d620485e6c143a086d0405822247f7609cb2b6a9cf1b372b089d420a8597417361f9b0bf98282c2db61fdb50dc78e5610026e990b40916043da217a30b7895a541896514b169c7365618020c9d0f2a825543dba1e410fb4828641731c595860482d4d3d2a1ead0ad6876b417a608df58ca8300d5c89f1958f6aaed13632b084f0b3287ffde1ca0bf504dca17946596ae456f4ac5df4d4a59e95db4a8b5ed552a178ee74ac531dc2821cc6fb4ad16d43b69b695e34a85df42cca09b9434aa6a538d2b330f5d4a61a563ffe0bf579b26ea574f4a524aed4af699446019a95c2f28cb2cd4a5aa95e0d288c04184e14bb0b239544ba52b16650f49abc543e32f765478a87ed5b4e209b942f28cb2c5016177d1180857f415fa0c2705138589c124e14bb055d87aec3b761e7b057d877ec160e1647065387fec110e1cc705e382e9c11f615070ba38259c2b7638a1558a914ac2c5daf15fb8a8b5ec4bdd8f15990f8317bee2be2457bb26dc563cca14c56a0465c562cca) (ReplayFast.packedGroup 6 0x906d8f9582d6ca259a06d8f3285ffddc5af1595cd6a5eb53f5b09b7048782fbc133e083f059f85afc158a9058cbd6c30043cca0c9d4ad6822a4195208d70a7b82bdc3fee0a0f0b078223cc0be83ad0ffea8eb43c2ae72cd1d6c7995f0b29314c1d6c20355b5a1f19498a852e53cc2d9acd6d6c799414ee1fb9040187315ab5b4afd0ecc656b7ce0af799060687ed5b35985addbccbe8942a9db9ad8573b4b83b35b16656d96b3ab5dcb2dad16970b66850af2bb15042fb7ab42a9efead5a9685d7bfd5b1e657766a8543bd5b1e650fdcba695588a2264e756c30043cca0c9d0454832a42d520ae7046b82bdc141e160f04479817dce5af2ad0fdc8200d524a1d98f956c59943cca089d0ea985ffc14ee9315160f874543b721e770ffeafe8465960bf30ff98302c2c165f5d0bf98202c14161e0b0b4887a442a561dab0f35822ac10d6175b0f1587f6c2b56ef2d053c855dca77e0b770552853a47902150505d9aac83de5b16650512bc5050082ffa1061c82f643ba26680f396c7bdc3ffabb2d053ba4544b8c5bb2ddf7c87993b65b1e650f0ab8cb415ce08d7057b8283c2c1e088f0e62a4c53c65b1665772cb6b45a5c2d9a142bcaec5410bed52d0baf88995d34a154f5a96c26e59bf1d52d8b3287995bd4a177d4f16832bc298a1d451ffe879bc1372521b196582fcc18165f5d0bf98282c3d22152b0f15828941352f1416218831633c5b1f450f327b8b63cca089d0ea985ffc3d26f82d0fce8780c1206150305818765c2f2e0ab70507827bc153e0bdf0e9fae6143cbee22d6916c7ee5c489922d8a62ab113c45b1e650627af0b5045b1d150f0aa83c3785be1510b32879942a2a1d450fa287ebc3a5e08630b06826e5085a177d2032bd103085bde1105297e0b611e2a82cdc16c300410821f9747ea8225b505b0801040485ffd4d9a1f010bd087e8410c20c61047382b9c2c2e1d170f4b82e5c10ae1e010484b1f35024a0b354bb0a5f363cca09e70fdca6a938f9b1e650ea987ffdbd9a14c50ea287d1413ce08170bf3b345410c6aecd39968282c1956156b054d87d6c3fb62b010a66bc735eb9a17530fd69938beb9b16650ea98274c2fc61ea5042985b6c2fe6178b0fd585fac10e22d390e8285c143dd2b1ccf8e6c2fd43ffdb1cd8b3285ffc3ffe15433680828743b1a1d7904dc82793bd9b1e654b66bbb363a2aa0f0d766c306c143617f3040582e6c3db6492ccb66c7ffdc2a23deed366c2004113a17ff6ba682254192a16950f4a82c5c146e0af70eb785c7c193e1e9f5c66add343cca1d530fff878543a8a1f450f57830bc2fc60863140585df414a616db0f6d85fcc10160bdb050dbbe13719b1e656866a8d3410a60c53043185df4185e1f457f52743362beab74d0f3287ffc3c2a1f4506178218c10a61edb04058286c131a17ad6f1a8787b6e9b45ed692c75d362ffecc4d062b826dc121e0bef04cf820fc167e8b4d059aab9652c929f38c5a6c79942ffe155f52a68593c298ab54cd1a6c5b6c13b617f305058552db349dd4d844e85a6c133617f3050582e6c13b64b8adaa6cec3c8bda428b0ffa8b5934a9b4c1353f4a26342cca1e650bffbcd950d2a09b919659bf542efa1f7d2c12823f492828f6105cd85e6c10b60a0b0bf98202c3c16156b0fad87f6c2e761dab0bb58306c2db60adb040daa9345a7216d547aa85cbc3e8a462cd526c20242cca1d530bff87ffd88120a1d043687eb41112f6e104e98769410a60a730b86b84542a85cc4dd286af435961af18d722685a7de519e44dccc6a61342cbe1f6f05c79304dc232fa54cc26c203418120b53461a85f14104a0917041b8263c9826a7e9668a85995e6ca869504dc8cb2df4aae455299e85df43efa08fd05cd85e6c3f36085b7a2085fcc10160a0b0f058591c8cf2152b0bb58306c2db61f8b043585d6c16761e2b0fed856ac103614bb169c87c1c184e8d8d1467a9b931b1b0c9d06418760d4dca1edd0eec990743c320c590b579cc5414f2c4d4ccc6c293c9826fa550bbeb9f43131b15f579b27c636193a0b530f8ca5a3411ba17030f8187e5c2d6e095f0b068300c2c460ca70b53852ec3d7608bb04a3bc6d32d1b0c090f32bca35351a14c5694682e25edaa0896cd46c20342cbe1f6f044ba2a36126ee244f946c2dbdd91a091ee946c2d4d791afa255646857d41266f6d50b2f6f23618121589049bbb236101ade34d646c302416a6fa250afaaac34151217d30fb78300c1122e88d042c8781c3b761d477a207a237ae1af441064e8591c3c8e1d47740c852ec15761dbb045d8309c3f760bfb04638209c3c0e1edd195cb36543a7a15693f1a75c3618021e65064e879741686f44147f4b45148cf209c158a28248b561b0c03351e72c3618020c9d0454832a429ee1ff70b0787bddba1a0c03449296bf37a1be7f50fff7743618020c9d0454832a4155216a90f738235c29ee1ff70b07b74534a1b1e650fff852e43a2a1e150fdc876e57c1ae7f55886829dde41a1e76d886f84343b1e15e76706784369826fe0d6706ab83417cdfe0dd7068233b7c1b1cd70b6b9304db4e2ae0dc34abd3939c1ba60d6b068533de41a0b8eeb06eb965fd32e6e12d96698363ffe0b355506a1d94149e1ecf05faac833d41b851574726a8362c1ae8e55372a1453e41b86955906d304de9c9d20d8f328327416a617ff0e6e82b743a460ca3055185a8c3d4608330619828cc2cae09570bdb8743c3b3e173f0aae82afdad221e9360068253c9826cd15700682cd5efea14b90edc9704d3bc9e00d85afa59255cb1c00d8f3287c643f729ff50601adfd33feb1e650a62a3fd569e20b5ec7fac2cd5efeb080d51da6dfd63ffea7f505afb9fd62feaa9a4d3fac2cd43ffe9a4564aa82fd597eaf1754cfa9ae056769cbf5f9aaade84113a3aef337ca6054a5f20c4b0bf98552c3d961d3b7afa8214c397a0be34dca82f7535a9f5f5844e8754c3ffe17a30ed18264d082a09d30a5ebd35439da0a72ccfac22743ffea87578ba8ebbcd70270816c7a85e8c3b460993420a852f42d7a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8090b3282fcc1816160b0bf98282c3c16152b0ed5879ac16961e2b0fed856adf27a16a5044487745ff41c53df0a8bd9642ebdf93dc0209417b727b1e650afa8899484beab5554a88aa3d1fd21515118082bf48ec20c2705138789c29760abb04dda0bb33c7b1e650f0a917b57161ce3d8600859943cca0c9d0ea987ffc195216a90bab853dc2fee1ff70b0782c3c2e1e088f302f87ff4158aed610a5c82f943f721db90514a918414ee1e7745f685e14154a14e90ff98302c2c16373304058282c3c160a250a928249410d61fdb0ad5829e4cd0209d305d985413107b16650bff87ffd8dba08f305798759411ca0ae50b7287b95e2b2f9795cd6bc7e567ba1757046b853dc15ee17f70ffb8283c2c1e090f058785c3c111e373345f687995262a1cc50401bb58367bb17ff776ea8f75dcb21d3ed1eefe775abbadb156a02b6685bcb2bb154f2ca15e5a702085f42d68cb2cdc85d5dd8bff82afc136e0bef04cf820fdcf31f9dd8bff857d523ba1cbf055f87adc136e0bef0f4f8267c107ecedcc8eef6c55a80ad9a17bccaec553cb2857973828217dedb9eedd8bffb6b44167dcedd8bffb9e65edbbd9a16f2c8dccd5bf2154f426e889938dbb08090b328754c2ffe1fff67ae87c242d8a1ec504e28285c3c2e0bd70feb85ddc11ee096f0ab7873bc2dde1eef0ef785fbc3fde9f5d0514be3742bea17f50bb7a13743d1e16454b8a6137763da1e64fc6ec79943ffe90dd4b8a87a3c3f72b0dd0bd6a6a942eddb0dd8b3287ae49b8990dd8b32879943b0ade9d0b2285dbc3d1e1fb9545267d762cca1fff0514bc7e39ebb08090ea985ffd24ba08ad065682ab42d5a169704cb82cdc3e6e1df70bfb82bbc163e1f1f0aef8777c3fbe0c3f051fb857572ba16650f3287ffc14521d1d0b4d87a6c133617f304058282c17e60b9b050d830ac13b6b25d74ae85d14125db95d8b3287ffc1452de58f4aec5994113a0a4504318214c131a0a5305eeb7533c2bb16650fff828a43ffede590e8e87a4c2d36099b0bf98282c17e60b9b06158276d74ba15f5592e8203414befa4560b26e97794ba0a5f7d228b7bd82cab25ce52ec799564ba1fb956226c9763f1e29cf43c8649762cca17ff69f68761429ca1ce54c2e82afc18ae09b7048782fbc133e083f0e9f82cfdbd3a155f422ea41642d7d845d8b3285ffc2c8ab54d0b27661762cca1e65064e82d4d5f3a1cdd056e8328c15461ea30619828cc12ae17b76b4885914129e1fb9639a6be762cca1e6505a9b8e7412661e970acb85cdc116e1ff7044f82f7c2fbe163f7bccb7a743d2616450b2f8213c3f72fa250afab78d3c73b16650f32822743aa6841d610eac6743f3a085d0f018240c2a060b030ecb85e5c296e0ab704f782a7c117eb9850b22829143f0a1e5f062787ee5f44af19d8afab7753633bde9d70ce87edd3d39e19d8b32859153d3a14e7061ba9bb43c6dde9d859abe9133d3b0c090b328799416a60891494e82f142f8a1fc5048b820dc16de15ef738285914148a1f8504c7820bc2d5e1fb90601a1e2460be8ac4c94ec5995213a1ebf78acbe5e5735a14bf0fcf8217c10eef09d0f8c85e1547a21e6f0606a73b5d13ad3811965a6f042ebe7ea3212faad556ba9e89d91329097d56aab5d516727c2762a9e85ad0afab7ab3213b16650f3285914148a1f85678e8795c176e0b9f0f9fb48b43c9dcf1d8400879943ffe8b1d0f8085e8411ce1d1705cb8279c3f72ab1d0afa85fd5bbaa1f16d58ee0494166a9aa4c58ec7994193ad51d046e87e5c2d6e0a4f043782cbc3f720c0306068a57c194e16a70a5d87aec11760a0716cc754763ccafe1d0afab64743f72158f54d285834171dd91dc48e82254162e0a376d528563b123ba9a50406a8473623b16e70fab873dde98a0c76d08eed894123e8a8d05c77f8763cca8e1d730e85b9c3eae1cf76916831db1c3b1e65044a82c5c146ed22d0ac7798763cca9a1d0e8a87ee43b721d8f0af3ba833343ba21d5e42858bd705af28d05c7824dc1806e8a5254ca0913443b0b356f1a70876180216650f328327411520ca90a7b8283c2c1e088f57f68591414ee1fb90b068300d524a1598c20ec30043cca0c9d0f49877cde2b2f9795cd6b668411520ca90b5485d5c11ae14f7057b8283c2c1e0b0f0ffeabfb42c1acfecd7f6ef2143dedcfed8b32879943ffeabed0bfa87bddd7da1d150fdc829dc108a17850abb9f6fc16edebedead6a4c5357dbd38176b0a2fb63cca1fb956fc829dba7db16650fff828a4100208090bff87ffdd9da08810640829442aa215090a7385d5c2fae0c370b9b852dc396e1eb70adb876dda80a1e934b76857d5f7821e6568f68535d63db1fb94916747b63cca16d547f4a73b556aa425f1547aa54446021f45061387b5c297608630b23abb35ccaa0c34cb76eea942c1afaecd376c799429ae1fb96a927ebb739daab5571d29097c89162301057e91d85e5db0c2705138789c29760abb04dd879ed05db164705e382e9c2d8e8c64ce76e08b43cc9eced8f32822743aa617ff6906b95b418ba0a5d0b698295c3cae0bb705878207c173e163f0f9f85a743ea61cbf4f2c8d2fc2db61edb04ed85fcc10160a0b05f9874ac2ab61e8b0ab5aedb52edab76d0fdcb5db36edbe9a56bb6ccb2c3c9d976dfdb6ba6943c9e166504dc9f20bf6db14b93fde6edb62cca1e650bff857d59ada1e4f1965af5b429721db92dd08573c1306651329da82594a72dbd6d8fff85fd43abefa550bbeb7a939adb1e650fdc87ffcbd3217f556228757bcadb08010f32822742ffe1fff503682a042a521d29059485ca439ce16e70fab87ddc39ee0bf704078303c3c1e1e9d05cebe5e43d26966d063b87ee5e98a15f50bfab98d42ded966d8f8cb29b5534a16f75d3685835cc69ba6d8f32874543c2a45ed11808eb9394db15f54a36859943cca1fff04dc85fd417ea25ff0b7bb78d43f96082b0edc85fcc101616774836874ac2ab60a915422651b62cca1e650fff826e42fea0bf50b4887a442deede350edc859dd20da17f30a958256d5089) (ReplayFast.packedGroup 6 0x3c1ec8e1c59943aa61fff70be82bcd80821ea5062c8274cb7923c1ed761c7994186a7cd30b238791c128e15470a5d82aec3d7609bb0bbd85fec3f7608c704e385a9c3af638a15314abc852c520a2f0ef2826bc1632acc30fc188f3cb8ba09230bbebd30b59871e2304da825b4b8b9f4c38b328b33c13520a250e61b10c4e04208cec261f85f5a20a091edc61c20242cca1d530fffbf50c3d8a09c50ae28285c17ae177704b785bbc2fdebf430514add0b7e8716650f32b85f43b0a1645052287a3d3ef21fcedba1ecd0d3c7a16650fffb85f43d260af35d2287a3c1372301578e8879ad6d0617f37b489409366871e6571a18f5ec3d1de3438b3287ffdc2fa0af34b8a7f50e3cca08f156a1878556d062e86d6a1c2275aa86085d0ecb852dd6505d54397b4b5c0c2ccae68368a1ae91413ce09b967de879943ffe1f170bfa8a02d6d061f4563e87450e1002089d7641874a416521f290a87b390c18eeb11d1d4c857d56e29ce438b32b85f42c8a09b90606a200c3ffe16f70bfa853343ccae17d2d1987d143a8a09771405875dc2efa23010b4c8309c2c4e09270fe5a6b4429761ebb0edd85fcc3cf608fb0add85e2d7fa1f4438b3287995337a09b947c18317c2c1a98430a8a82c542e2aa950cc21f85f43d269e3d55aa91d8484be2a8f118082bf5e5d9e0438b3287ffdc2fa0af32c1282e6c18b617f30a8587f2c12165e52c7c1c799577061f17764187454162a0be5060a878543b72e982ddc1c79942c1a8b835b4187854122a9d84c5c1da46ce2beb1410f32b85f43d264f4ad1c1c79942ffe99bd05288539c2eae17d7061b85cdc396e1eb70edb854ddad06e6830a5c87454162a0be5060a878543b72ae8374c1eda0de305a9838fff85fd429c2b182f8c1ccfa45b99b183844eb85f4b7420a8b0f4585fcc14160b9b0615960944eb653290f4c6ba0f1d06ce83859aa1ff31d071e370b06ba1436d0733e9118075a0e3cca1fb97341c59943ffee17d0579a2a0c3b0a16456f4e8535c3c6e0c03632262a0f748ad48343ac6ca0e113a1d53764187e7412061503058187b4c13deb98567de8797bd9078f030eb782c7c2b3e2f694a41b520e2c1a8802ca41c59943ffee17d05798787dbd3a17f574d28563c1372280b0bbe88c04184e092719f4852ec3b7616470add83004181a240b0b6a875543c8282355b6887d3b1e07930305778bda5ae07cfbd0b3287ffdc2fa0af3052fbe9152fa21e6570be87a4c1806230119f487d143a8a2def7ee864c0e2cca089d0ea987ffdd0060b230b918207da4061d5f0514859943cca1fff70be87a4c15e6de9d6081857d5d34a1e4f04dc8a02c2efa23010afe82bf43f2633e90b6d87d142fe61f2f7b4898aab8207280b0b3287ffdc2fa0af30bbe8300c460215fd057e87e4c3c9e16270b6d87aec2fe608fb05f9859943ffee17d0f4982bcc7142ab150f97826e46596656ae901c59943ffee17d0f4982bcc2caa160d05149d84c2efa0c030afe82bf4c9161e4f23b08591413721f930b6d85fcc17e632cb1c50aac54cad61f2ef401fdff42caa160d78016200e84bedd84f801f6a543ccaf0610b238251c2a8e14bb0f5d826ec117616a70ebda3ff42a2a1715782063ff6b6aa7e4afbfec30345ed29dfd55fea1ff43ede2d7b05c761ff62cca1fff70be87a4c15e617f5735c6aff62ccae17d0b22859943ffee17d0579b69c42cca1fff4cdeb85f415e61f6f694a677f62cca1e650ea987ffd337ae17d0f4982bcd4e0a1f6f5d2282e3c2c8a09b92d19824543a8a1f450ad78a02c2c5e177d1180857f415fa656b06138289c2c4e09271965852ec15761ebb0edd82fcc1816090b0f3d8591c398e0bc705d385d1c12ce15bb0bf98282c2a161d350fe5879ac1636169b0b6d87f6c18b664cb4e7e87e4c174609d316d99a554acd99cfd8b3282275c2fa08137268859743c4a17a94a68b66f3c9fb0c090b3282d4c3ffe99bd045687ab42b5a1dad049987a5c2b2e1737045b82fdc3fee1cef0b8f8227c17be17df0b1f878fc17a608df0514879950efa1fb90427bd5f5c2fa1e930b2a8583506f9877d8b3287ffdc2fa1e930579a95f4109e937d0afa85835dc8ad3050b2f64df7c2fa1e937abe8595506fb9d7d0a5d8309c4602ae44cebef85f43d261f470f638269cc385f57d8b3287ffdc2fa0af360ac8597b4afb1fff70be87a4dd34a0c03572285fd42cbde97d8b3287ffd337ae17d0f4982bcc166a160d62ca785f611e216650fffbdaf43cca17ff573eacaf33cfb0c0121a1830235cfb16650fffa46f51f3216650f3287ffd337af661050f8277c137e093f0f5f87edc117e14bf0fcf8587c10be08770eab87c3c1452ec7d0a8a82c542e2a3c0122458303479fdec7dca3e87995a8fa1d150f0a8cfa44f09d47d8606a861328fb16650f3285df41806d5811180857f415fa09b90b138cfa43d761d850f0a82454102a1d450fa29417c11f61e6f6ade823951f7a736b48a885d7d9f7b160d554a63ef62cca089d0ea985ffd337a08e504b2878942c4a736b196582fcc3fe60c0b16d985fcc10160a0b0e8d8272c10d6175b059d82d2c3fb61f2d04e9afe04ac6a17b1158e8284c3c220a7369d085c13ab7b16654cdeb66f43aca736b0a66bd61524b2175eecdee8104fdd999bd8fff82c35107a1d2d675ea7af5037af66148dec54a411ee0af70507b38f3037b17ff0f07877bc3a7ed6bccf5ec287c117e1f0f6b5e73af62cca1fff7b5ec2b9c1452d2e0eb5ec5ffd957a0895058b828dc15ee1d6f0b8f8327c3d3e1d9f3ba587e7b957b1e650bffa4af5657b0abf062ba7eb3257b16650fffb38f5f97a0a296a027f2f62cca1fff051485995e2b2db156f2cbde65762a9e596d68b9c15b342085f4f1eb5cf43e32b93d7b9e8759411ca0ae50b728e5646e66a0bd70a885d7c6596534ad05ec79943a8a505f0f37822446596534b3f76830342ebe177d2b4d7dcf70e7a1d85629e75cf6571685ad6ac08fff58c8a2264c39ec79943e32b93d629e875143e8a505f0f378b07d267a32cb3003a2503267b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe2538e91876dc3b3ea292c129c2e5c396e0c9f0f9fa824b38a799bd7111a1c4df0a694535149828ddfa86151eca29e66f5c446871305dbbf50c2dbdf853ccdeb888d0e260a517ea1854db50a799bd7111a1c4c3c061797055b8283c13de173f5c618537b00a70c010604859943cca1fff4cdeb85f415e6e2237e89a1c4d45261f810bd08298412c20b8904cb87e5c12ae0a970514a4e4da0c61fb90601b06954e0a0896c9c9c5995c2fa1f190b22ae64c2cca1fff4cdeb85f43d260af37111bf44c2e5a092d4389b164c166a17f56c547164fc446871367de8225b732716650f3287ffdc2fa0af37111bf44c29721d15058a82f94182a1e150edc82f9d352632cb5c5882fcc18160c270bf98282c2976152b0ed5879ac3c561fdb0f3d87fc54c5296290468b45033527e2234389aa60c112e0c0d0b2a9e18c460217c310678309b45271e654cdeb888d0e26e8930b0b820dc29ee15ef060f853bdd9061d150f0ab888dfa26b8b106138249c29761dbb0f3d856ede081e893ccdeb888d0e26a093047382b9c172e16575c618325b412787137f8985fdd27c5ff13c389abc4d1e260a3f17b4a168b5e27871317b4aec4b1e27b71317b4b1c4b6e2799bd7111a1c4c3bbeb8c30faf71c4f9f4687138bffb93f4107dbb138bff87cdd6a4609b6f589c5ffd337ae2230a9485b9c3eae1f7705fb8303c3c1e1d0f7ea1827dbfa2717ff4cdea944c2a5216e70fab85ddc3eee0bf706078783c3a1ea4e304fb6944e2ffe99bd688982c5c146e0af704b7875bc2e3e0c9f0f4f8767d49c6151ee889c5ffd337a8e130b628785c3fae08f70e77b784e3dde1def0ff7823bdc446b8c2c709c59943cca17ff0fffa66f5c2fa1e930579b888da8261cbf055f8215c18ae1eb704db8243c17de1fdf041f874fc167e0adf4171876142c8a1f850522bb8942c9e0c6f0b97af6242caa1d1550717504f337ae4fd74098780c2f2e0ab70507827bc2e7ea4e30a6f7a04f337aa0130e918795c176e0b0f040f87cfd49c616ded009e66f59fc609970f9b85fdc15de1ddf051fa938c3ebdcfe3f1f1859943cca99bd70bebcf8c2c2e17d7041b853dc2bde0c1f0a77a0b8c2c8a098f0fdcb888dd905f3e3c1f18595c3b6e93e397b4b3e8bc7c70c0905c48255d07c70c010b32879943ffee17d0f4982bcd05c61d850e72859143f0a0a456f4eb278c3f0217a10a7387e5c2bce08970fdc820351869c9e38400859943cca1fff70be82bcdc446a6e3677182c0411ce0b9704f387c5d2f9a1fb978ce73b8f337ae22367d182944396e15376b418535b4dc70c010b32832743ffe99bd70be82bcc11520ca9055485aa415ce1757046b8583c16ba15f759d1abfb305c72f690bffa66f54706c4e30bd08239c15ce16170f4b82e5c10ae1657064ba938fc446fd42e271c5ffdff46a8e30f73853dc3feecfa304876a38e2ffe99bd47318315c136e0bef041fa038c15bda0e39e138d6152ec580e38f3285ffd337ae22373b187c659d06155f0b2a85314784e3d3d4bb1c7fd41269e7638b3285ffc3ffee17d05798593d0ac60b350b2a85ae53d4a86950afaa179465965a8d67318282c3d160b4b0f1582cac1956156b0ead87f6daac6177d7021ae58c139dd5638f3285ffddb86172f0fa2b428b0ac717ff67418557b72c70c010f32b888c126ab1b50b238791c7a7a14bb055d824543bca08150bbd827ec2df63b8f0f2085c443ae273b51b5b7398fe8ca08bac731c2d4dc9fae6630f1987e5d9f45e663f23187c642cca1e650fffa66f5c2fa0af37111a898d9f4608370a77ba00c13729ea50edca9b9344c70c090f32b888c17128c63059aba5f429721db9769182f9b18c716650fffb85f415e69c19044b7918e18121e657111b418c3f72a86305c4ba5f59d060896d431e66f5c446cfa3041bba00c29ddd063ccdeb888c2bce098f0e6bbf50c2f1dffa385a985ffc18660a3304ab82afd9f470c010b32832743ffe99bd70be82bcd0b4608a9065482aa42d5208d70b0785c3c16ba15f759d1b048c3dedb3a38b06859552b46fda3060196bf47ace35c4fed1c59943ffee17d0579829dde7c216454a888902c2c8e26616fe16568e3cca1d150f0ab7f0c481585a3864e82d4d337ab5234d518328c154616a30f6fb1a8c2c1a16557111b24a43d7608fb0f7d8e2843ccae22368518902c102a16470f238551c29760abb04dd822ec3b8ee8b4e351c59943ffee17d0579b048c16bd9aa38b328327416a61fff4cdeb85f415e6df230b8187c0c39bea8a35e51b048c12bdbca38b068595556ca1e657111b428c2a2a08150f118329c154e16a70a5d82aec3d7608bb0bbd85bec2af6094720656a28e3cca1e154851858342caad0a3f111a9cd3214716650fffb85f43d260af37111a932412bddf23e391859943ffe99bd70be87a4c15e6e2235c618317d4e0a8f15585c71c8e2cca1e650fffa66f5c2fa0af3711182cd57186160d6e9185e3c2c8a09b95e91a1a55d2fa85e50edcb17937a47e2237a217748e3ccae22358f67b48e2cca1fff70be82bcd0d2a8914da91c300418121e654cde8754416a216b70bdb874dd02461cd70fdc859943ffe99bd70be82bcdc4460c031727b06958247a70543fe6048e3ccae2234511858358c461d150f0aa79f43cf61d7b0a5d826ec184e154711808d7138c47298f7111879ec2af614bb0f5d8309c2cce16a731486288e2cca1fff70be82bcd82b20936f111c3004193a17ff4cde82254132a15950eca82e542dba1d170b8b830dc2c6e1cf70ab782dbc3e3e089f054f85a7c133e0b9f0bcf856041702175d0e8f8bda43ccaa7c30e8a878543f721d8f7be185834186adfc38b238551c297609bb0bbd875ed5e41f7c38b3287ffdc2fa0af360ac8247b4f87dbc30b32b85f42c8aeb150ec776f0e3cca99bd0448b75a42cca1fff70be87a4c15e61f1904dca0f0db4e2f28cc1e1c7ffdc2fa092d4261858355d85edc38b328754c2ffe1fff70be82bcc13520a254020826643f960a2b0bf98782c173615db48e18d14c3f460ba304c18274ca86a) (ReplayFast.packedGroup 3 0x2ffe99bd4389b834c2d8a1e170feb823ddbc25e0d38bffa66f5d626e6530e5f8215c18ae1eb704db8243c17de1e9f0fef874fc15bedb5350a9859943ffee17d0b22828a566a5db538b3285ffc3ffee17d0579bf44d4e0a155ed9a9c79942caaa953048a87794102a1f4544a98902c45fe0c017111a1c4c481616470f238551c29760abb04dd822ec13f616fb0ebd8ee3c3c821d7118608dadb52a71ff54389b428b12a716650bff87ffdc2fa0af34d1885cbb42a716650f3285ffc3ffe99bd70be87a4c15e6e22343898f09c2c9e14c51d87bc185dc49e653d429a694db4a614e7058b8795d00a5da53f129b294b34a717d70eb78207d00a5ca53c129a714c15ce1757057b82c3d4125))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| neg 100 ||| neg 103 ||| neg 107 ||| pos 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| neg 100 ||| neg 103 ||| neg 107 ||| pos 108) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| neg 100 ||| neg 103 ||| neg 107 ||| pos 108)) (b8 : f 8 = true) (b22 : f 22 = true) (b36 : f 36 = false) (b68 : f 68 = false) (b76 : f 76 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b107 : f 107 = true) (b108 : f 108 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 72, 136, 153, 201, 207, 215, 216] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| neg 100 ||| neg 103 ||| neg 107 ||| pos 108).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 72 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 201 ||| 2 ^ 207 ||| 2 ^ 215 ||| 2 ^ 216).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h216 : (2 ^ 216 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h72, h136, h153, h201, h207, h215, h216]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 216/2=108 by decide, show 216%2=0 by decide] at ek; simp [b108] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, false, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b100 b103 b107 b108


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xc78347a00dc0f5d86d700d743abb02ae00ae879703976065c1a5d022ee1b9c0d9d0ffe07fec0ff837fa0bfd80ff077f41bf80bfb0cfe074e8127786270227401383e3b0d8e058e827f601fc031d028e008ec3438043a1c1dc3df81dfa1fec0fed81fb00fb41bdb037e0676813b063b61afc0d6d04b6f879b029b415f804db00360fd683eb607ac0bad06d6017ec0b58335a09adc3558395a18ac0f2d86cb02cb4065b0e960496873f033f6012c1e2d0316f0d160516860b000b61fcc07cd05e6c3b981b9a05cc01cd83b301b34359b8333013f431f8119b0066047e83d36074c054d04a60726c0c98349a0a4df8713031343098109b0fc607c681e360b8c038d0ec606c6c1318031a00fdc3ef81d1a068c028d872307c341e1b03860d8680c3074360d0c050d0c86f04860086878303836060c0f7d0d06c1418041a1c0c080d81fd06fd417eb80fd077d40ef813eb077a037a86bd60af402f50fba07bac16e83aea0575f053a013a86df071d60b7c0c75023ac30e810ea00741fb583ed01ed4376b80df02ed407681b6b02da04da87ad60eb41ab5065a025ac3168116a00b5e1f340f35039a0d9ac1668066a1d35834d014d43268126b031a0ebe870d7061a021a860d020d600340fd503eac07a83baa09d500ea0f6a81b57f0d6a056a80b5073560cd404d50c6ac1af83eaa0f540b5587550155432ab8255005541ca80cab0d2a052a809561c540c55022a042ac00a83f2a0f95e07941d9502ca0ccac03283d2a0e9581a506a540528392b064a024a86257044a004a87c503c5607141b15058ac06283a2a191409158045078541c2be06141a15010a060ac0828302a0815815f000543fc81fcb03f20df282f9701f20ef283790179619e401e50772c0dc815ca1ce40ce581390639411cbc01c83eca0f64036583590159412cb00b20f328399019961a640a650632e1864086500320fd2c1f480f4a1ba582e900e943b481b4b02d20cd280697e0ea406a50d520552c054832fa04a5822903c940e48364b059201928749706920292825f004960624017d0d12c3cf8144a02241c25830901094304bc0b881d8a0ac402c5873103314098b0462006287d103d1607440b4501a2e1d440545073e00a2c3c880c8a0a4580910211400883f0b07c203c286e17c1708070a067c1d8583610661434fb04c200c283a101a161a840a850142e1884088500420f82c1e080e0a1b0582c1014143208120b00820f02818178681028140408380b060206fc817e619f809f900fc0f7cc1df035f20af9c14f839f20cf818f9803e07de41ef303bc0dbc82de406f03af20579fe19780679013e043cc38f80f720c7d82ee076e41b700b730cdc00dc83ae7023e055c80ae072e60cb818b90c3ec01701e7207381b39864e004e410fbc1c700c721a380a39808e070e41873021c0c1c820e000e6007c1ed9076ce06d804d90fde0facc1eb00eb21b5982d600d643ab01f7b00ac0f2c81967c14b004b21c580c5981160616410b3002c05cc8766036660598199904cce01981e99074c034cc3530013207bd86ef02ef41e303633018c01de876f7836f016f4343008330c0c040c87ba60ee81ae901740e74c01d01ed20d69c32d012d201681e69839a019a414d304340034866f07ea60fa807a90dd4fc175007521da80da9816a026f4037b0f5e075e81af03aa606a81aa90554e02a80ca902540c54c115001521abd82af00af40c501453011403e486f2782f2072f40390359305640164873260cc804c90c640464c01903e920f49c0e9036920b4803498752035240a930f240724809203126044818490424f832f0012409783f1307c403c486e260b8803890ec406c4c0b1033120989c03100d121a880a8980a207224191302440c44822203426050809090f04f07040d048302010260808000907f8c0fe017e21df005f1807c07bc40de380bc073c431e011e30fb803b8862f608bc0b7101b8875c035c40ae3f865c002f412e03e7b079e0738819c61a700a710e380238c00e03f620fb1c0f603762073c1db186cf036c4336304d800d881ac00ac61cb008b10058f0d98059880cc074c60d3019310098c3c601c6206301a31828c008c43863860c020c400603fa307e803e882f4603d009d1059e00e8c1da00da21ad1f0568016887340334618d008d10068c3ea01ea207501b5182d4035440aa386540254402a03ca30728032880cf61a500a5101280e28c18a008a21851e1b900b9101c80ec8c0b203322099187a403a440d20152306480248862470448038886c403446051019110e9ec122002221e11040807f081f87e0de005e10cf004f0c03c03dc20ee181b806b8405c039c30c70007087d8707b00db082d800d861d6005610f30c04c038c2046018618218001843f43c1f400f421ba003a18768036840b430cd004d08068034f60ea01aa10e50e1b201d2106900290c12401c4206218688028840a78184302100c1082087c00403f820fc007c186f002f0407830c9e049e83700270601c01ec10360e1ac00ac101600e60c19801e82074186d002d0406801a830ca000a082907804f07104188008830c200fc083e0607800b8101c004c0c03003d021e3dc35001c7a0a8002818720032041a030c80048086804040008020801ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48705638131c3d421d988ddac2b1c178e0a8702238255c1dae1a508f5ac2b1c3e120a870b3844ad61f860a830da0452d61be20a9d076983ffc0822130504c8856641c96094b068583c2c1e560aeb07cd83d6c160e0d2b06b582e6c1ab605070baa8287415da0eed09ca83f4c1c120989058183acc1fb2097504a68377429f1175586f883b4c1ffe0b1d023683eb429ca0e0907e98392408860b73079c83c34139a0ebd05b4834d2372b0d7d052e44e561be20415076982a941d4a18088f4ac10041be20415054e83b4c12c20e61070482f2c1f96042b07158342c1e160a8b05c58366c12b60e0707dd8122c1b760a07024083f4c16d20ea50581856a41d66156906fa82fd41f260a5304de8297239cb0ae305d945396082a096506b2858223ecb040106f8810541da60be104f087f643d4a0d0b072583c6c29d20921024082c2c09160f0b0545824ec08560ded0704835cc234b0aa5024a47a9608020df1020a83b4c12160bcb071d812041c120ded049082a941ae614e9024a82d2c13160e9a8b12c37841fc212c50bac8342c12160bcb0235812041c120e590490838a4154a14e9076c8252c1e160d6a8962c10041da60fff050e82bb4141a040d07fa871141fa61fd102038342c15160e4b02458626429d11c45820a83a9416060e7504ad82d6c1a160b8b0235813ac1cb20bd888c2c2c34121a0f3d069a46a1609020b0b024583c2c15160ecb025583bac080e1eb88982c10041a7604bb06858262c12160b4b04c8836441b420e21024046016082a0ed307ff8287415da0fd3075282c0c2ad20a3504ba47be61be204150769879e41ffd1cf984948297229f30e29051a463e614660f6304b682eca2ef30e9d04e982a0c1d06095d051982fb422d11e798f5c828741dda0aed070483f4c154a0989058183f6433020e2904e8476e61dda0e088adcc13841b1119b9855282e8417b11eb986f8810541da60fff058e83eb408da0fd307048359408860f39072484e0416d20eb0889cc1004080e1a59054582684091604808a1cc3b4c15660f3307ec47f6608020df107ff82f8413c2175906858242c1796048107048248408da14e9058e82d2c131604ba8bacc10041be20fff0725834ec17220b1d0490811b439011a59820082fec080e0d0b05458392c0916099105c88278431311d998ab8844222b33040105e5810ac1a160a8b07258122c1b22149987108626612420480884cc762439e21de9050046c661be20415076983ffc143a0eed0576838241fa609a504c482c0c2ad20fd904ba83acc1c820ff90754477a63be211088af4c2a6c092919e98f50847a62ae213608f74c37c41da61c6907ff44ba62a621029052c453a6082a046107dc82e423ed30401020a812041bc21ba88eb4c3e841721156987018128c1d65116984c98390c1de51669820082a741baa0a4c8e34c36b4175a18088c34c2a1c1b0e0b57022b84ea237530fb906c844ea60846134107e1456a6153a0b030759839d41f6a0aa306ee83984146914a98824810523153095d023482a023e530415076983ffc1be60bf307e9454a617e20b27025382a1c170e0ac707a387a840a120bb10778440a614020e9d06d4826a42793095d070c82a022b930a010a988296408320ba9054046b261be20ed307ff83bb415da10c98704829b41fa5174982438261c1f0e0a8706c38111c172e04d7074b8450234930efd027e8257238930be10a24c2e841c11184985768582220930fb90bc447e261e3a178986f88364435120b908ec4c121c130e0a8706c38255c09ae10108d44c112415120e088e44c125c24e2188986c38271c3d411f09850082b1c138e0a8706c38251c130e110984f88782614620a808b04c37c41da60fff023683eb430130e0907e9838ac17160a068df8c105409920ffe8ef8c73c41de2157104d882b1c34420a8704ab8404239e30947026382a1c088e0b5706ab8404236e30ab1072244dc61a661d71853983f4a2ae30bf10778827c4136217c08b38c251c1f620ef08938c280417e20b17024b83a5c150e0d8702238251c138e0f870778827c41fa20a310284826c415011cb1874e82c9c172e042307e1854c414b20e3d023e825722a630a1504bc8116222630bad06d6858c61c121a3184f683f4a24630df1020a83ffc16920f49070447f461da60fff07ad82fec1c1a15d1857683f4a33a30a0105f882e5c08ae0a8706c38121c158e0b4708c8443461ffe09ad02308127408ea1741059d45546131609fa8ca8c280417e2043105e88698234a30e9d0b088274a38a30a0105f882d5c09ae0ed705438361c088e094704c382f1c23230ef104f88668415011a91854382d5a25230a01058b8125c1d2e0a8706c38111c128e09c707c387d822a230d570f708111c1f6216408b08c2b4c09a604930549828cc14c6095c8808c3a7413a60ad302698398c1ac612c1051946786150e0ac70f5047b861402095706ab82a1c088e048705638131c3ec313a1054045d86092a0965070444d8614020bf10778827c417620fd10518869860a120a810e30c271c1b0e09868c30c2d5c34420a8705d88251c1de113a185f883bc413e219a186e884686176205088f50c2fc4142a0ac9076481422394318c1058e4528613a60b17024b82a1c1b0e0b9704ab8135c13860ad302698398c2d8116218249828ca34430bf105ab83b5c150e044704a382f1c398117c187e88142237830bf105cb8115c150e0d87056382d1c398116c187b9828ca358309b3051944b061e26095c8e60c14241fa209f08c60c11b41c1110c187f6835223e830dad07e945d061e160d5a8da0c250c12b91341874e8274c15060e830d404450608461a4107e145906098e0ef08d20c250c1d3a09d304ae8120c16860a328fc0c2d0c1d060a328dc0c3a4c09a51381820a811941ad20f388cc0c1054164a0a2907ec45a061a86095c8d40c25741c860a328e40c12041c12048b0545810aa3e030a1504e98102c14160a328e80c28041d3a0a59022c826a41b520be907f48257428030a81074b8111c1f0d) (ReplayFast.packedGroup 6 0xfff056e82d7409ba13bb06f8810541ffe0e09056883bb40a0a0b0505bc8385409620e48893dc100409020d2104858342c08951fbb820a83c641b8a12aa89ddc11b41f4209748addc10041be2041507ff8382415a20eed070283c341c2a0dc10ce647cee08020a9d096d836442bb60481048582c2c1b160d0b078582e2c1e9609ab020d813ec1d560bbb056884e8c22360a5c8aedc37c428260ee104d58382435b70d0b05e544b6e1c960d4b068582a2c2fc60bab0c0545d6e082a0a9d07698446c14ba0d7d0f4d812643f360e5306898104c16f20fd30252838123f370415076983e4c1bf20ea304de8125412e60fd28f4dc1054153a0ed307ff83a6415d20abd05bc83ac41ca604050751838541fa609ed07244446e153a099d059482df41b460e9902828394c170a09e88ff5c1004153a0b9107258252c1a960d0b078582a2c12160a5b075d8356c16f60bab077d82ad43956166b052e835f413320ee90240834a424d5166b854e827742f79126b820082a741da60fff07948290414ba0d7d04cc82af41ca60463049983eb412e916ab820083684319512ab8855850aa39570a9d0e05862ae274619328855c1054153a0ed305118348c163e1643023082c943b460a050a748106c38571e9d0a49450ae1c3e046109f987f2e1be204150592828a43b4614e904c88388429260b0b08fe83c2c1f120a4b05084632e1f421c8b0ea583784090214430b614752e08020df1076983ffc260a159906c8838241c960eed068582c7412160f2b07ad82fec176a0fad024082c34121a0fd306e0825cc33991c8b86f882a741ffe0e210a4983c44161613050acc83c2c1c12045b026d83bb4163a0bb508c24702e1722129d06cc4602e16fa0d988805c28841d720a4706c383e9a27e7040106f881054153a0ed307ff8118430a613050acc826441c96094b06a582d2c1a160f0b05458262c12160acb023583d6c1d760bfb07c58132c1ad60bab074d8524c1cb217d307e982bb4163a046d070482d9430060495059283b4422660d8507588370413820f0d04cc82e0c32670b7d052e444ce08020a9d0ee98287c170604b1052e812041faa092904a045f4e082a0b03075282f623ba70415076983ffc30a6130504c88392c12960d0b0785811ac1eb60bfb0583835ac1cb20fd3057682c34163a0db50cc082f64143e0e15070982dca30a7040106f8858940829179382008392c3b460d0b02548450a33270a0106a082d041309169384e982b4c09a609630b104524e293204008c49c382408da0989049582cac1a16098b023583dac3545111385e5828ac1a16098b04b5839ac3545141382008388415320ec106c845f8e08020df1054e8242c17960ebb02408382414ba0e21077083ba42d3914e38f508558a31c7048704c382a1c1b0e094704e387a841de11563850082fc41de209f105d883ec40a120dd105404518e13a60ad302698298c2c4117a384ab867842a2113a3895182a723b470e4b04a58342c1e16046b06b586a8e1cb20ed88951c3664167a0a988a51c101c3e5118a38200837c41da60fff07258252c16960d0b07858262c12160bcb05fd834ac1ab604bb024087ca4163a0da1057683bb412ea0fd30704812cc3d870d5104c445b0e08020df105c8836441b420fa107f0872023e870a87058b45d0e35221f008da1c28cc16860bc28ea1c2e441b220da10efa4450e121604808f21c28a41c3d16438577828a4163d12438a748120428871e9d07254610e1466104386c38135a3f070fb9020a45e0e33da14e88dc1c1054153a0ed305118388c1a46041f054f82c7c08ca04c5059281114140a091b06858106a36070bcb070444c0e1be2041507698122c1516042b0203838241fa60f250732847f230070df105e583cac339a0e088dfec2d2c33da098b05f983a6c092911fd820a8242c09160d0b054583c6c080e126c8c7ec260c13860b97022b82a1c1b0e0487058b83c9c25d1117d874e8349c164e0b97052c8270c1c7a0e688c3ec280415720421025c45ef61fba0a748ddec10041452198104b5835ac1a160f0b0485836ac09020e21027482a62317b149d0b9e83fdc3859173d820a828541d3a09d307ff8667417fa0ffd0201813dc1dee094f04d78397c087e0a7f04ff859d415a604c905b18247c2eba09c30761826e41cf2097907f783dbc164a0ec508ae45d76172e045705438361c158e0b470cf444576131a1a5d0fe64597616f20a048d2ec1004082a046509f68388412421139024087ca4121604950acec342c1e35199d823b862b2233b04810f4ec342c1215169d86c882a64253b0d4b054582eaa293b0a1507aa811dc38d91f1d874e82b4c09a6101106b182d5c12ba0a87053e82c9c2a611a1d820a82c1408360a1b068583c2c17f6049b093646fb6089a13a889f6c10541ad204650bb6467b6082a0ed3072582d2c1a16098b05fd83a6c3e520fd30732812522edb04150592828a41532156d84d582eac1a160a8b05fd82a6c24db1f29024a471b61d3a09d30e16859d43d420ac704e382f1c150e0d87022382e5c092e0ed7080883ff4080609c28a56c361c168d18ad893884262215b0a01074e8251c1e8e0a8705c38121c094e1531052c858b608320a190c54448b61b0e04968e16c3a7413a60b230b3a82b4a3f9b0dff024f859d4370113cd8232812523b9b0b2707c385722339b0fff0776839223d9b0a15056a861843e0112cd824082da41a7114cd87ff83c741dda1c4c8fa6c274c162e04970a5082a1c1b0e0957026b8134c15a604930d604493616fa1b948e26c3ffc093a1849078e441361ffe0411098285664321a0e2106c88392c12960d0b078582b2c1e560aeb05fd8503409960d2b06b5828741dda0aed0f4a87be2321b04010dba850341a160e4b06c8824843509140d879582bac1f360f5b05fd82c1c3e5217548efac10041be20be104f0812041216048b068582a2c1c96042b05c883e841c111775878583fea36eb0fff050e82bb41dda1e95089c852d23ceb0fb30519459d61402095706ab82a1c088e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d305a18250c590127e1850a810941c3d2be185728142267c3155107d548f8608721f010d488269a6bc30db106a249786172e045705438361c158e0b4708f44bb8612da1ce49b70c715c14b126e1854e83b4c12460a4c9970c2cb43e9922e187508382279c30d3b024e4b3861ffe0d4b079d87e2271c30a9d07698288c1c4609529fb0cda841ffd2f6184ae82c5c092e0a8706c382e5c09ae1f0105e14b58615160f3b078e49586150e396185538369c12b20ab890b0c3a741bfa095d0fa18365a4cc30d0b075d4e9861a1609aa9530c285413a60b5705eb87c0468c30a3305a182fb41dca0ef29830c274c3e021b429fd0c3ffc09f629a1077d49e861aa60b53020982a8c1fa523a18f80845027b430b8305b94b686162e0e9705438111c3b9929a1868582a2c1e76049d078e8da8608da0fad1d50c37c41da60fff05e582fec2c612ca186f882e441b220fa102248382261430d5304858342c09f52f21850a82c5c092e0a8706c38279c138e3d218f5083b525a430ab5069d8342c14b53921874e8274c147a09b307714f88616ae0ed705438111c128e0bc70f50813c244430df1076983ffc1d760dbb068582a2c1a76042b02038bf06093a0f1d023683eb42c612bc187c683ffa67832c41020a48f0608f204149ee0c10ac1c112dc185f683bca6b8304610ff549706598214cc9ce0c410c3e0129c18200837c41ae20971052883944688126c1858b8125c150e0d8704ab8135c2d252cc18200837c41a7604bb06858262c12160bcb05a582e441b220da107d083f841bc20e0905e783a7c090125418200837c41d760dbb05dd8342c15160b8b0725810ac1b160d91070483b8409012c418592827626883048107988382270830a9d0c558366260830e4b04a58342c1e16046b06b58396413b12b818272827940a1204f9049883a126b030de102404960608020a9d05e489a02630304150751812941d652e81855d82e2c13352681820082a741b920a99076748a060986044d06e14b2061466095d09168135a7103044d077a4a2061d0618429840c2e3c1a5e04df020a8285408ee04bf04df837bc1c3e0f9f075f824fc1c7e0e7904e2864fc39121ecd1600829543d6a18610cf482d1c1b0e04570df64b00614020a15074e841fc15060e8304ae8350c3afe0a8704a38245c172e0e5704eb867a41f8609e304e387ad416ea04f506c383654159a09870ab7878223aff0a1504e982b1c16ae1ea10cf4828cc168e0de506c382f9c1da9107f874e84afc150e0ac705ab867a41a8e0b4707438361c1bae045709cf44afe1d3a094705cb8275c33d209c305e38350c088e095d076b856ba327f0a01050a8355416aa0e9507ca82894178a096f078f8447c2b3e18df058b8125c1d2e0a8706c38111c128e0fc704e383e1c239e0a808c6fc280424be0a810d4782e5c1f2e0457054383a1c1b0e0ac7021382d1c239d125f874e8121c130e0a8706c382e5c13ae04d709cfc270c2b5e16808acfc105414060a2905928527c124209a10ed182e42293f0df1020a86ef417421f3b07888524c2b3211fd053283822223f0bf107d8867bc162e0f17024b82a1c1d0e0d8704a38249c138e0f7107e88573c0a1119ef85f883a742d5e0a8704a382e5c13ae0f7107e8855bc0a120e110ce78257415061a8e8ab7c3a741d8e0dc705e383a1c170e044705d383a9c1dae15af04ae8350c30fa09c304c1825622b5f09d305418270c1e8618f88b57c2fc41d3a09d305638389c16ae15cf028483f441ada18cf06a382d1c1d0e0d8702138345c08ae0d8909d482bd41eea09c3056683d0c1a860a3307b1825722b9f0e1108604673e1e6a17f688e7c2fc4146218cf05d8814241ac20d6d06c44633e142a0af106aa83dc22e9f0959025c46d3e082a1fbb070f827141d7e15f7074084fdc167e0bff055f8285408ee0b8f026f834bc097e09bf04b7837bc1f3e093f04bc82894251d1a8f82618270a251f0a010b9b8715c3d9a153105f482a04098604870543845f22a1f040106f8810541ffe0b250bc9812a42d8609910889836041fc218928bfbc34641a86100a89fbc2cfc3dee17868afbc10042dee127b092147bde1f3e1db68b7bc5edc1d460df1020a83b4c1ffe04610592861dc1c960b4b06858262c17960bfb074d812ec1fa6049506b982d9439411877820082e44098209908bdbc10042b2e04c10d9b476de142a0e9d023b82e3c09be0d2f025f826fc12de093f057e8289413fa1b868b9bc715c3a011b3784fa870da266f09f1077883f442341193782438261c150e0d8704a38271c33d11c3786f8810541da60fff023082c9413220e4b04a582d2c3b460d0b07858262c15520bcb02358296c17f60d6b05cd8356c1d360e59055a85f4c146a0495023a83f4c08da0b6507044715e142a0b270253854a4150e0b8707648121c158e1e968acbc2a742b4e099d0d4b47a5e1e8e15628b4bc3de412891a97820a83ffc24ce17e7023082c9429d20e4b04a58342c1e160deb052d8132c14360b9b06ad82de4156a0a350702811d408da0ad08bf3c10541ffe0de1071a836441c96094b05a58342c1e16098b023583d6c17f60d6b05cd8356c0a0e04bb072c81184164a180505ec82c741b6a090c8933c10541ffe0b250a748252c33da0f0b07d682c0c0a0e0eb28ad3c629c1a160e4b0a7447a9e082a0ed3070a812941c8a14a7870983f4a314f0df1054e83ffc17960f2b06f58296c1eb60ebb05fd829743b8e0de1077082ad41c12046d07d082e4412960f0b06ad8591a3b8f0a9d07ff8364412960d4b05a583c2c1516098b02658286c1ab60507077d83a6c09761507055a8491c08da0fa10b23c11d41dba0e748923c37c41c120ad10a4382de4155205048bc3c2ffc157d1b878e4482572270f0a1504b783c7c144a04e506f482d141f320b27054383d9a290f0415076983ffc14ca04b1024a83924094a1a308a83c37c41da60fff0d7d8394c27f60e09077682c741f5a0fd302398384c16f215ba89fdc10541da60fff023683c94163a15690ae846bee153a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31f9874e82f0c08460dbd1b7cc27f412b926f9850a8395447c12af9854e83b4c16a60d5306d183a8c1c260d1313844a3e6153a0bcb02158342c151604fb06dd82d4c1aa60da30689829727af30f69052e4b5e6157a0a5c9abcc6b6c1a75257984f383f9c150e0b8705ab8295c60c12e7985f882854152a0da50779810740a112279856382f1c150e044705cb8275c1dae2ee11830481e646122f589fdcc2e945dc12fb986ba82a326f732639028449ee6164a04949ddcc8f6463512bb9874e8257442c22ee89edcc3a7413a60a8307418b20273730bf105638299c1ece050907bc8d7826d7309d30741828cc16ae04d705438361c128e0fc704c382f4446720d88985cc37c41ffe0ebb06dd8342c15160d3b02158cc641a39233985008358415020fb11e1c494e61be20415075d836ec1a160a8b078d810ac2ec12639851983a0c12c60b6d05d9488e640223d109e1cc7a8416e12c39874e8274c12ba3d1114408125a60730fa305a6480e671d209aa9fecc37c4082a0ed307e9839b41ce60e89024a48f661be20415076983ffc13560dab05d583eac1a160f0b05458262c17f6043b054d83cec13f60b5306a98128c1fa60a73073983474092a0e8907364bd661be20415076983ffc13560bab07d58f9441a160a8b04c589ac41c760a9b04fd8374c16a63aa9132cc2ccc1a660495068e8896614920dec9e2cc12740976098b05a5875a270b30ba105c84a1661be20e4b0fb48364409160fe105458f70277333a61075d4ae664e320f1c99ccc12741e3a0df1076983ffc1eda04ed08644a666145233c098ccc37c41216048b068582a2c1c96042b05c8871241b21229982568694279330df105c8836441d4233e89c4cc37c41da60fff0f948bf027e330dbb111082a2c2945271986f883b4c22620ffe998cc27b41c11231987ff87ca4093a0fff0f9486b241e39291996708127262330fff07d0811b41ce92e1992b082e5a6c33041507ff83fcc783204950ace83aea7833124d054e4b066082a0fff024a8ba04093928199df48120260330a8706c38111c128e098705e38558a77d30e2904d083b6267d30fe1070448fa642d21cb1054382d5c2752045706c383c9c43d315311e34829625dd30b17054382e5c65d13ae98500858b41d3932e987e18a9a408453ce987e187e04084534e994748274a49d322e102404e3a61a16091a9474c2c5c092e0a8706c382e5c12ae04d707e18108c15a604d304d985b025ad30f5102404d5a60802099906cc813a41a52048090b4c121c1f0e0a87022383a5c39613a6987128285254d30e8305418804244d30e8317704f1a614020e9d05d483ea427913869849e8297250d3041507698126c15f62509024a4dea6153a0bfb02038342c151609ab06dd894a413320d99025b83da439f131a984948366243530a9d076983ffc1a6604a314c84eaa6153a0ed304d583eac1a16098b075d82fec13f60fd305a98354c09460913052e4dca61b320929020082a741b320999071483da416d230289294c122c17560dbb06cc824a475913e29854e83b4c0a060933052e8344c1ca53229820082a741b3209990714824a415d204e91814cc14414b920298ab6810527f93041505928d7241a1609ab06bd813ec1b320b5304948118a6b930ed307ff83aec17f63aa107e98347465920afb16a483bea75930a9d14288297265930a9d06a982d4c0826274906ce8118c16f60f7b078582a2c12960a3b14a449d26153a0a5d0494836641b560bab16a4c3c2c1516043b06a58a52651620e6c98a4c10041be20415054e83b4c17fe0fff1e28885c46e120dc907e4838dc141e050112c0839c413560dab05d583eac1a160f0b05458262c15960bcb079582fec1ad60e7b054d83cec13f60d5305a982a8c1fa60a130709839cc14e60eb1024a834741e3a0aa504d6838241e060e490248837626e130d8f1a8449c2614ba0fd306dd82a2c080d2309854e834ec57220f3a9a84c3d7c7011250987398354a72130415027d83bec1a160a8b1d5082a6c2349260986f8810541a760abb068582e2c1796099b08d2838227013040106f882a7473e235b104cc886c4157a0f2102508b1c41aa523f1820a83b4c1fa60f6507528125273e3040106f882a741da63e51052e8366413320ebb04dd836ec14520d0b078582a2c139604fb075583bac080e0d5305a9891c415460d4d07e9835c41ce6047307098bcc409420aa1070082ce413d12171854e83e7408ba0df707a782e747ca23e9106cc828a45e612c71877d82a2c49212471854e83b4c1ffe0d5305a98268c15460a5d075d836ec1a160a8b069d8101c3ae20d1c9ad8c3eac4d62098b0551827ec16a521b1854e8266450a20abd185049ac61da609ab07d58342c13160bfb04fd83f4c08260d529c58c3b5c275128b187ff83e3429d120b185538369c2e9d2f318200837c4082a0a9d076983ffc7ca20d9904cc838a45ba20d0b078d834ec09f638e106a982d4c14ba0aa304dd836ec17760f0b054582e2c0956042b02038362c1fa604810739829cc13820ec1024a834741c920e8907044b74608020a9d07698242c17b60e3b075d8120414ba0bc104e08288c1c46092305e98e3841b9a0afb077d83c2c151604cb05cd8376c1e763951021a837c41ffe09ad024e8347474220d8d07f8837b272a30fff05a681334175a04d09f28c2a7413560fab06858262c1d7609fb1c708297278a309a3049482d4c67c20d989c28c3a941fa5285197c88100260a30bbb024082e2c1b152f9186cc826641c520ee902404ae461a160a8b075d82eac1df60a5d04cc82af41aa52991868e829744cc20d3a9f48c2a7441220d0b04e5813ec71c20a5d06dd82eec15160b8b1448492461a960e909c48c25941e71289182158362c53812091854e8242c17960ebb14e0829741b9638e105c5837ea7a232f61074e4b4461da60bfb058382dcc1fa5291186b283f4a6223090b06c58342c171609ab05dd8a042742304fb057d8342c1e160adb02658376c4dc204d107a64a046082a04791c20480461d3a) (ReplayFast.packedGroup 6 0xe1307f882a241c8a1877055849076142a0fff0705836fc125a1ecd049f4bfb6435a3dec9bf6c28541ffe092d1656836fc14aa28ac9ef6c10541ffe16750e4487c741b7e0e2d1b708715c0852045904b48c9b4326e39e51e348eba41bde0e1f078f8271408ca24d502008118413221877093d83604082a39e51e348eba41bde0e1f078f82f84138a0465024a868741e360f93068582b2c12361b709936c1054475a1ea104e38361c08c228b104c382d2c3b463c691d748262c1c3e0f1f074d82714279923ad820a87ad430c211e9085683c7c158a30ad0bc1486b61a4a2cad1356824fa6d5b18bd06df49ab6082a0b25070f8722438ae193710f44b2b61ffe092d06df8f554515b3955132a4c2b6082a0ed304e983ffc1ba60e3305f9828cc6d9a0fad0752837c41ffe33cd07f8884b478b1312d853087b0a425b0fff1166836fc1c5a1d6907d08392c12960b4b068583c2c13160bcb071d82fec1a560aab06b58356c0a0e04bb058e86c641bd933cd9458837c41ffe0e4b05a5893541a16098b05e5812ec1c120a49058e4db36142a0e3f073882894531a3ccc9166c28b45de93ccd820a83a941be2324d05c88364415c20b430c7e82684529a0fa507c48382408560a8b02458ac54089a0def170c8cba2529b040106f881054092a11fd078d812041a160ee10d814c9361be20415076983ffc1c960b4b126a8342c13160bcb025d8382412ca0a490532837bc163a0f1f0799811c41b26138702148c102531b040106f881054153a0ed307ff83fc4134a0a6d1c2c8392c12960d4b05a5893541a160f0b05458262c12160a5b07ad838ec1d7604cb0695835ac0a0e0efb025d812d4163a049d05168bbd41b7e0e2d0496837b41742098913fa811041fb21da3076c824cc0a060411049c829741a1a0d3d025e8394a4feb0401054e8120413a20de1057c8c6040a060a5d071a834341f06308090fac999408c60e52977ac28541c4a3754937ac2a747832384118728354c13320bdd16bc4d3d6082a096105528262251eb0d0b054582f2c7eeb0f3b18924bdd6153a0d9904cc8d5a41652291499bac28544782363507d282a5462ea3715025688b5262eb0b17078b8125c150e0e8706c382e5c12ae09d707738385c138e0417129a82634436a0bf104e98d3a408460fc30579828cc1d0609b3075a83d4c1d260fcd05e6812340986094907f2486d612fa0fff07c6838fc666a09ab10148342c17960bfb06f882fc4082a0ed304e982c941d4a0aa5070f83f4c1c120fb305c48dee2666b0a1519148dca41e3e04e506f7494d6526a04ad1f4a4a4d665c2093f025689b0478aa0e1e9b1acd0d4158e09c705438361c12ae04971b8a88a62686b3bd51b8a82c5c1d2e0a8702238251c1f0e37d582568538a4fab04c3025c4ef5669aa25d5025685e8c2d253dd587ff83e3465d20e3e92eac12b413a622d5058b82a1c13ce0e5704ab8518c15a60be306d98f35245ab17a30d284f356142a3d55076a4d356165a18bc926ace254082938d585ab83b5c150e044704f382f1c7a413755850a8fa5476ab395511aa829544ca92355932a8f556142a0d950f508bc843769395584a38131c150e0447058b82d5c1aae1a50932ac54441de20fb109488714434a13c55820081054162e049705438361c1cae0957026b8518c15a604d3079182f8c1d260e33078f82c941452202908fe8687433da141316b44fa566e2a2e95858b8125c1d2e0a8706c38111c128e09c707c38538a692b202908fe8d5a2712b0e4b05a58342c13160bfb074d849b26e2b1a49074e49c5615160d4b158ac100417220d9104f08b456134204809a8ac10541cca0a65170a4a4561b160ae905c582eec14b92e1586f883ffc13560bab068582a2c17960e3b06a583cec1c120d9105c882a246dca0b1d06f0837b26fcb04150dfe83ffa77cb04150592880a4645123e585f882854152a2b809af2c664c1a620acc9cf2c28041d3a0459052c83fa417d218a89b72c10041be2090b05e5893a265cb1775068d48b9617d60e1b0b2e4b3961a163f609a72caf043a8524e5825d8e26271cb0fff07c68959261cb0dbb077d8a5927ecb0ac704e382f1c150e0d87022382e5c092e0ed711d04b596130e39c10ba4495967f42222114b2cf06416a5316585008698417e13e6585dd82e2c1b1614929332c2a741da60ebb05fd89a1244cb0ed307ff8242c09160d0b054583c6c1fb60d3b027d8101c16a60d5302518268c1fa63fd90539834725b4b0dbb1e0c894a24b4b0df1020a82a741da6252911848bd64645238090545886c416360a9b051d8101c14ba3245075d826ec092a0d0b0785813ec50d20b5307e988fc4149221a89192c10046c32253905d083a4413c20e39140c4c49652320ffe9092c94a41516042b09188a89440f237289512c2df478a23bb89112c37c4082a0bff05e582bac12f60e0905218e242404b0b8b05dd4ff16710a041497e2c10541da60fff027d83bec650a3705068582a2c1aca0965071d82fec1e760ded12a283f4a5d8b0b4316e04db1679d209d29362c2b1c1d8e09c7054383a1c1b0e0b9707eb8125c2ef20bc29462c2a741da60bcb0215838ac1a160a8b05c5813ec1b760a0706a982d4c6a8b0ea31b424951614da0d1c9ca2c28541d063fb898a2c251c168e0a8706c382c5c16ae0457150288e82648b0415076983a94154a0fd307368c2e2708b0a0105e883a14150a0b711c9082ea41ada0a8106c483f045f712385850a87a845e42156306d283f34085a0e8d05b8810c444092e85950288fa26d0b0da31342c3f4c08260a5c9542c29c421813285820a83ffc1df63705054583d242bd1388582328abe451f20efb091882a2c2bd1370586f88105409f60efb068582a2c17960a9b091885d824a0b0a0106b082db41b120d411c404f81612260d529702c3e1c2e920447074b8a8161d3a0afd1b7c4881614020bf1024b83a5c1b0e044704e383e1c47f12005850082fc409ae0ed706c38111c130e0bc711fcc2a041222050896fcc7c044df20ad706ac82e1c1d4d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2029021d83cec1e4a04a507368ea8416393f8b826f82e3c137e0b3f1445838fc142a318b06df8382c7315358b8770836840901398b95e088b346db9318b820a83ffc1fe6348b1e0c83aec1a160e4b07c6875a417220da112a04d22e75460fff07c68d70251170a1504da8113448e609f305ca8395416aa0ad507058102c3e020dbf05ab83d5c09ae0ad7076b82a1c1d0e0d8705c38111c128e0d6705cb8249c174e0987073383a9c178e317304ac8b69415160d4b0215829ac16d609eb16f98d34c145a156296f9c2fc412fa3c19075d82eec1a160b8b04d58362c56e60def072c8130c450204b9055c8280c7b72096906888a6641232303d02848387c09f2042905e882a1256e70df1020a88c941c2a0aa5070482f841d2209a11c414c5ce14020bf104c18e9cc12fa228111394e9ce7546093f07968558a44e72df907b082d84476605089239c1054142a0fff121182e4c1fe62ce315a9834941f2a0a5505ac8b6ca47670a8110028aa125b67041516d282a2c1a960b6b054d8101c092a25d304be8ea8c69a6093f05168dccc1d8e09c705e383a1c1b0e044707eb8125c1dae177910994dcce30c20e9d04e9884cc15060e8315dc828cc177a2ec505eb82a1c128e11e89099c10541da62c33054382e5c178630610261838cc52220dee9619c2a9c1b4e095917e9837bc0986187d0ce882f0a5fa7041507698274c08ca0d65078f83f4c1c662dd385198364c54c125d39fb28cba4172e045705438361c154e0da705a38256471a63aa3049f8d34c145a11e89a69c8494544a25a49c69cf0641d760bbb068582e2c13560d8b1c1188c941bdd2b53850a82d645b4a0a8b06a5810ac14d60b6b054d8101c6f263f65197487a84172e0a57054382e1c154e0da707f383b54084a0bc513098387c1e3e3c191dcc8c30a6f270a15074e825f47546093f13098bc4c15860a8307418aee41f7a38d5020a828541da609d3051983ecc1fa60ea5024a89b143d420ed504f383f9c150e0b8710588295c6c252f13820a8285473c60ed50f5082b1c178e227905438111c1c3e0b97076b82c941786049502618d84e73860dee9309c37c4082a0a15076981094178a0e1f078f82c94145213ed1df28c8a41cb20a650732836ac67820ed9070483f4c1e16093307848286c160939e3874e8379c1fce2579074382e1c12da0dd7052b82ecc17860f6306de8aee259c70a1507d282a541d2a0d9506f8810541da609d316d282a2c08560a9b079d8101c092a0b25055283a941c3e0e0907e982e241f662863056382f1c7eca0a870223825f413ae0ed71d51828cc44d2093e9431c2fc40a1232a3199a826ac1b560fab068583c2c13160b7b04fd8ea8c127e3fc910fa835b4145a0d5d15dc8250c6d721bc105e14ea8e1ffe092d18a44ca8e140209d307ff825f478322d65197483aec172e0f97068582a1c1d0e04fb04cb82d5c084e0a1706eb828cc728a0e8305b6824fc4a0a0bb3049682a041e4604e304a98aee41fc60e1304a182cd449060f1e9211ccf0c1b7d382385f8828540986396113ea8344412d20509181e836943c8533c39d348cb0c6e2a049706c38135c66e939c386f8810541da60d6504b283f4c1c120e3314c18280c60c132c392618cba245870a9d06cc8266416523d789261c2e5c150e0b5719ba4c30e12b20a2909f68c0f41bde096913ea4ed0e089a32e905cb82a1c162e23e896a1ce1a412a5354387188990c43d2048704c382a1c1b0e094704e38b10a4c870b27025382a1c170e0ac707a38b10e3d4209f09a21c342c15160d3b02158101c463120439cc187bda7f073f1911ee8fe847fba092f10018cff415163ffd04b74b60e1bde0b2509e683c7a73070f2d049f4a60e082a0aa505d08c6f4092a0e39074849a0e728a1e749d41c3ffc1f1a26dd06c848a0e1da60b5306a982a8c294d2483858c839f271070401024082da47c052083854e83b4c1216048b06c58342c15160b8b027d8101c17763c1905a98354c13460aa313424840e13460a5c9f01c2a641a7204d907ac893541d212a038fb2826443fd61c2b07254b00e767a2da49a01cf6f4667a3bfd100182a2c7ff9200382158fdd27ffb041506e289bd26ffb0b27151e83c9a77fb04fb147a83bea67fb0a15079f83d7c144a0f9f059f8c7f41d7e2d7c98fec28541c161f0105ab8135c150e0d8705938261c092e092f075f83d7c082a0dbf0a988296473ca21e91d74837bc1c3e0f1f158a82c94138a04651bf24b5f6125e36dd07ff8e1f41c960b4b06858262c17960bfb025d812741e3a27191a6e824fc628a3f650796867a270fb0e3f158a811341bde2e05197482e5c08ae0a8706c382c5c1e4e39e49edec3aec1b760d0b0545834ec0856312498dec66e4082921bd86f882e442892040106c882e441dc22d14995ec10541ffe0495160c83c6c1d36099b06858262c17160bcb05a582aec29520f1c9d9ec2a2c1a960d90999ec26ac51ea0baa9e9ec12b451592d3d852c8f1a408b1253d85e582fec4631293d87ff812741e3a0aed1b1e4b8f61432095c9b1ec3bb43dd1263d8593861a41e4d2a3d85438361c16ae04571b624b0f61a160a8b05e582fec1e762318981ec105417720a989feec26ac17560d0b054582f2c17f60f3b1c4c48f761216048b068582a2c1a76042b02038e26263bb0e470513856e27dbb0e67057385a5a6dbb14e9136ec392c16960d0b04c582f2c17f624e4966ecce641ffd34dd872582d2c1a16098b05e582fec0976044d1c4c838fa4ebb0ba104c44ed761ce22b5d8200810541ffe092f07af890746fda093f1b56838b4391219371b708715c08b239e51e348eba40852096906f78387c1e3e0db904e282c9408ca11fd194289354092a0f1b024d8266c1a160f0b05c582b2c12360ebb05fd8132c1a560d6b021d8141c15762fed158a8d474163a309d1d5082e84131209510c3b81202613b0401054e83a8c1d661a1d02818f8a41b020a5d049e8120415820e449a8ec10041ffe361d0751850e414da1a1d04c082b426c3b0df1076983f4c1cda) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x187704c8812041f023e571a138387c3d421c6110f44f95e082a0fff05928be5c127e1937155d8eba41bde0f1f05f0811944c120495160c83c7459ca0f1a97cbc3ffc135a2f5b171d4ee5e1ffe0a2d04968e65a472f0415023c810541ffe04c919354e65e162232970bc38285437e226971b4bc25e412dd269787ff83e34137e35c6994bc10541ffe0f1904df81324142a0fff1873826e41eaa04551e0d83e341be20bf107698274c17fe0fff1673811fc78d63cfb0f5a8351c168e0e8706c382d9c1a2e04671e73838c46b820e210a498242c1616048b068583c2c15160e4b04b5834ec14960a6b020382d641af20a39023083964132217d30508811241fa60b89058e83ecc0a120ead05198c77415c635e49e73c2ffc5e4d2ce7850a839e41bde38e79e3581184540530e795538f06c127e0bff1e7d87ad44376094706a382a1c1d0e0a6705b38af04157e0415050a87c0408f23c6b1fc5824841c421493048582c2c09160d0b078582a2c1c960f4b049583c6c12b60a4b02158101c544e0e1f04e88969c1daa3027145d837ba4b4f0bf1050a834941b4a11fd02848bf4c08c20b89050882642554f0a1507ff82b5414aa0f8d020a82ffc7a4e047f023c8f1ac744e2f27868f8bfac4e4f149304858342c1e36095b15134f49e127e0415023c8f1ac7f16149304858342c1e36095b15138387c744f0e3111954a89e082a0af9143d86d3c12ca279a9a13c25bc1c3e2a0513e3887a2604f0a15054a88f9415c61d7e9be3c25a41d3127c782438638c150e0fb105d88251c32a209f09ae3c285412de1ef705128ad72638f041504d583c6c09f60e99024a812941bf23747072948b1e14020bf105988633c1fa20a31028482a0417120f4105584bd1e1f0a0e989ba3c3b4c1c26228707e94ad1e082a0ed3078d813ec092a0e5307328368c5f0e0fd298a3c105434ba241b0a498248412160d8b08fe8527c1a160b8b0532813ec177613031e0c8f8a2608f22bb02074811e7dba188907784be1e153a0bfb02038342c15160f1b0245836ec410d2d87820a811941ad22687024a880a41e360e990685827e4490d2687877c837e4088a2039074c48a1e080e0a8b02458524c710d2487848d81112710f0bab06dd8f0646ad120879a5d81004082a0ed3074c82e0413f20df902408125415820e6505228cb941fa52907820a82a741da60fff048582c2c09160d8b068583c2c15160b8b027d83c1c080e0bbb1e0c8394c1d460da3098183f4c14ba0eed05328f68267f70f2d0c3048fee1f1a336b107d4b7ee63760fae9afdc3ffc135a0aa313bd4a7ee082a0fff1d7d8fbee1fe62efb86978dbee17fe377b055f4ebee1ffe0f8d05ff8d3ec157d3cfb879687ad4497534fb869783edc1b1e23dd1bbd883ee082a04790a498d00a6ef722bb06df49dee1da62e7b07e983ffc14260f6d068e834ec1e760d0b054583aec1df63c1906a94b9ee17f60407068582a2c09f60dbb163d8f0647c092c7b854e836ec420630e49c3dcb9ac1aa5287b86f8810541da61493024582a2c08560e5b020383824156a0f25188c83e8423fa0b03148887f2a63770d2f115d486ee13ce0be705438361c158e0b47125d4aaee142a0a791cf248aee142a0e0b026f8e2ea69770ae9052e492ee266e0bf09c5dc12fc7ab528bb86f883ffc08c20f8d04c887f6417c20a1d1a7a8382266770fff07c68a7ac750626dd0f948da6c1721293b859387d0c4c79213b82008260474752e3b87ff812745a4210d09d1dc3e0408e92a3b869d82cec09760d0b07858262c17960d2b05a58eb6a60770415069d82cec09760d0b07858262c17960d2b05a58264475b60fe1070a8982273b7047b161e829ea63b70f8d05974876e13b60ddb068583c2c1676253c9d6dc37c41322187707f08c26c24f52cdb8200837c41e220fa106d08382424f60ac107244bd6e24f6150f05ea810443146099099adc392c70b228589eadc26fc48b63715058b8125c1d2e0a8706c38111c128e09c707c382cfc142a0e2507cf82e3c08ee37d49a2dc47f42925245b850a8ae6c1eaa095507cf82e3c08ee0b3f1e9e49e6e082a0ec513dc4ae6e095a259a99cdca32c0801239b895a8c7e27b370d8102684b66e15b63443076d4966e142a0e25050a83e7c171e0477059f8ed526d370fff04d6875a41b42049d1abc8e3aa79370a59022c83ea45c79249b850a83d5441961ea0984dcc4b41c11209b86f883b4c1ffe2cdd118c83c741ae62258998dc36c41289231b8200837c417960aeb070482f841d2209a1056c84b327c370df104d5836ac1a160f0b05e5834ac4eba0e089e0dc2d5c09ae3019076b4906e14522da5188882a2c1a96042b10de4bfae1ffe0e2d049687fac1b420fa112a08f0643f7634e5094e88b0a73d73e4b17ba4a7ae08020df105fd8101c140e0d0b054582e2c1c96048b0715836443ad20b911ac58382271d7040106f883ffc59420e09058e83b84233a0d3a9db5c254c1eba0d5299b5c3ffc1f1a23dc9eb5c2a741da60a13048983f4c09460a5c98b5c2a746a8a0ed29f35ca9ac08292e6b876983ffc093a1371078e4a9ae08f23c6a9935c3e346b823c6b8b558beac2926090b11ee8342c209a0e4b0c29826425f5725c108268614c58053bab820a83b4c13a60fff07c6811e429260e3f08fe8122c728a0a8b05198101c1f6638509355c105417fe0fff05c683e34097e096f07af824bc1e7e0b9f069f83edc1b1e0abf06df83afc1c7e23c106e2891ca46570a1506ca82b241d921ea1179082b1c1d8e09c705e382a1c1d0e0d8702238251c1ace0d9705cb83f5c1cce0ed7057883a7413a60bff07d8811c462ca04f9054283a1414d20ba905718872c1ffa0403077f839741bfa09c290e5c3a7413a6095d05198264c17fe2ec5055f4cb2e13a604f11f108251c14660a8706c98e6e251970d911e4c8d60241970ac704e382f1c150e0d87022382e5c092e38b091a5c274c128e0d47054383a1c1bae394516e94c52e142a0b550f664f92e082a0fff04d5836ac17563515068583c2c1516) (ReplayFast.packedGroup 6 0x4b8112979960408dd4b819bbd996041dde4980b1c0c11dc097e4980bec0c1054142a09793cc083dbc1b8a6080b2c0c10541b8a7d00bcc0c285412f220fb07b752606082a4e8106e282e3c142a36973380825badd033e2111a553a06142a668104bc90c02cd0304df023b82e3cf9015a81858b8125c150e0d8705cb8135c3e0232e8be40d12041e1e0fcf06cf8297cfa02217f0237512068e020aad0227812bc1bbe67013e8082dbac103090b02458362c1a160a8b05c5834ec09f64900b380c3c645cfd4701869f83d7ca6020f19308052c06136a092f102754c061b1e092f2180c25bcfa030415023c8fabc41f6090b02458362c1a160a8b05c5834ec9203040705dd8f064497d610186c78d9fa82030a8f04ef8b9fabc030b9f177f5b80614020bf1050a8a814162e0497074b82a1c1b0e044704a382c9c13ce09c7026b83e1c3d421f01137f5d00617e20a1502268c5146dfe09fd057e8a814162e0f17024b82a5c1d2e0a8707438361c170e044707e38359c1cae0e1707eb8271c09ae096707c387a843e023abe977fc3edc42fd36ff947f885da4dff04711e1c810c417a20a8102848106415ca0b99024283b5251ff0b270ba18dff241ff0fff071683d7c1a7e0fb705cf83cfc125e318f071f4f5fe16420d3704db82edc16ee0af71f3f839da42ff0f9f173f4f9fe725e204e973fc2cfc6cff0f5f133fca1fc145a0f3f020a83ffc6df60ff30696824b41d7e35c6943fc10541ffe0ebf19778bbec1726092f079f88efc136a3f8e91dfc38fc082a0a1507388289471de3eef07dc8dbbc1d7e092f1b7d82e4c717d3abf908f811c444723c3905d282f4457c22f20925fce1ec16a538bf90af8f57c767e093f02268c5147eca249b1d874ecfe082a335f1da18387c164a0ba31f1f813ec1df60d0b054582f2c793d3e3f820a82a7412a6093d18ef8113465d22e05149d82e5c14b204590543810a412d20b17155d8eba41bde0f1f02328384c092a1a1d160c87ba41e360b5105f08342c444931df854e82ffc5b3639db10ed8a4f41efa0d3b079d82b741a160a8b117282fec61be0b130b344c37e153a0ed307ff8d8dc134604dd070987d041699335f90cf8ed0c1c3d3d5f820a82714158a0e1f078f8b684089a2e8490afc25f4540a09fd057e82c5c1e2e0497054b83a5c150e0e8706c382e1c088e094707e382c9c1ace0e5704eb8139c1c2e0fd704e38259c1f0e1ea110218a07c433e0e1f02268a27a433f041505928a31417460b53027d83bec1a160a8b1e4fc38ec17f60a9b079d8826c0929289f850a83ffc423e2239071982e945e420fa51e8f83bec72122d609e8fc3ffc16a60d5307918268c4cca370f05d94847e13a63db9056182fb4543e04f311c24a87e17e20a1517628b9e417ca0ee50284813e47089281f850082fc4082a0a1504e282b141c3e0f1f02388f0e408620bd105408142408320ae5198d82e641e0a2f209f77c105465de0ffe9b77c10541ffe0a2d11778cbbe1fe636fa9177cdbec1ffe092d0f7b83afc56b938ef850a827cc1c161f0105ab8135c150e0d8705938261c092e2a0510f48aaec08b20a5904b4810a475d21b830fc1899bc145a3b5c9337c10541ffe0e1f078f836fc1bde0b25026281194092a32bd126a8b0641e36049b04cd8342c1e160b8b056582f2c12360bfb0265835ac08760abb166e8ae646a393eaf827d870ac77f936af873882ffc6e9e20af04e4824dc1c1e042f071782abc1b5e0baf1c978b7ea415f0bff14978d0bc124a0eb7078783f3c1b3e0a5f04af8357c725e252f915d82d7a725f3c2f07ff4a4be17fe0fff0590828dc1a6e09b705db82ddc13ee0bf718238f0be17260e2d19874d0be082a0fff177d82e4c1b8a0e2d07af8bb3c579e0aad05ef88b3a579f39cf1167835dc089e04af022f83dfc631d39cf86db83a3c145e099f051f8c63a5d9f0f91021b8243c091e0a4f02678c63a459f28cf027b8253c135e0e5f053f8f13a519f0d3f06c782e7c1f6e0ebf1e9b4dd3e08020df105ff8f93c16020f010204828241c1e0d4f07a78853c45760ace90a7c2e4c409d3e4f85ff8b13c12ee0f2f05578277c1afe2d8f14c74f13e13fe3f0e9627cbbec1726092f05cf83d7c1d7e204f86978fe3e08ee3d8f06c782e3c09be0b3f07cf83edc411d3d8f94fd825ba5b1f0ecd075f834fc173e318e94c7c8aec09fd318f820a83ffc1fe6368e9747c8aec15fd368f85c98cc3c1a5e0b8f16474ca3e16de046f073789dda591f3837026f82cfc1f3e096f023b8823e561e0a149f87c3d144eed2f0f93d083b4a6e1f0d0b07568f382761f0f2d125d4ac3e144a27769987c3ffc145a0d2d049683e34097e041507ff813241a5e04df050a82ffc7fee09f705a78257c16fe277707a282894084a04ef020a811e47cd63ce69ffbc285463ee09b904aa825e41cf235f705c783e7c167e27769afbc10541e6e0ab706e28e39a63ef0b3f050a8f3dc1e320a2505c7811dc1f3e1ef704df8ad7279ef0b8f023b810541f3e096f13bb837144fc23e6b11cb811e44e4d27778738812fc082a2637058a83c54122a0d1506e2827147a6e0ecd193b485de14020459052c8a9dc08320ba90a004a9de79360e9c993bc2ffc157e09bf07ff8ccdc12de0e1f17db83e344dba23dd15db4bede7306093f174a87bdc6a852bb7820083ffc135a049d069d82cec1a160f0b05e583cac14b60adb02658356c1bb61669199d8fcdc156a213b0240861dc1f422cdb191b8ea8415460f4c9f9bc37c41ffe333b151d83e843b722cda999bc285412f22c369e9bc3ffc145a092d07c6826fc142a0bff055f825bc12f235c69b1bcedac1539263787668ee5c137e2236991bcf66c08012237901b8d0dc586f383704b74d0de142a09790bc34e0de082a0fff026488fea406f041505ff83ffc157e2bd702648a7ea57af096f0200810541ffe04c907c68cdac4dba30d71cc1826b4093a0d3b059d8342c1e160a5b06ad87e0c66760461181d861dc156a213b02404c35e3f0604010e2b8ba54540a15311b708fe0c08c2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb47068583c2c1516098b05c58f3ec1356041b078d813ec1d9604ab07558116c1f76040707f582eec126a3c192e2853dc69ae2044d124d9cdc465d23f6516b28115c295a1562b9b8c28545df60e792a98837bc78323e653c98535c6142a0955021282f144fc20f1f2d3898cc4082a0fff36c88bbec17260ff30a498c2041216290706b4811941a16045318e3569c6082a0fff36c88bbec17260ff31fc58113465d23f650a498b59408ae308105858122c1b0e0d69023283c2c15160b4708fe83b2c1a360407116387a9aef630415050a82a741da60fff36c88bbec1fe6097d2c9891ac4178a27e1078f8e7ac2926090b02458362c1a160a8b05c5826ac09f6040705dd9ee441ca60da30751829741fa62b470574839944d0d46b1850a8bbec1726553118a595cc41b2a0a550f508e89c158e0e1f05438251c082a0fff36c88bbec1fe6241b0592828a429263147048583c7c1a1604711023826ac6f8d57319e7d8cfec3912094705a382a1c1b0e0bd7022b934c2c6632efb16d282a2c1a96042b37c8534c6089a4a513718554c6142a0f55026a978c2f2637f91177d564c6142a0fff04c682e3462966ed107aa82554bc630e793718de0c41bdd4e3186858242ce8620e1506b28259408ca3e1b07e9838241e3e0451071982c2408e232cb3740813c2e863041507ff8bbec1fe663d0bc18c10541ffe2efb07f98f3ec67f6094706a382a1c1d0e0dd73ee88524c5b4a37291bd482a2c13562fd306a582a6c1a1663d1824a82a9446357dd1820a83b4c13a60fff177d83fcc1216048b068582a2c1e36040717e9847f44f360ea5070f89a0c1fa56ed1850a83a745df60b931fc58388429260a91048582c2c09160e8b06c58342c1e160a8b04c582e2c1356041b078d813ec1d9604ab07558116c1f76040707f582eec126a5c510e44965441b2a0a550f5082b1c1d8e0bc7054383a1c088e0d9705cb8275c1fae0ed70bbc89b1460c2094304b6837f4087a0bb2aca8c105479f633fb04a38351c168e0a8707438361c17ae0dd7022b929441bde2fd308fe8eeac164a0e1ea528c285409860bc3074185de4152a1d7eae28c1054142a0fff177d83fcc178a27e1078f9ee441ca60ea316c38ad1c26060bf90bad5fe465b4a3199138a5be461ffe0b8d19cd8f26412160d0b19ad5ee46082a0a9d177d8344c6e8e0a5d025282ca45e8e345b1a4a5b6461ffe559104968bbeaab23041507ff8fbec173e0d3f020a9af841e8a0b15078a85e1c137e0415050a8274cf122043306bb83ddc089e0e4f075783f7c1cfe097f07bf8ba3ce1220b9306e282efc16de097910bf82634f6c1789198dd834bc1e7e0d8f28485c246136a36aea848c3e7c6df60415050a82a741ffe0dc504e282b14da220f9d06fb82fdc099e0a3f04ff82bbc12f2267f07c69d5841f7d6d11850a83ffcc2220b21021b836dc09ee0b3704bc978041f1a7561053b58446097e0a153108826346d2e7a1104ea82edc131e410105375e8469602044d1ebf83b7c1ade0f8f11df58846142a0fff2c0897f841a6e090f051783b3c12f2367f2df08c76ab0230a1507ff82754176e098f0537825e4cbc2367eaff0c28548fc20979073c839bc1e6e5760a3f0d6f846d5e0e3eadf0c26d4f6c16be1820a83ffc09920d8f04df83afc125e2efb05c983cfc1f6e0f5f3cf0597861f1a7b61056f5e7862f0e7ee12580834bc097e0e3f022683e7cd6c17ee1850a826e412aa0979073c9b38496026ae104e799d841b9d6ae1a970839bc1e6e44e0a970c820cb9c244e1327082adab9c364e104f75b3861a1e0b0f10418e0dcc9c34341382051386c1c248e105f799d841add48e198c78ca3c6bf638e4b070c3ffc136a57613ec083dbc1fde0b8d23b055d86aa827b80b3b0d0d048ec3208338205ed86125e0f5f35b0c137c082a656107a283714138a0ac504b782cfc08ee756185c7912841c3d6561ac6083934167e0415050a82a741ffe638107669fb0408ee0b8f05c68c514d742097d36a08b594b5027ac1070f82e8cbf420d0b056d83aec17f6166905129be8414b204591cf287e0c09363ae906f782c941e160f1f17e28376c61be2d42afd0c3c6cdf430415050a8289414b204591cf287e0c75d22d82b5d0c2854153a0a253560827f415fa2a05058b83c5c092e0a97074b82a1c1d0e0d8705c38111c1f8e0d6705cb8395c13ae0e1707eb8271c09ae096707c387a843e021f833c5082fec080e0d0b0545813ec1b760d5305a98268c17460a5d070f8344c89437401078f5e286fe420d0b027d82d4c45060ba3078f9b8041c3d7f21820a82a741da60adb075d859a4ca420aa304d182e8c1fa60a5d13328387c1f662f0f3a008b0e41e3e0d8307328e4245a21652187ff82d4c15f60efb078582a2c1bb60507054d83cec884246210719836b460c20a03108f917028c430df1020a83b4c1ffe0fd307d98b0e41b0604c306f7835945f8a2d11070e8ea8409120f4ca210c10541da609d307ff83f8cf3824bc107e983ecc1c260a7307398f6e414660f1f068e81254dc020ead06929e30297830a9d04e983ffc1c660dad181c828cc40223061076e82fb4543e45c198c08387af3830a15054e8274c14ba26650689838cc68c20f1ebf60c11dc082a0fff04b78820c171a04790a498fe2af5830a1507e28b4f2d58304152d409b5045aca0a59022c887a455761f831d748387c1bde0b251fe283c7af1830de305d956306167e5b41023b825bc171e3145050a824fcee823f6505129ed02ee832a05050a8289473061c88bda0c7a84761d5b41878c8105408ee047921a0975047f15434187ff82e34cb015d41b0a08524ada830b270ba18a4eaea83239b074e555061ffe0f8d05c696502f283614138205650612de041506e298504e0820deeb0a0c37c4082a0a9d076983ffc12160b0b02458362c41060d0b078582a2c17160f1b069d835ec09f6093b020382eec7832226505a98354c14ba3d6b18b58104c4cb20462b820c524c69a62a2516d28f0641afa3e5105458352c08560b6b04f58adcaf703) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5089820a8bbecf2120f1906e2810541ffe6d91177d83fcc09be093f218482634fa0204792984c28b41c5a7c08a184c10541ffe2efb05c983fcc09be5be10516838b4e4117909820a828541ffe6d91177d82e4c1fe604df04b7824fc144a670104c696f84145a241d0f7b87224ea82249b12f05c826082a6d91023c824fcf8130df1020a828541da60fff177d83edc1c7e77b118a593dc4131a0b8d048e8926cfde2099504aa839e41bde49f116d282a2c1a96042b05b5827ac153604073ef88dca49c6209aabef8c10541ffe2efb07f98f0641d760bbb068582e2c13560d8b15b9527c65df614933c188362c404a3c18bf78cbbec17263dd513558115c1c42149305488361c12160b0b024583a2c1b16) (ReplayFast.packedGroup 2 0x92f07af82e7c1e7e0ebf069f86fc41b1e0fb70bc382cfc08ee0f9f0738834bc171e09bf025f9ea24082a0fff177d82e4c1fe604df2b448823c1c7d5689977d883fc7b1e0e3ebd44c26d4142a508904dc825e41cf2096f020a83ffcdb222efb026f83714127e0def2984810541ffe2efb07f990d04f281)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 100 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 100 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 100 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = true) (b36 : f 36 = false) (b68 : f 68 = false) (b76 : f 76 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 72, 136, 153, 200, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| pos 36 ||| pos 68 ||| neg 76 ||| pos 100 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 72 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h72, h136, h153, h200, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R0.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b36 b68 b76 b100 b103 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof)
