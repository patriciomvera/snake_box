import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(47,true,true),(11,true,true),(3,false,true),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(11,true,true),(3,false,true),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  (∀ z ∈ ([(31,true,true),(47,true,true),(11,true,true),(3,false,true),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(47,true,true),(11,true,true),(3,false,true),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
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
  (∀ z ∈ ([(41,true,true),(31,true,true),(47,true,true),(11,true,true),(3,false,true),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(41,true,false),(31,true,true),(47,true,true),(11,true,true),(3,false,true),(35,true,false),(21,true,true),(42,false,true),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 4496351235) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37935634227203) (.fork (leaf 20342374506501) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 21442020302851) (.fork (leaf 21442020368391) (leaf 79187223900077411688054791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743))))) (.fork (.fork (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (leaf 22541666230281) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 24740957888517) (.fork (leaf 112710479126669) (leaf 112711552868493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 25840603750407) (.fork (leaf 81605370723245044522893318) (leaf 113811198713999))) (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857))) (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 44533509398543)))))) (.fork (.fork (.fork (.fork (leaf 44531361882121) (.fork (leaf 44533509398541) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 120900256599719085723467916))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 99516071190661))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280490633) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 86322065875085) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 125736550106432867944038544))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 101716168319113)))) (.fork (.fork (leaf 128104984289417) (.fork (leaf 128154696997159993552978084) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538124898341) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 33538124849165)))) (.fork (.fork (leaf 59927477723173) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 25841409253391) (leaf 34637770743823))) (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913)))) (.fork (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702322573461) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104703966975552176150) (leaf 135802505322675)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592305) (.fork (leaf 8657575999) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55531042021381)))))) (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (leaf 118210990497927) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (.fork (leaf 110514274869385) (leaf 119310502125705))) (.fork (leaf 119310502109321) (.fork (leaf 128107132035209) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130305886871749) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 131405532717255) (leaf 131406606491851))) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395921) (.fork (leaf 114912858317001) (leaf 132505178595533))) (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579145)))))) (.fork (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 1744981) (.fork (leaf 64327672045651) (leaf 64327672045589)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134704470204565))))) (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 135804653084887) (leaf 135804250415303)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (leaf 136903762026697) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 139103053717709))) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))))) (.fork (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051153)))) (.fork (.fork (leaf 70925010313297) (.fork (leaf 70925010280529) (leaf 106389051217826615441096736))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007331)))))) (.fork (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365607))) (.fork (leaf 65427854876711) (.fork (leaf 131407277777123) (leaf 135805726941411)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985))) (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (leaf 136904835915977) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 59930162339885) (.fork (leaf 110016824881924623630630988) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291503)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 131407143362735) (.fork (leaf 141303419363565) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149916247450678124873580752))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025714356761367576756))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615707))) (.fork (leaf 8389615675) (.fork (leaf 8523833451) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019))) (.fork (leaf 16980598971) (.fork (leaf 16846315755) (leaf 16846315707))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 4276487) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4292895) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4211027) (leaf 4243795))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4227425))) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073))) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4538769) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424097))) (.fork (leaf 4522401) (.fork (leaf 4424101) (leaf 4440485))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4522433) (.fork (leaf 4440517) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4489675))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4407767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4506085))))) (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4456937))) (.fork (leaf 4440557) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))))) (.fork (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))))) (.fork (.fork (.fork (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462))) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 14698332214))) (.fork (leaf 12214689846) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 13690953804)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 131955086458956) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 876635) (leaf 1925211))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))))) (.fork (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 113) (.fork (leaf 469803011) (leaf 9329221763))) (.fork (leaf 9329238147) (.fork (leaf 13087563907) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 37934560485379) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108312969388163) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 41233498071043))) (.fork (leaf 42333143932933) (.fork (leaf 42334217805837) (leaf 119691183116071077963448452)))))) (.fork (.fork (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 9346855575561) (leaf 83418980840616371454885892))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 48929945346057) (leaf 48932092846103))) (.fork (leaf 48932092846101) (.fork (leaf 84628054252200188107210772) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (.fork (leaf 14698111115) (leaf 33537051025429))) (.fork (leaf 51131384569883) (.fork (leaf 88521223397525) (leaf 88521357615247)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 29140078338053))) (.fork (leaf 125905692565637) (.fork (leaf 126945623585576176900653188) (leaf 100616656707719))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716168335525) (leaf 128104447402121)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 105015105872015) (leaf 64324987297813)))) (.fork (.fork (leaf 65424767508519) (.fork (leaf 65424633159703) (leaf 93696104730989123407855638))) (.fork (leaf 35737953558581) (.fork (leaf 68723839311925) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 124808731320451) (leaf 55530505150469))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 136617030250594996665729156) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 128106595147913) (leaf 114912455598217))) (.fork (leaf 128107668906121) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 52232104501263))) (.fork (leaf 61029271330831) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 122609439694991) (.fork (leaf 139639713815581685712470158) (leaf 132505178579089))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 134705007206611) (leaf 134704470319301))) (.fork (leaf 134705007239381) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 65426915254295) (.fork (leaf 65427317907479) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 142057860602721072089448598) (leaf 136903762026649))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 53332690001999) (leaf 53332690051161))) (.fork (leaf 70925010329681) (.fork (leaf 7718396003) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15235309731) (.fork (leaf 59930162520101) (leaf 64328208785445))) (.fork (leaf 125909316706469) (.fork (leaf 61029808365639) (leaf 65427854876743)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 65427854647335) (leaf 108203214782563847118569510))) (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 108807751488355205353373736))))) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 68726792233005))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 61029808201775) (leaf 69826438094895)))) (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192074449) (leaf 132507192074417))) (.fork (leaf 132507191877809) (.fork (leaf 132507057856721) (leaf 132507057856689)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419347153) (leaf 132506789224625)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 134705544077493) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 136905775440055))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992))) (.fork (leaf 16980599003) (.fork (leaf 16846250171) (leaf 139105067180221)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 4210951) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4276501) (.fork (leaf 4325659) (leaf 4325661))) (.fork (leaf 4342045) (.fork (leaf 4227365) (leaf 4276517)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4276549))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4309325) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211047))) (.fork (leaf 4276597) (.fork (leaf 4227453) (leaf 4292989))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4505993))) (.fork (leaf 4456847) (.fork (leaf 4489633) (leaf 4555183)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4456905) (leaf 4407755))) (.fork (leaf 4440523) (.fork (leaf 4506059) (leaf 4538831))))) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))) (.fork (leaf 4424173) (.fork (leaf 4456953) (leaf 1335435)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14227767331) (leaf 14228414548)))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (.fork (leaf 116559910174766) (leaf 15772008494))) (.fork (leaf 116560312827956) (.fork (leaf 112162400469046) (leaf 116560447045686)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 116561923440716) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 64) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [5, 9, 17] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 1 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨extraU0, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [58, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1360e36831b408d830da086d801b07eb41f5a07ac1badc1758075a1dad06d602d6c3358135a01ad0f560756f03560d5682ab40558395b06560256862b41158015b87cb03cb40e5a1b2c0b2d80cb074b41a5a052c192df04960096878b41c580c5b0d160516808b43858185b810b020b4005a1fcc0fcd81f306f34179a03cc1dcde0dcc05cd0ce68273007361ecc0ecd036686b302b3701660e66833340998319b0466006687d341e980e9bf0da605a680d343a981a9b02a60ca68253402983c9b839301934349a0a4c024d871303134089a084c004de1f8c0f8d03c686e302e36038c1d8d06c681630663704c600c687a341d180d1b0d46054680a343918191be048c188d0446802307c360f0c070d0d8682c300c370e860686814343218121b00860f06838340c18341bc1418041a1c0d06060206c1018001a1ff507fa03fae1bf40bf501fa877d037d605f419f504fa807d07bd7f077a037a86bd415e805ea1cf5833d013d431ea08f400f5c3ee81eea07750dba05bac06e83aea0d7502ba0cbaf04ba00ba879d41ce80ceb0d3a053a809d438e818eb811d061d410ea00741fb583ed01ed4376a0bb403b5f0eda06da816d43368136b00da0f5a83ad40d68356b82ad00ad4396a0cb404b5862d022d4016a1f340f35e07341b35059a80cd074d60d3405350c9a824d004d70f1a071a818d43468146b011a0e1a830d40868106bf001a0fea83f540fa837ab05ea01ea877541ba80bab86750275403aa1ed40ed581b506b5415aa02d41cd5e0cd404d50c6a8235003561f540f5503aa86d502d5701aa0eaa835540aa832ab04aa00aa879541ca80cabe1a540a55012a87150315604541855042a801507e5707ca03ca86e541728072b0eca06ca816543328132bc03283d2a0e95034a0d4ac1528052a1c95064a024ae18940895004a87c503c5607141b15058a80c507457f834501454322a091401150f0ac1c280c2a1a15050a010ae1c140c15020a8205000561fe40fe503f286f902f9780f9077941bca05e419e58279007943dca0ee406e5c35c815ca02e50e720672c09c831ca08e500720fb2f83d901d9436ca0b6403658759035940aca19640965c02c83cca0e6503320d32c14c804ca1c6506320232f0c320432801943f481f4b03d20dd282e9407483b4b836901694334a09a401a587a903a940d4a1aa40aa5f80a907294194a04a418a58229002943e4a0f240725c3648164a03250e920692c0a48324a092500920f12f07120312868941448044b0e120612810941048004b87f103f140f8a1bc40bc580f1077141b8a05c419c5f04e200e287b141d880d8b0d62056280b143988198b813106314118a00c41f4583d101d14368a0b440345e1d440d4502a286510251601441e45072281910691705220122871141888088b0422002287e141f080f0bf86e102e14070a1d840d85816106614130a01841e85c1d080d0a1a8505420142c3908190a04850c420442f00420f8283c140e08360b05820182874141a080a0b864102414020a1e040e05818106814140a02041c05f060202028201400083ff307fc03fc86fe417f007f3877e037e40bf219f809f9807e07be41df206f81af9e0af802f90e7c833e013e618f808f9007c87de03de703bc0dbc82de406f03af306bc02bc865e412f002f3f0f3c073c819e434f014f3013c0e3c831e408f030f3821e001e43f720fb807b986ee02ee407721db80db9e05b819b904dc806e07ae60eb806b90d5c82ae00ae70e5c065c812e431701173005c0f9c83ce40e703673e0b3803390e9c834e014e619380939009c878e038e7031c0d1c828e404703873061c021c820e400703fb3c1fb00fb21bd905ec01ecc3bb01bb205d90cec04ece01d81ed9076c81b606b660ad802d90e6c833601367fc31b011b200d90fac07ac81d661b580b5901ac87560356702ac0cac8256402b03cb3072c032c8696414b004b3c38b018b204590c2c042cc00b03f320f9903cc0dcce0b9803990ecc8366016661998099900cc87a603a67c0d3035320a99014c0e4cc193009321899044c004ce1f180f19038c86c602c6603181d19068c8146064678246004643c320e18061986860286404321c180c19c0830103200190ff407f4c0fd037d20be901f40ef4fc1bd00bd219e904f400f4c3dd01dd206e90d740574e02e81ce90674813a063a608e800e90fb483da01da786da02da406d21d680d69815a065a412d201681e69c1cd00cd21a6905340134c38d018d204690c340434f801a07ea41f5207a81ba982ea00ea43b520da805a9c3350135201a90f540754c0d5035520aa901540e54f06540254862a4115001530f94079481ca43650165380ca074a41a5205281929824a004a43c520e280629fc3450145202290e140614c0850105200290fe407e4e07c81bc905e480f2077260dc805c90ce482720072787b203b240d921ac80ac980b207324199204c818c9c119001921f4907a403a4c3690169203490ea406a4f815206524129201481e4983920192434920a480249c38901892044904240024c3f101f1207890dc405c4f01c40ec4836240b10331304c400c487a241d100d1386a202a2405121c880c89812206224111200881f09f83c201c2436120b0803098742034240a1219080909c02103c120e0903040d04c141004121c0906040204f0404000487fc41fe00fe30df805f880fc43be01be3817c067c413e201f01ef183bc01bc435e20af002f1f0e780678813c431e011e300780fb883dc40ee036e382dc00dc43ae20d700571865c025c402e21e700e71e06701a710538809c071c60c7004710c38821c001c70fd807d881ec43760176301d80ed8836c40b603363fc136003621eb10758035886ac60ab002b10e58832c012c70c580458802c43e601e6303980d9882cc406603a63c1a600a62193104980098c3c601c6206310d180518e02301c310618810c020c600301fd107e881f406f47c17a007a21dd106e802e8c33a013a201d10f680768e06d01ad1056880b4073460cd004d10c6882340034787d403d440ea21b500b5180d4075441aa205501951c12a002a21e5107280328c34a014a202510e280628fc08a030a2085100280fc8c1f200f221b9105c801c8e1d900d9102c886640264601901e91074881a406a4782a400a4439220c90049186240224401221f100f11c0e2036220b1101880e88c1a200a22191104880088f8784038440c221a100a11808407044182204100811c00203fc20fe103f00df0c17c007c21de106f002f0f0cf004f0807843dc01dc303700d7082b8405c039c383380138431c208e000e187d803d840ec21b600b61fc06c03ac20d6102b00cb0c12c002c21e6107300330e1a600a610130871803186046018610430801807e8783e801e8437420ba003a18768036840b4219a009a1c03403d420ea103500d50c154005421ca106500250f86280228401421f200f2181c806c84164203201d21c1a400a42192104900090c3c401c4206210d100510f01100e10830840840104300100fe083f040f80378382f000f043b820dc005c186700270403821ec00ec1f81b006b04158202c01cc1833001304318208c000c1c3e801e8207410da005a0c06803a820d4102a00ca0f04a000a0879041c800c830d200520809043880188381100210400821f800f8181e006e04170203801d81f06c002c086604130003030f40074081a043500150380a0072041902048018818220002043e020f000701e1b000b0101808740034060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x178704238276c10761fa70bd38b8825d531f0d06df4daa63e3a0b93054187a0c3dba17d304f6893225953170505c24d2a62dd238a89254c5fcc171538a9858c82b62515309cb054d879f43db209d90f8c89ca615d21e809d94c2d942e221eb89994c364c1266163304dc4b4a61916080b0f0d494a6136a1edc9c94c36843f421e809894c30042ec2166106a04b8a63d6a09749b14cd0a4192926298b858222c3de617f3042582e2c7a212c299de083002685309f906028d524149d28298be182434405322c905934ff263c120d930436831b463920d8915648212c13661ef304c58316c1412084d0f894c7263c120d930f1485bb4181226c98fa98948413152ac98f048fd241b2522c984ed8351a799308910ffc858c269931f110b1849326142616430b394a3261002171d051a836327e93086d06368b1826e9317870fc38276c3fb61fa70f93885227a931ef304c54b52611e21e809aa4c28c42c6208510b88834445a0121498fe1896042f852e4986c9825cc1ae61f529d24c30043e3a08190ff487b7418b20d409a24c5c2c19161ef304058356c3c362911058e4be2618020ce106b08350277130909064a82e4c3fda08650632821241492086905ea4a626172609931ad088d0413852e898b968cd826d1308010b18828c42e820a210f4048a262e16098b17f04b2263e9e1dfd0b9f492261002171d0f12820145fe220090f7985bcc7c120b8b0bc585fcc1016088b06e5828c42c621ed904ec858843e8226f09f04c20043c12171d05048302450a21e290445836242fe60db104e587b642cd21e210f40480262e16098b14284bfc61002171d04258292c3de617f30b858262c2d960bf30518858c414120c090f6c82764124216c11378c59a43d013af1840087ffc2faa0917058b824dc166e0c0f040f8257c2ebe1f5f056f87b7c13be170106d48e8446b622071058e8347478020b4f12488212c1896164b0f79837cc1416170b04c585b2c2f560b0b0b458206c11b622309238c3004710217610b308a00240e30c1b0b0d8786c3de617f304058212c17160c8b1e008a144169d35b186008325441620d1d060d8586c3c361ef30bf98202c10960b8b06458a144169e085f0b02833841ac2205111708350241630c01042f89b4410960c4b0b2587bcc1be60a0b0b858262c2d9617ab060d82c2c2d16081b046d82c7444620b4f06708358450022ed09118c78241b261e25040283024146216310f148bf4419da378097e8c354477a21f6d12e84ef461b261eed0b7882ecc2e320c550b9c82b624ba3378106c94e74618020d410f70887463db609db0b1d4bb4618023691064a49b46180238d105a7833841ac20d41061d828ec3f8e3b509c68c9244163a161b0f0d85fcc10160b8b06458a14276a30c01064a8c644163a161b0f0d85fcc10160b8b06458814450a20b4f0b02833841a821edb0bed8276c3fb60b2706338dd8268a308090504830942de128518f12820145fc1205186008325415e62c010bef8319c1a4a1fdb0504830242fb639e106a08201419c20b4e98c8c3004192a249105a78da462c0a0ce106a087b6c2fb609db0fed82c9c18ce26109248c7894100a3d111eb08824648420b8a9f88c3004192a0d410f6d8276c2c760b27143087b827a231e09050483024119239118f148362252231e0906c982bb419da0d890f3687d4a4c232c011bb04e8461b26097306b985e543f2a1f531a08c356c11b61ef3050585c2c1316164b17f0c282473c20c0893f0c7b6c2fb60c3b04ed87f6c14760b27063387f1c7d0139e18f04828c42c620a290fa4836225dc30cfd06be87b724dc30c011c4082384500132e194908313245c31edb0bed830ec13b61fdb051d82c9c18ce1fc71bb04fd8614a22f618b88836226ec30a8d1f4049d8617660c549db0c2c7456c33d61068e4cd861876290112b04f5863c120a311730858c24ac31edb0bed8276c3fb60da706338e0825cc30d290664836224cc309db1d30c369c3d252a618f048364c2cda0a6d1630c36243ea6164b05058236a50c316051f404c1861866206184d987d4a7f431ef306f54be862d7637a184ed82c9a4f430b270f938276c3fb609c70fd382e9c4b8135a18f6d85f6c187609db0fed828ec1b4e0c670fe3897024d431edb0bed830ec13b61fdb051d8369c18ce1fc717104e28618da086d1850c36242dda1f529f90c78243d5209a906c449c863f5a0891058e8d4843ee923218fd682c742eea35219dc08286a4a431ef306ad4e48610161e5a9490c5bac1be60a1a9090c37cc2dd53e218bf98586a5c431f1d1d1082e4a4c4309db0fd34e88613261e930bf18204c2fa617a30f6e4d0862c6224218bf98222a70431f1d05c98264c3d261fa306318df06528217d293e0c2a3410bd3bc184b0823841a8133c1840a8362247830909064a85ea43f520b4892e0cc304172539c184c987a4c3f4622c090e0c2e4c164e1f2704ed87f6c138e1fa705d38cd02458317e30be94f3061026087c9660c204c3db934c1854187b7249830afb0ffd830e415f130c18f498bd047e831fb30be94bd063e3a09930f4985e8c3f7a1edc99a0c264c46832d41059985f4a5a831f1d04c987a4c127a294185f187b7262830909064a82e4c1a8617430be987a0c3f860b2704538276c107616bb05438361c1692089504f282f527f030c6d05264be061bda16a89bc0c21b43ea527818f798306a77030df306b54ae063de6170a99c0c37cc3e1523818f2187b727b031eeb0bf982daa6b03093d0422496063e3a0b93054187a0c560121818f3682c727d031fc30be18790c3e3a0b930f6e8320c1a8617d29e40c350c59031e830be94d20618261e929240c77e4460138818f8e82bf416fa1edc9040c7c7417261fc30be185a0c13062b018f6e8590c2fa5230185f285c6412f12d01840087824169e0ccf1b004a40614761fc69880c20043c12081f058f8d8063d020d8905f98a8062fe60a4a9900c22b42f7e2c009e00c2ff410bd2c01864a82e4c3ee60cf30be94a0061a8230018fe3828ec1875) (ReplayFast.packedGroup 6 0x9e110e883502442b0b1d16f283472582b0909064a87c743db616bb0ffd8271c16923a490f6e82c5412861ef895f2c5c741b260c23051187c4a5bcb0c6d04368c7124bcb24391cf04e7962de60bf30f7985fcc149622889772c7b746dcb09c705e38276c3fb60b2706338b00417852ce5960085f14687208669c72c3254180e1f070be287f14164a0b049bb2c586413221fb89db2c7be411a20d4099b2c5dc41b112365843887a027acb16f305f987bcc2fe60a4b11324a59649122851112c834727ccb1f1d05e18370c580216fd195c4a9962d220d830fdc4899613160c1b161282c7268cb0c010f6d82bec3ff60d41061c8c4627f4b0afb0ffd8de96187216f893d2c28e42f713ba586d883622574b1f710f404ce963de623a584c5828227b4b168d05a885d0c178633850f7c4a6962ff20ce9156c486962d960dcb0f798202c2de63aa5842585e2c5a4932a5864a82c6411320a990f1782bbc182628a58f0a82712614b0b490be985f8c17da16729b92c316c12b61ef3050585bcc10961f8b1692c282472f20c089292c5bc418113925864a82e4c3f4e0d67160085f4c1a8609ed068a859ca544b0d5b0f79888962d9617f90f6c4b0967a220d1c9a12c224c192638258fb18a09619461f529812cb0047d0120258f8e82e4c12060d0306e149f1618020b6119744af163db617db061d8276c3fb60a3b05938319c3f8e208098e2c78241b26084b06ad8c2826d8b1e090b18828c43e220d2906c448b16112616f30f798316a698b16f305f987bcc2fe6170b060d8292c76c12f458f8e82e4c127a0b3306b14ad16163a0d1d0b36829b461412d45860087c7417820dc10fec87e6417321edd0b828d6026c8b0c010f9082c843fb22bb9057c48916145a173e9e22c80143e0d2c458bf9822aa688b1fff0b658226c15b21ed904f4879f27f0b273906004be1613da16729bc2c30043ec22b389dc2c7c343e7d2b858f868233a670b2c39059348e1616e61f950bcf82ffc2dfe33589cc2c5f6c530b349916004c6163d2a09950fca8ba165c9220991342c356c11b61ef305058262c790b164b11824b2163e163b81067a492163f5a3885858e8a216183637050b0d482161b4e0c670fe38c4126e0b1ef30bf985bcc560b084b05c588c1610021e090504830242f6208711f3c4a4162ca23eb89882c32542d4a29889f02c271c178e09db0fed8369c18ce37d89902c24f43db92205858a87be2780b0c95161487a944d41240586458de64101630989802c5eb41051200584ed8369a7ff31e250b128593a6ff309db0b1349fe62d96089b156c879f413b123f98f2e879f45bf30d1b0f798226a4bf30d6505d8831543fe20c8504a2834125df30d8b06f987caa4df30965055c4ebe613d224f9056c879141a093cf9864a85a945d122f88927cc5c7413d20a85187cc2f7413b120f98400878241b261f53104c8356c11b61e810f798282c2e16164b1d1c828c272f308010f0487ec417623e798f40835c41b1136798b8e8e0e413b13a79861b85fbc675217ab0435831ac3de617f3040585bcc17160c8b1fdcc28246d120c089bdcc28b416ad27b98fec833e4577317e9061c4cee61002171d0b348e6e25b7316130f6e4d6e6100a0cce92dcc20143eed39b9840085c7414d20ad90fbb4fae618a23d58975cc5d0c191a0dc2935cc201c17b60866955cc5f4c65731edd13748319a79733a5904fa4b2e613b61eda9a5cc5d0c51b124b9864a82d0c2e2a09c305ea8229c10760d869b9cc32341be927398f9082c8411f12b398f308350266731e83164c48ce613b609c71ba44b4e618720cf89a9cc5e1c13b609c70fd38b0046e9121399dd485c9a7c731fc7051d830ec585126398ff48350274731f9106c44a8e619c61f52991cc7b6c1a81223984ed8589c10f92c3984ed87fea68730bdb0443490e63de6084a9c1ccab647fb12839920c8cf62607316311c0c827627fb3167d0f2e4bf66145a17de9becc2e4c13261e93043188b0267b33929040048f662e0a1f849eecc33a410dd2dd98674836ba6bb308010b8e825a42dee09650642487661002171d0fea830d414be08910fba4ab662e3a09d904de82b6279b3175b17244b3662f8234d98b0682c841a8138d98f72836e251b30c01059087c843df13f5984098bd662e420dcc9bacc7cd45c51275984ed8271a76b3178715acc9884580133598bca8d0445c913d5984008782418361e1b0f798202c2de6084b064587a041b1209110b184e9663f86164705ed85c9a44b324a90b0d4f1666ec2262106d34d1662c620a3105888f5a250b31ef306ad8b92240b3174315344fe663de6098b06044de661916262904058786c1a3933998b94828543ea53d99840085c742e161f0b0f79837cc1a360d6b0f2e830d43ee9369986e7833a412dd3a9995c0858aa55330909064a87b243f920bd4964cc5f4c69331fdb0633492663d820a0911748582a61331e1b058e482662de60bf30f7985fcc2f56175b12f44ac6618020dc70fe382f6c14760807061d8c4641a81291986c1836e262330c010b7c8328419f12e198b6587b2c3de60df3069587cac44330d0505424f06618aa2c198f7985eaa68331e81120cc7bcc2de53819844585fcc139530198fa98948418353fe98b8c82f9412ca0ce9056c8afa62d9609cb0f7985fcc1ab6086b12f4cb92418a939e98fff8fba4139e15fd0fa74fba63ffe1dfd0bfe824fa4dd31fdb05e34eba6182615f69574c8da4174d32e985308350245d30df306c54f3a610020ba1043087a0249d330e9064a4e3a62e320be504624c3a613061ee50bdc4fda612261edc97b4c31841812209105184eda63d021f1904bc4cda62cfa346891b4c7f6c3e4d3d6984008782414a208510f4085bcc17e61ef30bf985c2c149616310f888362254d30a8d0be14c9a612120b9304d6836b43d993469853e8797248d31e0906c982d942eca2c609034c258c15653fa9840a8305454c137a985b2831524f530df306154eea617b6096705594cea63c120d9306d282e9418a935a98b74879724b53)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37391b4685ccc62520b890be98358c1a86095d0bac833e415a21eb51541c27b41219328386008b20c1b820c449641c2f041801348386008920e13820df49c41c300412120c950f8e82e4c18d20d6905b487da411ae0ad70bfb85e3c1702084105ae87d741b520c2d16be820942daa1655059282294154a1fc30afb823dc164e17270f938276c17b61fdb0b5d85d1c118e1ea7069d822ec1a0e16470b6385a9c3c760b8d1bbe879c416920c4506b18da3411a60df5068982e447b4a0af70f5087ad41bda0bcd04b88302413161ef3069582aac120a38e89bbec242446fa0bc906b68358c1889237d86fa82a443dc12d7d84848f1f413b61fa7160087f0c2e4e0bdb045d8341c2c8e0b85153ec79c413920bc91b9c4f1f6192a0907059382a9c2f0a3a1d0fe14c1f618020c950f8e8281411ca35bd06b485da43e1e168f0fc78c4341b7135bd848482e4c2f1a2a8d135e87ab4175a0b5f06bf8a2d24d7b0c010f8e8f9b443ba1e35049a85cdc17be17811afa89fb42d220d911986898f413b61fa716008e2542e4e1f2705ed87f6c117616470b63878ec7b1a363d0f70879c45619363d9e9a890f24c7b0c950ff68291c158e0b270b7a8e25419e60b6c921ec32542d760c070fd38b004712a17270f938229c17b61fdb041d8591c2d8e1f8706c385bd412ea0bd50b04896d243bb0c01064a87c741726309d06528e974104609230b91835dc171e09df067f8334c7ada389506e182bcc2ffe082d14e688d7479da1f8491aec30043fda167106a087b6c13b61787052382b1c16da16f50bfa8582412e93a5d860089fb4773a3d6d1c4a8b0043f4e0c6705338276c3fb6083b0afd85f6c13f630f5147a4ee7618020909064a832c42d621f8505c2878644d3a0af306798b0041ac61fa704ed82a9a4d3b1f1d1c4a82c9c3e4e09db0fed8271c3f0e1edd04da834b412e9309d86008242457da0cb10b58835dc1b02178913f68d474741a169119864d476192a1f8505c2878642fd2321d04ed82c9c154e38951d0ec2bcc19e60d62990ec7e9c580238950b9387c9c17b61fdb0b2385b1c3c76368d06fa85a443dc127ed84838f8341a0d2bed8600832543e3a0b931eb68e25415e616d506168e4d4104609230b9182e3c13be0cff0bff8a73471da3ced84838cb3413b60991191c4e3b618023b6d0bc2858641a821e710f6d8276c3e753b6d8f8e82e4c124617230fc24f5b618020b270b938276c17b61edb0efd8dd941a813e6d8600832543f020c4104c08bab415aa16d50b2a8e254164e172704ed82f6c2d761fbb057d87fec3bf62bad06c88bbd2575b090905a488eb61802172105908be026b5b25b919dc496b67d5a16d704a787b9c199e23049f56c20146cf12ead864a8a334712a0dc30579835541baa0cf317968b0043f4e09db0bc3836d412ea0961107a4bcb63e3a0b9304118248c2e460b8f04ef833fc2ffe082d14e682ea46c5a1e4711e687f6c160e1f849b16c300412121fed13e68241c160e09db0fed85aec3f761ec705a482db42dea1f510ffa85c842d5127cd8bc285fa4179e09251d6648f36148e1e4704ed87f6c3db60cbb1a264a7361b2232cd0bc285fa41a4a0bcf06d48eb36100a0c6116664cb36120e26f504ed82bea599b1f850bc2826c411d232f49466c24243e3a0b93059385c9c114e09db05ed820ec3db616bb057d8301c1a8e09c70fd3822ec3bf60d070b2385b1c1b0e244d049185c8c3f0a344d06c882f241be9344d9614879c2489b0c01064a8b004531a095506da82c84121227d51eea824341b2208a905a44f63617261fed04fa85bd41b223a8c94c6c3254506a0bd5163a836d45f69368d85c987fb4751b173305b64aa363e3a0b930ff682c0c2e060dd30569880942e4e0bdb0efd8591c2d8e17b90b7a8364416d92b0d8bf482912661b0c950b6a83294114a38950f9387f6c521b1e3b0f704c4362bf61dfb1f06c276c17b61fa70b938b0d2741b0c95056a85b54194a08a51c4a82c9c2e4e1f2706538276c17b61fdb051d82bec3bf61e3b0b9d85ee414721ee105a8824c26beb0c010f8e824d417be24551e5c8ad64148d2ef58bdc8d2e4147126f585838a3d43fb60bfa997ac282445eb098b0bc587bcc10160d1b06e58d9e251eb20550bdc4c3d613220d40907acf2d4726a0c951c4a8af14164e172704538276c17b6083b0b5d82bec180e0d4704e387e9c11761dfb06838591c2d8e0d8705ea859d448e93c7586c8820a258eb3ab50f38896d248eb0c01053a8bed4756a25b51fdac37043ce12fb58600824246e72099106c883504169227d50fa882aa4121925b584848325417261fed1d5a82d2416da09150b9988f62756b0b9306c8835b442aa17d29e5ac2424192a0b931c9a88354712928b58b7a8291c2c8e094704ed82f6c14760afb04e385c9c2ff622349e9ac32541baa23c117d08e252726b2c010fd38319c14ce09db0fed820ec2bf60b2705e3827ec446b27d506e14f0d61ada0828961acb00471293435863387f6c2fb62c28941acaf1458513035950085c6a406b1f1d05c98350c3c862ab893eac7c743c8617431c6a4cf562d42090c91eacbfc452c93dd5860087c7413860b270b938276c17b61edb057d87fec138e1dfb0bdc87ee414721e190b0c87be43dba1e5906a04e35614721edd0f0c836e241ab0b270b938229c13b60bdb041d85aec3f4e096706c38b25417aa17d30f8a885541b220b4890aac92e474aa0bdb0b7d877ec4f493a55864a82e4c130e172705ea831cc138534559c908372a48ab0c010f8e858d4126a09f4902acbae414713f9584058372a5f2b0c8d0f218370a4f2b17b91600898842bf53395860082424196216b104a4835dc2fae2c0105c287e9c13b60906974ac28c46d2b170b064587bcc1016084b0f0d8d1241a392c9584b6881a2692b09db0f6d89f12712b0d830f4687f0a612b0b93059387c9c114e09db0fed820ec3f4e0ba7053d8361c3d263b891160494562e3a0d930b1183632622b088b0b0d8ad827c2b090905a485d4458292615860085f04542b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x323b0b4b8797c1112373b925989ca24e7708010b8e831742cae2be505748d06418b5353b84008782415020b3104588580414120d8b06f9879ac2dd617350f264c8ee68760dc3155587fd45fb5343b8400834343d1a085f0f8b82ba47aca1e8097edc782412120dc3155587e0c17ea080d04f88d44c2d520bcd0f7982d242ec60a8b0fcd85d243e263f9304ad8282c3f160c090b78858a46126086d1cd54e36e1002171d0fce82e5c176e163f0f4682ba41b862aab0f4087fd42de61ef31a894d56e180209090b8e87c741b260bf506468be545d720dc3155587b743f061ff504ee88a6c3f3a1e0305a985d4c172e0bb70fc985bfc2e5e23ad0b9082d24179a17490689859145d361ef304c58d44c18120a0904268faaa5d371e090425858ac1b120815052885de245370801178d8305c186e17ef0f4f85e7c45ea348b11b2828225e37171d06c98e86c18ba0c2304a98595c2cee0bff15f28e24c6a26095b0bf987bcc14160a4b0b798986e3f1623049d0dc78241212171d1af585f7c16ee0b7f05ab82abc7a9623ad0f7982d241096162b068d85d241b121e5d040a8294411321f789af5c3004121223ad0b9082d24179a17490bb18344c2c8a1e0906c98d3ac195a088904298fc2a69d71e0918b58245c126e0a2f15358b5ac2f5a3fc906fa878445d161ef311b5c212c678239aa96b5cfc2c639208150f0e89e047355316b84008782445ea0c09050485cc440d62a6b91358328c7f25226b86c985eb418660df51c49878442fe60a2b1994481ae3c120d931f55896ac3de60a8b06ad82b6c2de21f530f14858a42f6525ab84268d44a73570d9306ad82b6c2f661f529f55c78247e1617090f148a2143c392aab848487fb42dea09f50be482db269570c01048487c74196216b119ca8972c3f092f2b8fe182c9c2e4e1f2704ed82f6c3fb61edb0b5d8301c1a8e09c70b1387e9c1a7608bb0f3d8341c2c8e16c704b387e1c12ea1ea1121582fd47395242b8600832543e3a0ca50b0485b8477960d690fb482e1277970c01048487c74585216b10fc282e144b971f3d048c4e72e180209090f8e8e20c754638cb065885ac42f121f8505c28da343e7a0df5048c82b84172138cb8600835045f120c210f9082c846495374b8bad87a042fe60bf295a5c78241b261fa5055c4f52e3ffe27f896a5c298c3f09354b953e824224a971743057c4e52e2c361e1b0bf98202c13960c8b056c8ab643fa20a5106cc4c92e12120b9305a6824b4748630430bd685f4c3fa60d6d0b99879c416921f850522830a41bda1705047482464121a164504ee85d0c70a62bb305b98fc2a5d171fff0b8585b2c10561e9b0fe882b6411062c8b853c85ae2691716f3060587bcc141616cb0f8d8fab27e1708010f048f5cc72160c81054082cc4176e16770b6b828243ff222f49c85c78241b2624b310f987bcc15161feb0b78830241716178b0fc585fcc10160a0b04358586c1b96095b0f0e8d6b457ca0aad0ffc87bb467520a5305d98315473e6091705b28c71273e708010f4088bd43dcd21f38400878241b26098b0b6585eac18360c5b0604828246b5a1e1d15f285bc42f620aad0b4587fe41be633a9062582c6c1b12088105cb896b27ae7080105008580442e61ef304c5821c4141121738f048364c15161feb0b788302417161f8b0bf98282c10d6161b04ad8787457ca0aad0f7687fe414a6165305d98dea463892bb3840085c742fbe0b7705ab8213c17fe16ff0be782abc2bf224b30f40821c41412098b0bc587bcc10160d1b06e58ab643cb924b38b79827cc51671ef306f98262c2d1625249799c30041b020b8105a08a4cc3f86172705ed8591c17ea08e11d518e8ca52670c950b6a8b0043f4e09db052382fd443a53a33860083254172621d30fe182c9c2e4e08a704ed82f6c10760c070fd38341c2d8e0d871641827041b82373905c2829142e0a368d0b998aa6463a70d150be94874e18020c950f3982bcc19e62c01061687e9c10ce0c6704ed82f6c3fb60907056382c9c198e17db0b0387d1c1b862eb905c68b20c3d422f8904e0837043f06203505228dce413ea0ba905c282d3413ba1f231b4685eb43fea17050ba48591460a638538f12834942f9d30539fc98213c7c253f938400878241b2635130f7982a2c10961feb0fcd8e24c2fe6086b0b0d87874155a30930ffc87bb4675209b30f898256c14161f8b060485cc42de20d0106c44e24e1716165b1c894c24e3c12171d0f1485bb418121f8b05058256c57ca1f13064985af41bc5351384c58316c72270c090f89825c42ec60bcc9f09c78242fbe0b7705bf82d5c2f3e0bff0b7f82abc510a1ff9058e8787479c61ed11cf187bcc1316166b0575830242e6a1e290626836241b1a0a4b0bf9823aa73c708010f0485c742de6084b0b158346c3d020d890f2e87a6416521f789e71c20043c12336306048262c17161ef30bf985bcc1096088b0f408362412a21fd099b1c78243c520d8904258312c3de60df30b8585a2c3fa208510b784b98e121216f504fa85f246d192a6386008be8c58021fa706338276c3fb609070bed82f1c176a39a306a04be8e18021fc3059385c9c13b60bdb0f6d8271c1a0e39a306da8350273470c01048487c74196216b105c287e143e7a25289d51c300412120c95041282b542daa1655059282294154a1fc3061682c9c2e4e1f2704ed82f6c3fb61edb059d85aec3f760d7b057d87fec180e0d4704638271c2c4e1ea70fd3879ec1a0e16470b6385a9c12ce1e3b0fc3830e466860d31065882ac42d621eb10fb38335c2c6e0b3704db836043f0217890bbb836a416e61eb504ba87a843dc228851661837d43c623a4306ac8f30e2e8616f89661c7c7417261fed0bd68da3416da1e1d06228234c2eda091905e6825741a253343860085c1440860bb504ba87c8416423a43048482e4c475a304305a48990e1ada17d29d21c7c74172630430be982acc3cc61edd0f21821f4199a090c9821c350c5505204386008350465062b830f488da3469052b83848487c741726) (ReplayFast.packedGroup 6 0xc9305de836cc19462f6f8f2e87d4c2e3617f30bad4adbe2e3a0d1b0f2e897dc3db20bbd1e278224a72df096113704a5be2e3a0c1b166b8586a7cdf08010b8e8364c691e1fd5051a8245c2e020b9d12278328c719e222f1f978f6bc3c3a0c1b0b0d87bcc2fe60d5b0b2d87d4c1b6608929ed7c78241b260bb30fa98356c16b608db0f79837cc1416170b0b6582bac18b60acb0b2587b64149a089306c487d143e920d991057c79e43fa13f2f86c9884bc3c3a2d2f0449826cc3ea624691e0c8356a5a5f0c5b0b2d87bcc2fe631c504358dea2425f1e09060d8246c3de60a0b0425829ac6f520d889117c78241b260d0911678ab3c3de60ccb0b158356c638a1f530f0e8586c123617f3050582e2c1396165b0535827643db20893062a87acc19c61e39060483664145217789567c306c63921e1c9167c78241b260b29050a8c0643c3938cf86c9831b4109a374f0fa98bd3e674a0d5a9ba7c364c789e089306d987acc19c6354f1ca787b626a9f214f04ec8e53e1b96080b0bc582822429f33a5066583664449e0c55043585fcc17160a089127c78e45d353c4f84ad8282c3f160a089227c78241b260c93062d8296c2cb61e5b04ad87bcc1be617f304058282c10960d5b0b758222c10d60dcb0fc58313413b20c6d0436836243ea60a15060483154145217390fe84d23e10021e090b8e8b43c4bee1ed91f7b82ef417c217e11e078224a561f0d930fa9858542eca0c549687c5c743cba0d1b0f798262c18b60c931407821341411360f8b8e8317414ba16570b3b8883e1b3a39569e07c596c2fe633969a07c200419820ac10f264a03e2e3a0d9304498324c2d460ca30f2e8346c2e361ef30bf98306c2eb620610f0e497de1b963af704058328c3cb60c929f7bc5c743db2213705de88b1275ef0d930b658372c3de6080b06ad8796c3ea61f6304494a3de192a1f19064c85cbc3c2a1eee9bbbc350c2ce5277785748344413b216b913d487b2a7aef16bb1bd0826ec1b761fdb051d82f1c2cce3c769f3bc7eb411221f0d133bcb21474ef1f0d1e644a9de14a20d88993bc2f5413b61e869e3bce20442912c77857d87fec5a7124778f048787411da0d890b8887f427f6f1edb061d8276c14760b270fe38e2043f8523b78b8e85b2c1b961ef304058346c3cb62be50f2e486de2d4616e906498d15413b126b78f0485c741b263dd70f798262c2d9617ab1112830241412213705de836f42f6209f305f9837cc2fe616db052585d6c1b1216290f14831542f6631378bb287d4a426f21d704004f8de1002171d04c585b2c444a3d5706048282413b21e5d0f1083304706f1f1b0f408282c181520378b74827645faf16cb06e587bcc101616f3042585e2c46093dd7840085bcc109623050bc58202c1b9621d784ec87b6415d216990f4049b5e2e3a171f0f4f8cea42f56086b166bc7bcc2fe60d1b04e58596c3cba25570f6c4fd5e2d460c931babc316c12b61ef3050585bcc1096261a9eabc5c7418b6222512abc2ef4112539578b8e8dc5c3de6098b062d8af943cba171b0f8d85fcc14162096912bc5c743ffe23f8962bc2004472e1ef30b798212c2c561e8111828214417160b790bf9824e4672f088b0fe848e5e1002170b04c5828242f622a970f4088c1410a20c4b0fe8837cc12723a978f1582de2552f1e0904f982fcc1be617f30f158292c1b120a51040a87de2412f0a4b060588c125e2f2fa317954dc5e2e3a16f304258346c460a1e5d0fc58af941416095a928bc2004131616cb04158302414120ad9055c85ae43c420871054a87b443d02177904f9837cc3c5538179df387bb2502f1feb040d87bcc1be6098b04f98312c46093be78f04834243c523f99174d4f79e18020b9305938276c3db60d470fd3835042fa60db505908c10a4dcf0871124c4eb9e2e3a3d4b0f7985bcc10960d1b1182879742f163f95156c4c39e15661e6311c04fd9e192a1e730579835542daa09d506ea833cc3ee63853163387c7417260a470f238276c3fb61fa704bd82c1c580209230b9183574123217849633cf51c18fa16c306618a29c15fa0b7d1ed38795c3cee0b8f04cf8277c179e3fc716d34f69e5dca1f1c96d3c7c741726202704748ce54544e0923069185c8c2f0a17f9048387b6413b60b190f838d194138a0caf0b8c837ba514f1f1d1693878f41232167b0f3d8276c17b61fa704938b0042eba1ffc9693c7c741726339515138248c2e460d5d0bae85e143ffa0d0705ed8249a544f1f1d160087e9c13b61f3b048382a9c6a960a450b1e8358a404f17f904ec4ff1e3c120d930b658272c1b961ef30bf98202c2de6084b0b0d85e2c460a0cad055687872438f08010b8e829a42cd21df706878223c1b1e084f0b6c85b2c13960dcb0f7985fcc1016161b0bc58796c14120c930bd88328c109a31c50f0e4f51e18021f1d05c98d61c10460923069182c8c2e460d7705c78277c19fe17ff05e785fe4599a0907068382c1c13b60bdb0fed87b6c118e17270f6383504167e0c010f4682ed4620e172105e64d61e18022c010fd38219c18ce0a670b338276c17b61fdb041d828ec3e76167b048382b1c164e0aa7043d8201c198e09a70bed8581c3e8e0bc704fd836ec69560c3905c6835046a960c210ffc82d347c0d310786e187fd455553e0786008242459f616d70b678373c3e9e094f0f738333c2f9e1e8d1a7d8370c55561f830b908fe1417ea2f950ffa88eb4149e0bcd05a485d8c1a2617490b228bbec11d22fdb0f91829125df72a6b16b58ff2479f61ef304c5896ac14113cfb91b58782259f71fb5127d4d3ee3d1a2a62927dc20042e3a2e7b0f348339c3eae1df705078343c67721e8d0b658372c1b863f850f798202c3f060cf70bc58ba6c7cf717b105044b9ee10021e091aad823a4148a0b850f918358c2e0a09dd0b228beec182e0c370bf787c246e752fbb84008b2ec2e7e17df05bb82dfc16ae0bff0b7f87a3415d20dc31fc287a043f060aaf04f9892cc1be60a51040a878ac2ef21e39104c4b2ee71b608010f048d4ec4e76)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162b0f15824ac3de60df30bf9859ac15d60b9b22d08f52c3ed6090b112b85cd419d21ebd05d18348411e228c906265eb861002171d0bd587eac10d61ef306f985fcc2c560c2b04e592904cc821e81112b87c64ac8178e18400903843d024a410688830ac67021630a070c7c6410a20a311d4c825e29ec30a1f0f46830b47f7e476184969b5843f4e38df04ed8204c74c1536185b99828418aa2c19068d5758646721786b6b0c24b4cc022e2115748f1dacac30c950b8e830b4fd42179f05798fefc143e1e8d37d09f1842de60c0b0f798282c2d9617ab0f8d87b6418aa1e5d044c820bc180a41a0b130c30ec52025780be30d918493422d1f068d87bcc2f5661a0b230c2004192a0c0504178927c2fe60a2b0495929043d021f190428825e2df430c950b8e87ffc113a65a122d087bcc2c560d9b2cd083014105e170d124f85ba4188617f30bbc828ac3da20cb8b2d0d8a84b34145a18b65820accc8159a18b7482764934309cb0bf9821acc3430c5520d0c24b4ec017ea185b9831542f56086b0f7985fcc1a3609cb0b2d902846cf16aa18604828243c420cc10f4058a8610020c950602820bc493e369f0bf985b2c11160a2b0f79828c4948216f33850c21443d0150a1bb908787ac14333690b8e502862e3a26d7061e8324ade432abf0b8e53c8651fe3128bb90c7c343c4a5b20b390c786c10160c8b1d3b56c86192a0b4d3fe085f34fa420af3051685e7afa436d21050f57486147224e8b690da48474ee1f0b0445837cc2fe60c2b04e599902d24376211d3b820042e161f0b0f79837cc2de60c2b2710d29043d017621864a85c7474ee170b04458322c3de617f30405858ac15560d1b04e5831ac3cba0c550b4c82dcc3db2179f055e85af41af20cc5041785dbc180a1f252ce05ff06192a171d050f92304e1827ec11d3b85c2c3de6162b05558346c3cba0a7d04de82af42d7a179f06bc83314125a3fbf041785dbc180a59c1860987a4c1b4e0ba704ed87f6c138e33febf60c20042e3a1fdd06ee82f742fba54c13660858c416221e810b7987fcc3de6080b0575833ac51927640b660c7c2c1be60c2b15a55530610023a77044585fcc13967541056c523063ce63a78b860d2d0474ee171d0b858222c3de617f305458346c171609cb0f2e87b6415321699129252d061002794132a087a0474ee088b0bf98272c3db275418b10878845ed1654186f482c44607179418b8e85bcc3fe61ef3040585b2c15d60ceb04ec8a324187a0a3d3b20c7eb418995641855e835e2cc83171d0b74827641bba0ab8b520c298c11794a4185748344419715241a9c097104125a16febe20c59441b115c4184968213c17fe2e84ba20c78242de60bf30f7985fcc13160a4b20205210610020a090604821c45a9140418504830242ee217b106c453e062dd20ad8bbc0c3444137157818f6d85f6c13b61fdb05938319c42914b8185939f402e70308e91ea554e0610021e09059891602fb0308010f0492404b3025681059882a248b030bb70b3b8abfab3031e09064a85a24172e165705ab8b924154a0d5b0bf387bcc18e223a4ab40c7824192a0d93314085e943bee171f0f4f8c1fc2f3d6281864a9b204109e16a518ff5b206192a171d204083274133a16ff0f9285a94154a1eef0b6792c0414dd6081a1808282281030c950b8e9b4043e4a16a505528dbfc5d0a0a9d06ce8373c12de4b018638886941412253f2180c906413157d018be18877c3f856d0185ff882645c920d5b046d87bcc1416098b0b258df7a920376010bcf82d5c16ee084f05ff85bfc5d096e018be18f2043f857601917f8bffccc03397f05c95180698027a018fe182c9c3e4e27a104ed87f6c6dca1fa705d38f1fab8030a973600d1004980321c1054187a0c406a17c2a200c7f0c79720b2713d0831d413b60d470b06580062c620d110b88883e25fff3dff1bffc369c174e09db0fed8cffe3f4e1f271bb04f7fe13261e93197f82c9c13b61fa717104c7fe111e0d8f15f48cee25dff2ef90b424dbfe2d5e09ef06388abfe5e9e2e48997fcb5fc3e3922ff84d28285c146e0bf7044f8367c5d0928ff8f8e87b6c18763fb704ed828ec164e0da70fe385f0c1326257f0f494b5fe2f861fc312bfc7ef46409397f84e382f1c13b61fdb05938369c18ce267f8be187f0c13261e9305998fd0278ff1f1d05c98264c3d260a6304318df0260ff16a504a78fefe192a171d0f9282a942ede1eaf125f88afc13160d8b0bc587bcc1be6080b05558346c3e560dcb127c8d8fc3cba2abf8b5e826f4198922bf84008282418121fb115d2492fe2e3a16f304f98302c3de60df3050585b2c2e5616ab0f8d893e43cba0a990f6c85af41989253f8fff8d8fc3cfa089b0b4d87bcc10163aa49b1fc20043db209d9064c87ba43d01223f8415830ac3de60df30b798212c1b162d24981fc2004134217a10f404bf7e5d122c289befc20043c120c9516928302414120b6f059282fbc3ee20b711dd287a0263bf177106044877e3d060a83101a4bb7e164e36df84ed87b6c5f113adf8b8e85c647fd20ad9048287f74198a16bd0f2e4e37e3e3a1fa706338276c3fb60b2705e38d3043f853b5f8b8e8356c2eb61ef30bf985b2c2e36249f0f6c827641bce08991ad44f97e493e369f0bf982eac10d6175b15874c97e10021e09062d8256c3de60a0b0b798212c3f160d890504830246f3f0db116a449e7e2e3a0d930b658372c3de6080b068d8356c3cb61f5306498224c11460ae30f2e4ba7e2e1a2e949b4fc27642dd208010b8e827643db20ae9044c87c647a3d249f85f98272c2e3609d90b748b47a7e3f08010b8e827643db20ae90b7482a6419323d1f9c1b879725a3f171d109b879724a3f1e43043e4e47e436e360f170f8339c3eae21c6970fc20043c12171d1f3782a0416620c89058082c2455de23a50f798342c13560d1b06ad82b6c3cba25f704ec87b64177a0a9906de822641126165b0bf98222c10d60c55158785ce42f660ced06a887f4255df171d06c98adbc3de616cb062d87b641126) (ReplayFast.packedGroup 6 0x3c4505e25e3263c120a09060485ec4722170c98f869032468b160c98f0d9c24281932d29058e5fd262e36165b29a45bd262d7609bb06dd8276c3fb60a3b059382f1c2cce3024a5a4c5f6c530a27e0a9a4d8284192563498fff825e416f20c1506215b52618c24948a6a4c5c741b260d1b06ad972228a9316f30f798316c2d460c92a4a4c5fe4fc9217f305258fc84dc917e498b8d98284493d6e49ba24919229c930c9506aa8b0044d720cf8a324c5c748492296f2d288fbdc3cba0d1b0f798f8da84930a7d1cab5f1262e221fd10428859e49c4174498b3e886daa8930c0104e28371415420b58ac24c2e4cf71217d30b9387a0c17b616470b7a5fe263c120d930fa9830cc82621e1cabc4c364c1ab62824a3c4c350c5f097b89b70082e4ab7130c55104c85eac10d653898f7985fcc10960b8b1692576261b261f630fa98356c2eb608db0f7985fcc1416098b05f98f212e3130909064a82954122a7e898559835b416916e899254821aa9d130c9505728218c3f09668984ad96a2414161f8aad44cc77c64bd6a89a4d8956c4be1243b1181258a26192a0af30efe82a4ab9131f530fb18797299131ef117c05d2262e860b511fd259226148e47b10b235e22618021e9106b6820a410423738a844c30ec4fc20a3b0fe397c263e3a177d34d853c2618020909064a87c7417260b270b938229c13b60bdb041d87b6c2d760afb06a38271c3f4e1dfb06c38350416920a3916009f8243c860d430f6e85f4c103238d8bf04c3004192a0b93350487d5414aa1ee50be997b442fda33d4b504c2424192a1f1d06dc820643dba0875048682aa411520bd905ea5502618020909064a85d0c9fe20b2704ed87b6c2d761ffb06a082d243ea21799110253fc61b86177d1f3255fc6192a71f106aa8235458026bb10fd38219c18ce16670ba18276c17b61fdb051d8db942bf608070bed836ec3f7254711d2487be2e3e35af136d8996c417861fc304ed82f1c2e8616fd0afd87f6c406a1efb2e9056bc618020c950f8e82e4c164e172704ed82f6c3db616bb057d87fec1a8e09c70fd38359c2f761dfb05c38591c12ce507121389f9c42e8675710fdc87fa410323a4906a087b747c2a1ef90bbe859542e2a3ab50be9837d415663c7506a685ad2eae30909064a82e4c14aa16e50f7282d242fa65ed10bf6859cc2d9a090cbf38c30043e3a0b93051c9f8c449d20bb90be987fa410320d430bf6835043dba08750486509c618025471051c9f8c417721f51131c551c618020909064a8234419a20d4105a487fa4e461507186008325412aa1f550bdc87ee414721fe91d2485d0c76c947b184ed82f6c2e4e6db0b5d8cb004c3620a67051c98ec6107609faa1d8c319c3fb617db13e25b6c6138e1fa71600996c2ab6334950593596c63e3a0bc30fe185ef4d36316fd0f6e526c63f8e0a3b061d89f12c3630c95046a89e52fd630b511e6157ac6192a7fd105c953ac62e3a0d9306498224c3d460aa3067185b8c5edd4ab185de87972e56308630bc254ac62e0e083b051350ac6100264b106c9572c617261fa706b385f4c3fc63776b258d7cc4d1621f5305388dd2ad163080106c99dcc43eda0c911ba587d4afe632439060d57cc63c126d3106c953cc686621e08bb98c78241b261f6d047687d4c1ab608db0f798282c3c96164b338850cc610960b4b0b9483622da631f6d04768b182ea6316bb2da88276c1afa4b80bc98c88fced21593184848325414aa0ce50b3985fb4169141318f1487bb2fc630909064a82c9c2e4e09db05ed85aec15f61dfb05a4828e42dca17b8b918c5b943f71523186c993f442dda3137062a570c6e7a20b48b618c350c12194c31843182a4ae8631e090f0e823b43eda0d891234829c419220ac8b818c262c2d961ed9302882762ffa308f30bb985f4adfa316c50b8253f463c121629049482ca49ca21e1cbde8c7c7417260a830f418aae2e7a317d329e8c7a0c10c60d6d05595f74618020ab512415b74612120b930ff687f2419660b6ca2e8c7c743dba3da704e3880d413b60863048385e1283a31fdb0f7d830e2bda30b930fdd87e9c2d5217ed0be959b46f9a27d012ca882f0c19fa09c7101a8276c10c609070fc25f3463e3a0b270b938276c17b609c706838b52c3db978d18f8e82e4c3dba3da7199c82f1aa1a30d1b0b8d87c6c3de617f305058262c14960c0b169259d461b12475185b2831b415915b518b5d826ec13b61fdb059382f1cb2a143518f8e87b6c187609db051d82c9c3f8e1edd067e82a0c3f8559518f8e9f40419fa1edcb8a8c346c2e361f1b0f7985fcc1416098b104b539463c120d93040e831b410da339906c4569463c120d930b658272c1b9623b70f7985fcc10163af70ff5821ac3cb61793064989e7c14660c33062a8787416521eecb028daa841001405186f987cac19095f9199dc85b2c13961ef30bf98212c1ab6161b238856e462e320cc4b5c8cbbfc14114b91840085c2c131616310ba082822fb2308710504879349b23212106c55d64618da17b10b26596461002170b04c5828c414420c08a4c8c5bcc17e61ef30bf98306c2eb65e91858e9fc441a394e9193308e392ed230ce9137c55a462e862828b348c78242de60bf30f7985fcc2e160a4b0b188fd84146142918f41835b41be95c91859387c9c13b61fdb0fd382e9c165a2e20bc48c78242c620a3104889f102e1231e0906c98b924568940918bf98f362fe231e091c508364ade231e0906c9832b4155a161cb388c2b241b11471197249ec46622a0b1cad88cafa413b16b118b858a1646d2973118f048364c131209a506d282e942f4a1fa5061b877dc2fde0d1f0b8f87c7c3d3e099f0f848314c2ca650a105ba878949c216e11843c828e29c230c950b8e99584a6c2179f057993d84180a082f220885bcc13e61ef306f985b2c10561e2b33208895c137a5640a208c5c743ffe78e13d7083154143a0c1d29f09290415d20d110615828ac1be617f30f658326c3c162ad90f3e85f7410e21ec0a9f0c20042e3a1e810f8c8214412f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ef984ed87f6c3f4e1f273dc45dbe62ff20ad8ab7cc7c34480a3cc8a37cc325464ee38e4ad7cc5bcc17e61ef30bf98306c1496175b38485f3e63e2e0c3f0f9b953e4e9f30d250b9f553e6470a2405227cc7fe42c620891041f5a3e668ca37a104e15c3e610021e090b658272c1b961ef30bf98202c1096161b0bc59bc44a6f27379050482cc47a217379b1bc83472a6f30b1d31bcdbc4416e60b7711c2575e610ce0a6705ed820ec100e09fb1bd2515e6178e41d1158c565e612120c9505c98295412aa0d15048a85f4c16921e833c44539e6542a0c00bb3cc7fe474f1567984b9835cc3d2a09950bca93ee2d4f320911e64529e6799272798b858322c3de6080b04258356cc1916c798f2f8ebc298f30c0930dc82822a8f30c9505cc8785419f178798612833c4181168798b858322c3de6080b04258356c3c360c8d3848820fa9f735c2930005dee62c6234c90588883e28f730c79041c5eee62e3a60a11b3c9fd2411261ed931dcc30f4956143b984c582e2cbb731ef30bf98212ceb73161b3d88556e69d72173f112282dcc7aca7eb924dcc7bcc1a3660a11c8f586e610027ab90f045fae6e0622265181a982829d730c9505899aae415de1f252eec5eae663be379f06c45aae6192a7dd9055285ebc827209653e5cc2004c4522be9104c95ce43de6098b0b9585eacf2720c550fd88b9243d020b5b064c837cc15b234450b5582214de415739840082aac1ab62e492dc4831543f56086b06f985fcc3e560b8b3c9c87ec42fe21e81064c82b64110a08c4bc9cc20043fe21f710f4087ba415b20b450642504e63c120d93054a87a543fca17e52e1c8362417620c2d05048899417161ef30bf98356c2c3621810fa9570e61002171d04258312c14961ef306f985fcc131616cb0b9585aac17e60b2b25ec8ebe444ae3d4b04de85af43dd21e810fb887fc4110a0ac4b5ecc30b443494bd98b8e827643db2363f04f4980a2fbb31e252eecc3254100a711906f282954bb32442938ec85aec13b60b27230c5c766bab250d93b6c878bc185a3a111cf289014f05176d984848325417260b150b8a87854169217d3064185e8c91b20bdb05038341c12ce1705055985eb417922d4b0bd7830b4e3923884a46cc5c9cb1d21fc2a86cc7c743dba58e906168a2145fae4869181282654164e3d65058e8347413b6086d06368c7142c4e1ef32dcc9c0c2bab31f1d2d0c82c9c2e4e1f2704ed82f6c3fb60c070b138341c174e2e210be68bf5ce4b21e2f1b4f9416413ba3ae70474833a42f5e0a630bc29bf4415257259864a87c74172617150f0a85f4c15de17051f8f96e643dba09dd0bd18eb9c11d20ce90bc285ebaa0b35b990f6e581662e3a1f1d1b4f96e643dba09dd3bccceb9c44ae0ae9066c82af458ad5b998b8e832f410261e430bda8895c10fa1fdd1c5457666138e0dc705e38276c17b61fdb05938369c3cce168705a3826ec188e731906869b26412120b93330087f0c2f860c730be987a0c16660d7505498304c159a0ccd050685d0c19520894b64cc31f43e1a083f238c85b2c57d21ef304258356c3c12090906c982e4c12ca176505b285ebc3ea60d890b59830a4b8614719864a9ec667e3e369f0577878543c5d7319be8c831f4185a28852ef45f466172658e906168a2143f8617c31d08831cc2fa60b1d0f4187eb4107d7119b50c85aec137609db0fed82c9c178e442906d48789418c24619ad0c963a460495a1986868c092d4336ce9063e833f41afa442904e38371c2f8e09db05ed820ec3d0e1e6705bd8221c16ce1e0705d487a84c0315019920288f52c0330c950b8e830b43c4a288517eb827643db208e9058c97ba43eaa5de926f485ebc160a50d104f48ca943cb95de99d08892241a394de9848482e4c1a1a1f0d041f9f0a42fa67bd129e891744169217050f948304c2f895ee984848325417260bd50f3295ea485d20ce5057282d242fa60c291f8f85acc7cbd42e98bd7922a4a4515ce98ba1833e2d9d3178d05d4916a43d421e25207483434b1d30c2d1442921a4132a0b1d0fd69a2a281d30c0105c999ea484d26269181282c9c2e4e1f2704538276c17b61fdb041d8301c1ace08bb06838259c174e0d870f86820fc9cd236a93e1485f4ca7a2086305498304c10261705336885e143f821e70a734c32543e3a0b930faa82b949f9217d30bf18590c15260a630f6e589a6b9223024a134c2004185a2885243482654163a0d1d1eb28b7943de64b9132c887a0290d30d932bd482c741a3a086d16f28c7243de62ac90bd589d82af531e95174259ea6172609c71f028276c2f9a0b270fe185f0c510a55a91d0882c743f5a0d431640820faab531f0d3e80820fa8b5317af051295aa42f9a0c710630946a614120d8b06f987cac19d209651d738368c130956a9ad54998041a1a0c613e5456aa65c420ba70fed87c9c604a0d0d0f509f2a6185a0c7114428e844163a0d1d0504821b418da3d4918e25a2a6191a083ea454c5a543d2a1e0906c985ebc160a5129043c833a4493e09d90bf985b2c3d960dcb052585f2c1456086b0bad87bcc1be6080b041c834ac3e56178b3b48897e41b1217e5050a8b86410661f52a894c78bca0527e28a094c7f8c13897e2985f282bbabc531f1d04c987a4c14c62cc0ab14cde143db617db061d8276c3fb60a3b059388212a4530ce92d88588a657d220991b1f5f0a62fc64788ae14c5c2c19161ef304058356c18d625e8a214cbb843e3978298400858c4146208513814c34443d015029860995122c0530c0b054c8282c3e361e5cb7e4c5f041a814fc984848325417260bd5067282b9461495bc98b469aa22d7930c8d38f88364413225408b1e4c31ec3d0e3b88bee4c824474ed5dc98f048364c195a16ad0f9f822444ced45c98595822ac443159c9860d94e242c3549c9b36483252e3931e9504ca8b92441320d5b046d87bcc1416098b2b64c592c5a4966c98f0293c828d933e210f0e5eb26415e0ad8ad64c78242de60bf30f7985fcc13160a4b06048362412e20b710afb8eba43d26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90905c987844167217790fc19e8543d860b270b938276c17b616bb0fd385eec16923c350be951356b8520c550fe8829ac3c220a0b048d9b952c1ab0ad904bc824e43c725c290fe853d562e16098b0b6585eac18360c5b050483024136217b10638825c488aa17f30f4582cac3d5609053f2a83154a2aa0a510fe8878442e726e55056c5455648d216f1067196e42fcab0be5040a85bc2dcab1e09048482c642e3208ef0b78830a43c521e1d0bd6821343e2617631c7285f1413b6088705dd82f6c10521ebb05a4511563c120d930525824ac2eb678c906c487874102a0a5104368213418aa1fd10fa993a543e2547958f048364c2de609f305f987bcc1be617f30b858262c18360c5b0f158292c2eb60a093c6485ec43c3a0d89043682134102a0a510fa987c4c41321fd1274ac7acc16721778ab4ac3184cbca53e5394a82dcc2dfe0bff18c25ca56d92a1fbf04bf85dfc165e54e537245b2561002171d2e0a87e7c2eee16ff05ff82abc5fae1eb51b4f9f05413ba16e906ee85f7415b20b190b8c87c6417de6b150f4092c54cd216b15868889b9a962b1f1d06c985bcc17e624b30f7985fcc102a0a510b858262c2f56175b062a87f4418121765059c825c43ea625170b5987e0cf42a1ec305938276c138e3f691c725e85617261e833de885f4c12260867043e82f6c3c4d7c15bbcc85c72b82b171d05fa99054dc920a9d1107590562e3a0d9306018280c3c060a530b9796294510a28171c0b8787418da2e9b0f798262c18b62517050482ba4472e084d066c8324aa7cb08010f0482cc4176e167705bb8282416e649b904c559796d3ca0b77065b82dccdec969e5a0f287c34470a43b91a629d61283cb0dbf05b992392bdcb08010f0487c0411020be10bf082e5c2cae0b570f7382dcc18c21fd10b858222c3de617f3068d9e31299cb3a770f869c9e2a9cb170d0f289ac44146178e59cf293692b1cb094f06309cc4291cb08cf0f5f832fc18c253653a2485c348c916f658400878243e1a536505989a9e414117b65846785b3c1b9e16d715c2929e2a6cb34c521dc95c9286cb24211d3b5f596192a1e0531308c4a29acb1f9d042e9da92aacb08010f0482cc42e621f3105eb85b5c3fe209650674901441b157e65860082424192a1f1d3e8091d84164e17270f938595416aa16a50f9282a9413b60bdb0fed835ec3ff609c70b13879ec3bf61e3b0f6e834643c863cc10f90835643dc22a653f5882844e9116fa5864a9969412ea0cd52eb059e96182e731104a75ee96cd2208aeadd2c30043e3a1eb504ba832d4116a3f110f6e87c843c863cc0a6d2ce84487727584aad2c7cd4cb4b1eb504ba9e6962f0e275912d45a69618264e90a4d2d72943ce60b730f4a826542f2a56a53b5294904fb0176a5bc5283252ad4b0c953e5283014acf208af3c1492a962e16088b0f7985fcc560942a585ff959e2f94b5c413ec057296192a43b9316297314f98a60a5057991c92f14b0c052c52c5c741b260c0305018780ce10960a5b8c29d6143c4a6f051b145bc96136a160ca792c292ceb717725a5a48be22ae4b0d253ac259c96124a7bb8a392c2424172643250632859941b3e161f0f4691112864b0c8d0f8e82e4cdc4a082304918348c167e71853f1287c9c3fb60ba73ac283494104a0a930bff5f89640b2782906575b89618021f1d361282da42ed2178f0b0796896e30a0a310bc89e0a415ee205919c28952af84b177b3f7c823ead84b0c010f8e9bf143c6a0ddf38c292092f04b09750bc39fbe43f0d4825851885e44a10a78293a02858bc2eda5690b7e2c2424172673c535e2826b4175a097f38c297b12d78b62613a629ab12e78b0a3f3e8082c9c2e4e09db05ed87c1c3f4e0d072ce28225ce08a5cc530e25671618020909065882ac42d627b44b0e2dc1143e9e1e252adc57b16146278290bc882cbc2e867f85102c51b1618b65db90b2d56b162e720c54b562d0b14a58a1fb717c454b16d18a4244b162d89142d9d42c5b6629f31670a67584ae62d89141b9d6cc5be2291d82998b162d1bac5d316eb0a0825069291d842ead78c584e58596cf77168c586008242419620ab10b5882524fa020b270b938276c17b61f070fd38341cf68b0c9505c99d614104a0d250b12830942eee17d7041b9b5169d1217d3068a87f8c1b8965458400830043c120909060885844152e72790518858c468b234c9058882f9c3d021743102c87e44164e0d8904ed9d0141a8e176d0f06589163c4a7584a122d6114b8897c4584129d612b88b090905c99561418ca1665054691116e30a6784bc22ca414d209584586cf9e612d08b2c290f968a3fae08b163f042f8587c147e5384bfc2c80a43c195f858f6d90d4413b61e43059385f0acf0b0a310bc89ae14f0520c2eb5c2c5d0c2df233850be154e16870a0d3f2ac250e16192a0af305078217ce9f2758592028fee2ab0b45853cc28283a8b0b69853cc2c2a34b30b508917c45a61694f24e8538c2c5c2c19161ef304058212c1ab61e1b2f4853a16146216310bc887844107e0801064a92214191a7d0128429e0a41a220b270425878bc3d0209db0f7985d0ccb223fa506128785415dd4885bf82820fae10b67050b97542163c12163137828bd82fe0b0c8d06c195fc2de0b08010518858c43f227028b382d9a44f052170b0f8587bcc1be62e9b06158eca2c60b16cb2edc8272afa0b177b067d8276c10761fa70bd382e4c3c5a39c0bc82c304c191a79f8b482c2c741a3a0ced37025441617e62a0124c850416109e1f7705b98871adc0b0aed1564538167f6a0c00bb02c2e4c138e0bc704ed87f6c164e0c67164087f0ae40b098b05c587bcc2fe60d5b0b0d8b92444294c05a4028f9eae80b084b0b2587bcc14160c1b046d8b9241a3948058f048262c1b161ef306f98212c2ed616eb06c483634eb2157f98f04831c41412098b06c587bcc1be6084b0bb585bac1b120d8d1fc0577e63e3a1edd0fac8298c18266288b2fcc2c747aca59c8bcfcdf404c3f20b2705498276c10c63924b0fcc369c174e) (ReplayFast.packedGroup 6 0x1f230f3187c4c3dba1763128f59676192a0b93154c835b463a5699d864a820a4abda095506a1827b43c261672af4ec32541aaa16d506ea87dcc58021fa704338276c17b60bbb05938221c913a1ef30b858262c2f561fd10504831543c2209b10bb2820a42f5a2acea44ec212c16960ccb0b158356cca3a161b0f0d8246c2fe6080b050582e2c13960c8b0535830243fa20c5504b882dc411de1739059c82b6416326c1d06cc59476823a09cb06e585fcc1016088b0bc587f443c22441ca08ed207414621fd10f0891074171617f3043583154a4621739059c93cc415b2097105b882c641b3208ef360ec5f145d3609130fc19ef441b85441d85049e324136230050f0e520761802088b0bf982e2c2cb60a0906049e32413620c7104b882dc43c3a0daf047785eb4109a55ed0f8987a442ec60d41284682c6414b260d50517557b6192a49ed06ea8b00410524fad0fd3527b618021f1d05c99f404ec0a0b270b938276c17b616270fd38591c12ce17d30f4182acc85221e63065a87b741a821e432e76c244c12b2087ca676c20043c120909064a85c74ef5a391f053e859f472ae16690f3487804737216cb0f658272c1b9663050f79837cc2fe6080b0f868212c1696162b0bb58356c3cd6088b0b0d85e2c3cb61e0f0b9a8a32414120c093c6492cd4de9209b10638878741b1216f70bd68213418524fd1051482dc43e260b490fe8825e413ee176306728784419ee16390ba187854c0da17c3059385c9c13b60bdb1c928d1942c8e0cb52148581b6192a0dd50679820a4724a4fad84ed82eeaef5b1e0904278a2145fae28173a4687ad496926f492e16924b41b1262ad04c582e2c87721ef30bf985bcc1696176b06ad8222c10d64fd11464831549d5a0a51055785d0ccc994ead840085c743fa24aad046087d04fb2230f91d7352ab610021e810bb296ed2c55b1e09064a8364c14120c0911829e32418e20a2905b8858a42de60bf32882882643c3a0b6f05f787bcc2fe62ea9043682c942e16175b0fa992f343fa216b30b9c822e416720aaf1d7382b644a2e09dd058c87e0cf1a27a1504898370c10fa37f90593524b610020c9504258292c3de617f304c582fcc14120c093818821c418e21e8105b787dc43c420bef27c082c94f82a4bcd0557570b63c12171d06c9834242f620c6d2602828243c3a098b06c582e2c3dda0bb30f79837cc2fe617930bb585e6c10d628c9062a92cd41aca083d05d152f36192a1f1d0ba1999343de6170b04c582824181209b1043885ec418e2097105b7933341aaa08d506ea8b0043f4e0c6704ed87f6c120e0b2705538581c178e0dc317a287e14148a1705047482cf415b21edd058c8244ca1194ccd8f0482424192a17c3059385c9c13b60bdb04e387e9c1ace17bb0b2385b1c9a9a0bf3288285fcc5d521f0d05258362418520b7105a482fbc19ca1e150b1c8daa4d1f26d4d865a8bcca9a9b08010600936943d022ea90f868308414421f7106a087f4417de0cb52cbc878442c7236a906fa9b7445e65664d848485bcc10960b4b0bb58346c1ab64aa526d288c1451922ea906c582e2c1be617f30b75821ac9d1a17c3059385c9c13b60bdb06a387e9c12ce678d0ba482d241bda0cd1048659e363c120d8927e8831543cca538d291887872a71b080106c982e4c2f5a086d0fa985acc2fa61e83055987c8cc31a1f910f409f644681e518d859a8eb9ac31b08010fe896ed43d0208c13ec853a36192a171d0fb98b0043f4e0a6704ed820ec164e09fb175c9ef441b060cbd061c8797469524e48ba46c5c34d209548dbeb28b00418ce1fdb0bed8c4a2d11b086d06518cb843c39508d967291be2c11b1e0906c48212c18960a4b0f79837cc2fe6098b0bd585a2c2d560b2b05048302418e27e5504829455418a95d0d8f0483254fc1a1ef3042583624102a0c55043585fcc17160a090604831c416e2460cbf06c3254131617ab05048315418e20be52306c36bc164a08eead06c325413f21ed504ea879542eaa0cd50b0283014175238532f7295fd2a81b171d06c985bcc17e60c0b0f7985fcc14160c5b0bad87c6cc1420c93044985a8c19465c88abfad63941002171d397a85a042cd21f5706878223c1b1e1e010f4e87ddc109e0cf7063082dcc737216cb0f658272c1b9670f90f79837cc2fe6080b0f8685dac3cd6088b04358586c2f161e5b0b9a8a32414124b35222a5cbd63c120d93347a832b4155a16b70f2f82efc2cfe0ccf05bf83184fc920b7323645a3d62e3a0d93355a82d3c149e16cf06e785f3c2dae0b73213a826842f42303f0b79827cc17e60c0b288287bcc1be617f305058274417a21e4b0bd58306c18b6174b05658292c2eb61f1b313a8b404102a5231104c85ca42eca0b710fa9929d4552e1eb3042187c4cd4eb16a30f2e529d62e3a099904de8955ac4eb17b123a8509d610021e092a7291e54510a281724da87a0410a24aa50fe885c44a76a0a950bb282ce4b76a0d8904258312c3de60df304c5878ac18121e2104bc56ed61ae231c906048f5249e6153b5b6da820541ae20c55374483022db6b1e0906c48212c3de617ab062a8305455921eed0f0e526d63c120d1104388282413160d8b05c587bcc1be617f304258252c11161fd1052899d42d56b08010f0485c74ad2a1fd5061a828d4126e0b37040f8257c2ebe1edf0b8085f7c145e0b7306308e47c3d6a4f550f7982a2c10960b4b0665858ac1ab64b3506c490cd414be1f0d139052cd62f620c6d0504936441499433586c982e4c1852081505289a0d42fe6088b04358586c9e4a1fd1062a948c43c3a0b3904b285d942e5217ad04bc85de449020daf0fa9825c416321f83047785accf42a66d50f6182c9c2e4e09db05ed87c1c3f4e09670f6285f4c1b0a0ab2b41ac7c741b260b9305c58272c2cb60a0906049e32413620c7104b882dc41b5e08ef306a82c6419b244d50bb287d4c2d6666d51ca5878742f5a084d0f8985d8c71ca17c504ed8221c190e0b270f3382f6c3fb60dc7043385d9c2fa636a9187387b0acdab))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173f164482bbc2f5e5ee33c82820fabdc71f0d3a115bb8e630a72e3063e8b224cdc73f571cab8dd5c11260c93065197622e5c777a30b9f9098c2f5e4fa30f0482424192a0c8d30fc9f404f84a7531059385c9c13b60bdb0ffc835ec15f61ffb06038271c3f4e0d0706138259c510a281705a6970b492c616f305f987bcc2fe6098b0525830241b120c2905b882d2415de0ce529e88304c72494963840083004e2461fd90f908fc444c2a0b4106e087a0494c61e2f2efc94ed410b21e6516545298e3e3a1f9916a29a9043db942638f0493e8c3ff2096527e196e24510a0c7105048262c1b161ef306f98212c16960d5b04a593f441b126fa38b88989d29f474ce5041f5de8e16267ba3041f87c34f9f17ba38f0482dd4191a7d013e1282c9c2e4e1f2704538276c17b61fdb041d82bec3ff60c0704e387e9c1a0e16470b638309c2d4e1e3b06c39188c18721ff93a5185bcc17e61ef30bf98262c14960a09060491e542f621e2f06c485d0ca8f20b7105775d28e2f1a4f230bd78dc9418e209a304b296e243e260a0935c88262c1a8a1ef30695834129e470c010f8e9c48c3fb21f21273c898541b8275230f6e82a0c117a7dd136e88da34170a659d0b825d48e192a1f1d04ae821642e0a0b85042282b941ac57123840087c7414320c190f6e8fc443c860c211b2287a04936a1e2ea311c3004910a0d8335e483644138209e1059093c228447170d1d089d08c7aca1ff926d25d08e1b2a0d251a628b2248b0978238bfc9b922b04767c30f6c5a08e2e3a1fdd332091ee415b16023868697f0a80471e0f0f468283abf870a8d064695f0a9f8734c521dc91c92af876879227c59f0e2e3a0c9331dc8224ab78708010b8e85f543faa0835051a85974162e0b3706078207c3cbe095f0baf87d7c3dbe09df048085c042d3a0b9d27615870e686a2c00a0e1c7a0c42721ec2af61c32543d4a6844a761c325417e24bfd0bef82bccb6862e4906ad8236c3de60a0b04c58592c18124cc306868e84299871e09064a8217c2bfa4b3506c4828a416e208ef049687c94182649c93cd287a4c1b4e6cfd04ed8297cce8709c70b1387e9cb7495b4386c989f0410be61830afe85e4c3fa64b3532c18297c192a086d0bb29090c3d6a092d37d2832d4116a7e650b0283014169e0a2f208182944102a4903062a87bcc10d60a6b042585fcc14160b8b048d9e3243c3942438f0483254b47a0d8904258312c2c961ef306f98282c131617ab05758306c1b5608db05049e1e418aa0c4d0f0e8ac3c13620c710477837943e46176d2e86836bcb96209db048382c9cfa0217550b0282914e7020b4eb2c1c29b43e1a0b1d120290ee418360a0912f283022c3071e09064a87ffc10be15fd259a95be414be548d3d018795419aa1605060282d3c145e6b032d1e97cc41b12084b062587bcc1be6098b0b658226c17d60c093c3c879f43e9a0971047787b642ec60b190be28e394110e09db05ed8369c10ce7c02b581c30043d6a092d37d2832d473a217210f909040c14a2081518e49240c3de64f3105b89a69411dd49038b8585eac7a965ac50fe85040e3c121fff06c4960f4109617190f798226c3cfa2224bd01d7584fa020b2704ed8271c2c4e1fa72101c24b4b7497c038f04832541b260b932d1e97cc41b12084b06258592c3de60df305058262c17d608db05049e1e43e9a1f530638823bc2ec616b306d787c94986217d2a5fec2c4c16e643fca9fec238c3ea563fd8b168b8a287fb4b353c9e99af41852085f2a3e87ad4151a59fd2d069c7f2b3fb0c7d05fe8e47c169d71fd8f0482424192a4b4937a482d24cefa74fd0b1482dc4d9fa2f8905a7991f43cca0ce5062a836bc5bb2086b04d185fcc8b916cfd8f869c9e4146174fd86048262c3de6084b05a58356c18120d8b05c590ee41be617f3272885bac2c360c4d0f0e8328c6389677d8f048364c3ffe0a290494834a414a20c0934468262c1b160b8b0bc587e2c87721ef306f985fcc10160a0b0f8687b4419960bcb06cd8356c11960c2b04cd821ac1b96095b041c8290c3ea60883062a8e6ac3cca0ce304778366488fa0c930f6c8268c17d216b8aa3ec59445d3d647db11e8297a88fb1e09064a8364c3ffe17910514824a41a520a5106049a234145e098b06c582e2c877217430f0a87bcc1be617f30f868366c1ab616eb0b0d8297c14861f530f0e8e6ac2d6617ad0b898793413620c7106d7957b42c721e911fd2975e48af209db160082c9c429166bd8f0483624b07a084b06258592c3de60df3050585c2c131617ab060d8226c18b60b0b040d8236c18126f3d063e9d234a07a085f054683154b41a1e65339e5bcf61b260c9304498328c5471673d8fff9d234da7a0c7d042f825f4151a608d06a8828c43e1a553d052f5b4f61926089306719fe22aa7b608d06a8988f410bd793d8f04968f41b12084b062587bcc1be60aeb060d82faccc7a3fc915648238c3e99663d86268787419465f30ad1ec5dc463be08ed04c58fe841199623d8f048364c169a43dd281e960f4142a1629059483024d11a26c8ac1ec78241b12084b14598312aa07b1e090bf287f941b122ac904258312c2c961ef306f98282c13160aeb060d8206c11b60c093fc48313287bb1e090f5a92d24de924f5d06c49823410960c4b051787bcc1be617430b858262c2d9617ab062d85a2c3fa20a090604831542de209b10638891a42c8a16390b9c836bc19c60ad90f8982c643e4658dd3e808b0049c920a6731d8830e2b1bb0c95059385c9c13b60bdb06038b1dc1a0e17050b2a87e129ebb090906c9830a416925e9d3e8082c9c2e4e08a704ed82f6c107609c70b1387e9c1ace17bb04b38361cf8ba098b05c590ee43de617f3042582d2c1ab6088b04358586c3fa20c550f0882594a462176506d793cc43c3a1f5305b885eb42d6649ed04775f17612120c950f8e82e4c14120c0904d8831c416e20daf047782c94cb3a699d0f0885b243fa20bd50b858222c3c2a0d150f7985fcc145e17d30b158272c2cb660d50f4182acc1632) (ReplayFast.packedGroup 6 0x605904975c32e18021fff0aff85b7c3cde16bf3ea5956947c0a574b8f5a99694bc520cb5045a8369c73a209db0b9085d1c171a66d2bea5c31f413b216e90b8e9d52e4d6e71510f2e5952e116a4432a2a5c300412121fff05208590410220c110b088215c14ae0d57044b87f9c2bfa0c95216995be41a1a0a9717eb9b004180a0be73125cda7cf82a09dd1f029fccc88654c4b8be69912c125a0896b225d212c3c4a31852e99824b42f5d484bafc5824b43ffe093f059f93e2aff17288537c557e2e125a1e3eb7c5dd82cba154f8bba0594e2c18fa15fd0f128927c81226b8bb5099982c5fae369ea9c5d702c1a1a1f0d0b8687894630a2fd73e858da7c1002171d06c98a05c510a760b3e0a9742c113a16e92e169dbe43e3217192c1e87a0418520815052885bcc13e60bf3104c87bcc1be617f30f3285d942e16098b042d85b6c1496175b0fa98c7243fa209e30f0e878442f6617ad0fc19dc2ccb66092d041f5dc2e12120c950fd38599c13b60a3b05dd82c9c1b7617c305a487b5488397d0b84969982aba1708010f049d10490821e8104c58362c11e21ef306f98212c16960d5b04a59be8c1b124fd1047687e449e61760b857494634d629660b864a901ccaf257a0badd99d6cab4170d930fb687d4c85620d5b042887bcc2e161fd0ae05d59e4698a43b931225d02e125a160eaa05c7c1c110e09db05ed82c9c10ce7b88a405d3394117d700b85c987fb43dea09f5045982db2bfe7179529795bfce7c0a5e28a7f9c31b43c3977f3860082e4c3db60d470fd3835042fa60db536185cfce3e3a1edd3de88271c6f421ec2aef9c32543ffe098f05798313aabe71e9504ca8b92457d20d5b05ad85d6c3eb63f1f0f79837cc2fe6080b041585aac1656171b0fe582414de423adf112b820e4cc8172f38f4698982a5e71e9504ca925ca85e71e9504ca9f292b9e774f3054a8205489e574f3ab3982d94dee564f385469ecca89e708010f0497dcc2d961ecb0f79837cc10960c2b3e2483622bee772731b4f5bdcecee61ef30b6590dcc6d3d67738400878241096162b06c4829443fa20d11059c8eda286e708010b8e820aca56608990f8c8336444ae1e8106ee8344459161fd0a4b9cb92457d2209906ad82d6c76be1ef306f9820ac3c567fb2ab39c315457d220990bd58da7c3de6162b29d95c9ce10021e090b8e941cc3d0208510f8c87f4415b217110b74824e41b122257062582af41be63a96a839c2ba41a227ac8a039c30143c5d7fb3840085c74b56608990f8c8336444ae1e8106ee9de02b7670af10b945aece100274313850891daa7670801062a96accb8527ae10f8c829e4eb671e81068887f42cb67080106c982e4c3fa20d11059c87a0413e60bf306f985fcc3c56175b0bbc87d4c3f0616b30be98218c83855ab384009835415b20851139454aceb9660ad9042885ba492055cb3840085c742d9617ab1b4f82b6418aa16e9057482d9444ae1e81055e8aa5ac16709c70fd38f1fafe6720052f1457cce1a1a5678b799cf0149e673e393b99c7c743efa1efd0f6e51cce2bfa160ebd99ca3fc58515b33844685afad66734352f5852cce151a0c5eb999cb114145553338fff974cc15be7d33861696f0aba67171d06c9958cc184616230f1182a74f2670c2d0638828241b160df30f95879ac2dd61e850f26859343dd21fad0b9a558ced1a65fd2b319c20043c120d5b0bad8236c3de617f3050585c2c17e6164b05188d3242c626d9306c4550ce3de6176ab219cf1143d2544338f8e8271c2c4e5058b419c300415760d47046382834139a08a106f857f4e185a6fd390d2888fc2e3a096506748a694b71273d304ec92b4c44ad73d38f049f2e4b87217e506c482ec4fda60ad90b6587b2c13960dcb0f79837cc2fe6080b069587cac10d6178b12fc5fb4e3c8a174506428bbe43fe176d3868690b4aada70c2d356959b4e3e3a08c704e38b3041b996ad38638946a295a70bdd22e49a08c2fe617caa169cf5949b497cd386009da4c12116cd386ad85d6c11b61ef30bf98282c13160bf32b645a34e145a7d52a469df7243fe170d3a1b28272aa1a708010f048db141b12091d0fc88d06418357753864a8598c154a0992a3a9c7d9415917b53981f8e9dab6a71f1305ee8224a96a71f0d2d7c5cd4e2dce7984a9a9c3184baa563539bdc9994a86a7595305a75f54ea1a26912aea9c20043c120b310b3b82ddc141208053c295e54e6a720974aca9c245c126e2fd9063082014b785615385cb82edc2d9e16ff05169194a9ca70c1704a783184c8a56653840297b928ca70c6135295e94e3ffe0d250eff5a94e100a5364a529c7c7411fa09fd0f6e5894e1b260b1d183083472b8a70afd0b618330c15860b7d1ed35914e129e080539885e14e1316178b0fc588bd43de6080b05058346c1b96095b30509608a9f270a2d29b25de4e3ffe093eabc9c317c116e0b3f051f9a64c107e759304b9835cc3d2a09952e1487c34ef716d938fc882c443d017593861687c34698a43b9393c8fee2b327224529b25a64e192a0c8d3f49879cc15e64e930b9f5fa4ea5260b1305b993a4e448a6e48bb49c78441b2209910fe882d241a820c29061083542e527082d1c8f54a4e192a173f0b1c9ac4ca92616552c89831f4f6315493864a9bc4cfa020b2704ed82bec3ff61fa72eec87c94154a0aef308985ebade270c7d221487b646d3e0dc705e382c64ea261e2eb589d744cb226442905e387f6c18ce5dd8be89c7f3498f15d13864a82a94d7b217aeba89c2f6c3fb608070f7d830e4b9d15913a4899f402d22760a125095244e164e09db0fd397762c2270c3906748ffa4edf21e2f058c973a2ec270c95055287c942f5e0aef10d292f62d427170d280c5284e2e3a0d931b929434411260c930f5182a8c3cba0bbd0fb18a8943ea54413846c96f24192a55e3041285a942e4a08a50b9f82bbc2f5e0b731b9293ac4afc7171d04d1831c43e260a090b7187b8c13160d8b1cab87bcc1be617dd0bb585bac4a2a1e4caaf1d088cddc617950692830942c4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8d0fff830b494f25b32ac83cbe24d20f1edb0bed8276c3fb60da706338f1fafc0f0c950fff9f01c189e1fdf0bbf85d5c2f9e1dff0fcf87bfc2eee17ff2903c5814c40f59852103dffec58017c07864a87ffc73d267fb0aff8295c14ee098f0b4f85b7c14fe08ff3803c273c2d4a6007a7fd97ac4fff70c670fed85f6c5f114ffb849695b6aeff7288524da9742acff70c01064a87c7415e676fb06b482da43fee1f0f0b4787e3c16ba08f70b0285a943fb21f7b047d833ec17b61fdb041d8349c3e4e17a70fe19f09417261783059997deaedf70c01064a87c74def616350f1a8307c16be0cdf05ef85d3c2c0a16a52e7dc24b4c9f56cfb848493814179209c90f7a593ee172609750bc387e1c108e09db0fed820ec3f4e1f270bd3899fabef7092d04c95bdee3e3a0b9325bd8240c1a060857043b87b3c5dbe1ec2a5bdc32543e3a0b9322bd8248c1a460d5706bb82f3c2d4a62891b6f8369a8af70c0104848325417e25e3b041285e542c4a0c252c9d99eecb57608110b08835243f1209e70ff38205c2c0a747b3e80918042e4e172d05ed8591c2d8e167538055d1ee152e5fbb04ed8271c3f4e37610f9387f6c174e60b30be687c3496a66544afddc369c74ee1f0d393c85f34690167bb860082424192a0cb1055885ac43c921ed7041b85f5c2c0a0c2d20dd82adc3f5a79bb102c9c3241bad79bb864a82e4c164e172704ed82f6c3e0e46baa0ddc325417267d012a0582c9c2e4e09db05ed91aee3f4e0d0736a256aee192a4d3b0b02878141a9e1e4f1ffc830b491767b64b65dc3004164e172704ed82f6c3db60c2706a08b20c117948bbbd9d87b6c1bb617db061d8276c17b61fdb051d85e1c3c4e0c670fe39080af6770c010f8e824b47c0a1eb532d2822d4196a1edd36d5825641a814d3b86169e4ec1a9e47613db2514ee5e662f16bc9dc24b48bb5593b864a8365c1b6e0acf0b02830b490165f8517c4578ee192a5a3b06cb836dc159e16050b529e8ee125a59daad1dc2424192a743b0f2487b5c2c0a16a506168c614adf24761055b5d0ee18020c9533ad99b6c185a69db21ed833542c0a1e0506028293c85a67b65140b8a214936a5d0b296d8593c125a1eb532d292f6e116a0cb529eddb6ac3e4239d0a1edc24b48bb616d13db297584fa020b2704ed99d0a8bb70c950b529676e51fe2f88b4edc300412120c950408830442c2209e70b0285a94125a56f92e0055b6e4d422f88b36dc32543c2e0d4f0b0285a942da272db9b6f98f22a5b708010f0482594d9a60c712dc4921a41412098b06c587bcc1be6084b05a58252c3cd64fd1240283624aff20da32e16989d411820b0d0b9a59d6e12e60d730f4a82654b8523185050e98002a6b70909064a82e4c3ffe08d905f891e6c18ca0a650f0b878dc3fee0c1f064f85a7c173e1f9f057987894ada6161f04d7857f4154a0a8d06168c6142da20801060090b4cadf2170d048f8a05c510a760b3fc5970b4125a696b0f5a825d4196a39d1061087c842e421e81188085bcc3de6098b060482dc43ede0c13321987b128f370c950fff94c6c3ce609d52ef99926c2bfe0a57053b85b7c14fe08ff0eff87894bd62093f0fd38219c18ce09db05ed87f6c2f0e0cc70bed87d1c178e7733234d83434185a42d2a34dc30043e3a1fff2a4d85afc998a0b8d049687ad412ea0cb5045a835047eb21edcaa4dc30b4adf1649b864a82e4c15e61f73067987f7c2efe17570f7f85ddc2ffe1e250be987e9c2e7e09db2e2985e1c151a0c2d32f292c6e169a4cc53bd654c6e3ffe6eeb062787f7c2efe17570eff87bfc2eee17ff0f1285cfcf3d67a1b0f4a826545c92175b0bf98927c18fa561b2f99830b4f949561b864a83014bfe60aaebd0dc325490361e55060282abcd0361e8d260d831f4185a6c1b85a695a529837249f1b4f85fcc2d96088b0f7985bccb9e5681b861699792903743eb063e8e2041b8e0bc705ed87f6c100e1efb061c830b4192a2fd71f8f8da7c3db20bef055782c643c2a5ce8a1f5c30b4c0460b4d21698baa4bac21eb504ba87cd4ef5979eb8be682d342c5a318530119fbac18fa5a0d3bd65fbae2e3a20373aa55bbae192a4f6b041283354154a1f2537b597dac125a4aeb8fff95b4c3cde166f0f7b82ebc1ade16af0afe957cc185a60232b7c87ebcbac22fd73e8087ad47e3e0b2704ba8276cca955f6bab6985ebaded756d3063753dae12120b930fff991ac135a0dad05d68365c1b6e1f0f05af821fc14fe0d7f0b2487894ada60a3f0637857f4125a0c2d18c29f9aad2d7178704238276c107609c70bd3978a2fcd70c010b6890b4cadf20d0d045f87ad498d609db0bc38369c12ea5e29065a8371c73a20bdb059082d1c14194c6b84639a0cc18263268b235c30043ffe7dab0f208250410ee0a7706bb87894ada608b70beb857f4185a318517eb824b4192a42d32b7c83434156e47612b65830146d3e0dd6bed5d312c185a59aab6d5c7c747c0a5e290f6e8369c10261e43111c566ae3c4a31850f8e82e4c3ffe6fd322a5982ac11ba0cdd04818340c160608ff0b37878fc2bfa76d30f6182c9c2e4e1f2704ed82f6c3fb61edb06a38591c2d8e0ba73ba98264c180256f9055f8b98c3d6a2cd8b055c200418020c950f8e87ffc2da242d32b7c834342e1a2fd73b1582da43ed2098f0fc782e041082160f0487857f4502e28853b059fe2cb85a290d2d6487f6c954a1e810f938319cf7120c05057b9d3cc152a53b4bb15c7ffca456093f059f8317cd71617af3305831f4c495522b860087c74172670cb0afe93f2c15ba0923069182c8c2d260da70bd38276c10761edb04638211c3d6a0dcd04ba85c84df914fcb860087c74fb9616350f1a82ebc12ea178704238276c10761fa70bd38df62fb970c950f8e92b2c3f5e760b396587a4c1326476132d28204c182617e30b9e830142d5e73f30fe785c643f062c57056c55b2e7c0a65a52f14822d41b4e09db221952b2edfe672cb864a8369c174e17a704ed87f6c107609c70b1387e9c3e4e0847181283014b74a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7146bf5bd6adc1a621f67066b858dc166e09b70fdb825dce28d5ab7840087824780a4e530f50902dcaa6e0be10bf087f841a02170906f3858c43c4a170b0f7982a2c2c5624810b78830b45ed140b7840087824166217310f988275c3c4a55650ff88f81413160b8b348387bcc2fe60aab04458e3a474ee1fd7065b87a34f67555378f0485c741b26783705ba9a75cbb920cad05568343c3cbe0bbf0b3f834bc3e061e251d3b85c2c11160c8b0f7985fcc1016162b068d8272c493e1e1b0f2e8247455b209bd055e87a541a720d78bc1bddf5c1a1e1e5f0697830b4de220c1b0f0d87bcc101616f306459e0a2efaf171d0f1293594b7ae0d8f36ab56f5e1002171d2aeb87f54106a0a3521ebc7b7c120217010b4e82e74185a4ec2aaebd3dac3d7e7ba50f46830b4934969d7840085c743ffe1e2527ab96b5c95ae0c5d054e83674115e7ba51d3b8222c2fe628a8ad6bc5c743f3a76a4a56bc20042e3a1fff27b587f54186a169d05ce828bc74ee08910f858222c7b320df30bf98fea41ad609cb054d970a411ea1e7d0f9c827629eaf70d319dc5dd5ecaae0ce70b7387d5c19ae1df706878223c1b1e3c050f129355c4b720c6136abc30b4bf214d5786869295c3e1a1e0eb2abd455c122e09370bf7878943d4208053e995455e192a4717041287c943d4a0aa52b2b87a84aac956578f509394c8b2e7c570f9f87a3494af0c010f5a9e54c2f8208b53f325f15e10021e0937cb82f842fc20d010b8485f9c185a08050fe885c2c11161ef30bf982a2c17160c711a285be5e2e3a0d93061698e5c18461e230f29825bc18e26b91040282654a66563978b8e9d65c193a099d05379425c3ddd7597840292baaab2f1e9504ca9f2e28b2f171d06c982dd4fd2e0c230b118788c153a793304b75fa5eb52e086f0616831c414120b8b0bf98586c770a6f10ad4bc20043c12749705f085f9c18e20c2d050482e2c100a1f0d1a105d25ec92e0a6f3c0b5925e2e3a1fad3b8b83274133a1eef06169425e5fae0c7105048262c3de616f30402894faee2f1f0d06168c614cbf14717bce39345c1bc208e70b0b8265c3f2e0957054b87a843e1a1e253fe35345e10021e09248b82cc42e620cb70f128318491a5491786c99285c3ca6095306a98595c3d7e1e250402831843e1a0a8d061687eb4510a42f3058e5285eb82e1f3f1dc283184ce420c2d37885705e3c4a7fe70fb3858dc3f6e0ab706309e05e3e1a5016ac0bc276c17b60b2704338c092a02f0c2d144287eb49f8d7fe78b8e8364c9ca65de706018580c197e0805063087c34151a65a5069a830b446421e9504ca92402bbcf0c010f8e8201418c256e7064b909a41a1a28ff0f5a996942f820d410f90830b4630a5d330fd79e8041a7a6daaab73c20043c121f0d241382f842fc208310b858322c3de6080b06ad8786c5c921fad061682c72a9cf0c952d339639c2c0a50e6ac73c5b5c1b9e0b4f066792e9aa1cf0c950b529e71ccace5767047382c5c132e5ba6abb3ded9cc0ce0d3124e35ed9e1002171d0fea828d4166e0a5f37e387c34185a0daf0fd6831c4149a3d8110ec5959e2e3a0d9306118588c3c46095704bb87afcdf8e096f0b1287eb4185a0c710b268259413d616850505832aab4cf0801064a85c7414d21e690b738335c3eee16a50b029e71cdf8e1e0f0b7b8589418e235d90ffc8224412ca7333065c5819e3c120c953b5392e9c2d4a16053ce396e9ca74e168905cb9829ab74f16170fcb9829a974f094f0b679829aa74f79a73053858dc3c3e6fc70f5785894185a0c710f509f724141179a78b8e8364c18061603065f87c343f5a08911f3b833d4607e241904b55da9e3c120c9506c9832b4155a169704cb826dc199e16a50b029bf1cf38e086f1dc2830b418e216250b0e8306c2c361ef30bf985bcc1716303f05045829e824e082506ca9249cd64e0c250b128205c3fce0c131f028dffc3d256b27bc938300412120c250b129e61419620ab10b5885f5c106e79bb1f028f164bc5179279ffc8f8146ffe5e28a493c3254140a16050f7398f1a824f5827040087824192a0de105f085f843ece1ee70b5285814df8e45db0bf3834343d1a0c2d064b825943ff21fad06188322cb852080b0f4a8c262b04f602735e35a09e3e1a4827861696be4607e7fc6b013c7c343d427fc7bbe3830b449096fc79f029641a9f8f3185058e5df1e12e60d730f4a826543f2a5c293bdc5af1e192a43c704fc82814c78f1ea1218350f1e192a75c72ce387b5c8b8e0ab6bae3c325413ce0a9722e3c5a94f38f1e8d23b05671ee38e08cf24e3c2a348bb571c78f4697b0c3ff21ea12f1d5fb1e3e3a0b93040985f8c557176c7859f98d1c18fa1dfd221482f1c3fb60c67050f834fc147e1f370f8b858fc3ff21f4f0616830fc918e0825042f8283c18c27612a463c217c2c3e08b7044b8283ce68e5b4731438cf64ce8e17952eec59d1ee30a0a313c2292d1ab68f170d0f5092d1e3c4a5792b9a3c3254140a7146b1a3c3254a28e09f905028581410be0a0f0b1f8287c187e1f170f9b834fc3e9e71478f5094d6aa28f68470be6828fc10be161f045b8225c141e163f050f830fc3e2e1f37069f87a84c48e74470fa75891ed88e1f0d041f9e11c88256c47b1439c814c88d7447bcc387894e70d64478ffc959e4e08978478646989846f096847861f9f61c185a0d3f042f8587c116e0897051f8283c2c7e0a1f0f8b87cdcc70e1f4f0f1283184e70f08050b8695e4ac70f1ea12b149104afb0f0d3f05f8830b4147e08970f9b9ba1c3e2e79878b1f9461c10be161f050f9f21aa30f0a1f31438217c3e9e0a0f1e745ba1e116e1f370b1f87c5c143e62870b0f9ca1c10be0a0f181f5ca1e10be0a0f220958a1e17e6409128825f21ee40a08010fa78225c141e0805304387a54132a1795172488264b8525b072bc95821ea20a71850518858c4ee0e4325041f5dc1e3f5a34c9058882c74fe6250d2ad83c28c411b60c51050587a042c967890a183df81c1a1a5506ae83c7ffc73d217cf05fe877faaa0f) (ReplayFast.packedGroup 6 0x529f96148e5bcc3866260be4fc2ea4145a1f0d0ffc87a84a6c9549f8fff83494184a16250f129087ca43e409f0b879b3bc18fd409fbb8f82ddc17fe0b570bef983baee3f1fff358f827fc18ae0c77056f983bad63f0c01064a87c7417266acf06b482da43ed21ff70f8785a3c3f1e15f70f7b823dc2c0a1dfd0fec85dec3ef609db05ed87c1c3f4e0d07330f85f4c1a2a4128b30fc325415ca72b0bd0fdab3c3f3d5a1f85899e94ad43f6acf05bb5287e67b2604eb90fd69bcc51d521f8fff92bbac43f6acf0bef5087e3ffe0c690f479ab3c109d4c1f8673834943d4256f8b20fd01043c11441f86c98324c11260ca329fe5207e19e21ee305625407effde0ae7046b90dbaffdf1fff3bf78315c18ee436ebbf7d1fbc1bc208e721b751fbe192a7eef0b02967bca7de1e5721b754fbe87de1f6721b750fbebbde179721b7577be9bde0d1721b7537beabde1e9721b7557be8bde0a1721b7517beb5de1f1721b7567be1a620a37069b87adc2f6e1e7736b787cdafddf76ef21b785b5c124a5352bb77c20043c120be10bf096ebc3dcd5aef864a85814dadd4aef8bfb82a7cd59e179eb177c30043ffe0a4135378295ad9df6acf05bf533bed59e0bfeba77dab3c2dfd54ef86d4983bac9df6acf0bbf513be192a6acf0b0285f3ad1df1dff2877824b4ef2550efbe979d8bac1df1f0d061692a3afedf0c01064a87c743ffe0d6905b487fdc2d1e098f0fc782d74189e5df3047b85a94d35d436f8516959bafadf098b2ab78362adadf0bfd26b7c2a34ee49756f9a128364aaadf1ef306f985dac2dd628c90b265a5be1b260a4b0b2585fcc1416446f3fa499ebc11b63824a737c7f1c7101766fada985c72acdf1ea105d4933928cdf24713eb25e9bed59e1efead37d2d4c67b16a6fb56785d5a94df33d933925c9bed59e17fea937c7cb4d6666e2f3b175f1bef0de5c6f8f4a826542f2a1f95104c8f3a4af51446f8b8d9debaf0df0bf52b2782494da91486f8b8e8364c15c608e317b7501be3ffe4faf049f57ebe3ffe6baf062b53ebed59e173ebbd7c596cc1420892b3d7c5c742e366a753fa456ebe124a4baeb5d7dab3c16ad4baf8402830c42e16088b064587bcc2fe6080b068d8356c2cb67f490f0d98284b35f625304495a6bef15e0da906168583c2bfa092d319782e4c2ef61f7b047d833ec13b60bdb0fed820ec3f4e16a70f9385e9c132637d90f7b82d8c16661fc3068698a1ce40a303f38175e2bed15e0ba935675a2be18021f1d0634835a416d20ae7046b85fdc181e170f054785e3c17524733064a9f414c65e09f90b0296a3c11ed632f8fec90cbeac9e08f6be97c7ffcd59e0c57063b87a3c15be16df2c97514be100a0c612b19564bebc5e1fff3097824fae25f1f35044698ff2c25f1fff0ffc96a3c9c5d5e2fab278e7a2dc5f4f3317ef538be79f209cebb17deb3c185a742eb317cc0fc13a20bd10b79827cc17e61ef306f985fcc3c960c1b0ba58292c2eb6570eba17c32543ffe602f041285a94154a09cf3f47879bae05f0c710b1282822c05f1fff0f509373c18fa093f1cf48fba4ee661e750f1287f1c630a288517eb828ec187631292ef4820143e1a5d3329155373e3ffe79cf04e787ffcadb6093ebce7c7ffc11b21e2518c2824fc2da21fff040298a3cba6678e50b5f879bc1a1a3e052ba583002f59f1fff3799824fad59f0c01064a87c7415e67b4f0bea858d43c6a0d17069b8203c3fde0c1f06af82d7c11be0cdf06ef82f7cbe9e09f90b0296a3c2e9d5f4fa59983254ac9e174f0efe85a94b9f60c5ebda7c7c741726664f04018240c1a061797042b85edc10ee0c8f0f8f87d7c2f7e0aff2ca7857f43c7d594f864a9853c13f216052d4787b3ac29f09c305938276c3db61e3f17c487b3cac9f08052d475993eed8e15fd2dc7822b43d2e0d970f5b836dc161e0d1f04af87efc12fe0d7f20279113c151a484ea227c325413f216052d4782b3a909f1ea13d1d82b3cc09f080526475013e192a08250b5287c94154a0acf0b77831bc100a0c61300756e3e3e3a0b9336878208c12460d230f2b8355c3cee0d7705c78267c13be1e7f067f830b4192a4e8f041285a94154a0bcf06b79fa3e100a0c6138e4974ca9d1f0a9306d38276c3db61ff9354796a3e18c24c8eb547cbe24179d4a8fb93c96be4f6a5528f920c8c0fac51f1f0d33199b3f4e4f22e493a475323e2c72535aba47ddc1c2c61548f8400830e44eee3b290f408ba6c51ee5ce90b975423e192a0d83047287ee452326e113e6953c3e2fa20dd12b87c78241b262e4921878787411da1f6d06c487d4c2f624752a187c782418da336527285b43e17260b4d04969bfdc134a0a170f0b828dc3c6e0bf7040f82c7c113e0d9f0b6987a84192a6a0f0f5287fe4f41e535b21835e83e192a0a0532795a83e192a5c0f06a785a942c0a72db04c69676ab81f1e25040283254a6b60a052c079003c131a4f20ac07c32543e4a0aa50fb7826bcc01f55972b195003e612a38953c0b8247adfef0c01064a9539c11b2775704fc83354140a0c050f02916dc1a1a1ea133d29a7dc1a6208e71e0287c34196e1e250f5a9969497b65564b4fbc2fc4bf6e6ef7347b82c5c132e1f9704ab93daaddef08010f0485c7414d216690f348343c111e1e9d0bce833dc2e1a1e2519dc8f52c3d961ef306f98212c2c560d9b04a598d24df462a76b47bc200418021f0d2ebb826dc3cbe1f3f0616878943d6a65a5069a832d4116a39d1061087c84db563dd904379ac5418e260810f40575de1002171d0f129a5dc3faa0835051a82cdc2ebe43d6b4bbd56dc1802171d06c99a9dc9ed60c030f01832fc185a1eb532d29e4c4196a08b529ed829bad4ef0801060085c741b260c230b1182a743d7e0c2d0f5a996941a6a0cb5045a8e744fb220c210f9087a04db5616f31b4c87bcc7a955fb784008782417c217e10ff0834042e120de70fe8878942e16088b0f7985fcc185a0a8b0b1582e2c181224810b78556de3f6e097729ad516defd6e0de1047385b9c2c2e0b1704cb87e5c12ae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7824d2a0c34942f1a1ea17a8083255e4820897045baa904b77eea4125a48de1488260d550fb98b0043f4e086705338276c17b6083b05938201c13f6fa410f218be541b060c390ffc9bbfc3c5e1f99067c7e906f7a22eb90f17a690617f26efef520c31f4cdc5aa418fa782fd4100a5792f920c30041212ad016a2082044182216115e20b180413cdbc418f8e82ff490fe77ff5a2087b74150608b533ff6d1063c866f24ea20c30041212171d0f8ebb604196216b14ec08236417fa66e31bab921fd370217630b5e85c4cf3fe09dd0fee87b743c8609b54fc0b6a042fad9f81864a82e4c114aa401059385c9c13b60bdb0b138341c2d4e087d06ec82114170a1f3306b166e06192a1f1d0f899d9bc3e4609a33cff85f5c197a08a50f6e82a0c143208b5045e94ac410899d81e30087b5bdb032f893371831f418021f1d05fa921fc9ffe375714429de7d5d021f133b3787c8c134679ff0b27832f43dba0a83045a937fc3ff26eff052785d0c5d720b27365d8276c3e420b2112606ba062e3a1f1d0bb185af42e2679ff04ee87f742fba1edd0f21826d5c502da81b817831c4afc6098b06c587bcc1be60d2b0f95834143d09e2818b27adc05f9021ff94a407f2061b26744138ff921043ea60d8b0436837cc3c3a16eb0ba6831332903f7010f27a1205e102b200c240c5bcc17e61ff30f7985fcc10160aeb0bad833acdd3df0818f0487dc41812098b05c5920143de617f3068485f943f22084b05a58356c10d6523127987dc074e02ab00db80c338c3c9ea7010ffcaac034e030c9506c1823945f2a0b271eb68276c2c4e5cecd580c3254ddfe0a4f0f0a91ffb66031e0906c993f4417664ff306c470c063e3a1edd3de8822d49bfe453b17998fd9b5a030c3b3dcf828ec9cddf501848482e4c3d5a09ad05d68365c1b6e0c49051fa64058c020acecc80c7c745f12b00106ed830ec116a0bdb051d82d1c3f8e8800d080c316ca51e6688c080c5c74cdc6303f0b7982fcc181645490f7985fcc14160c5b0bad87c6c8bfde60184028cf64e525c601aa069a5bd3801fa018b8e9e7fc3cba0d1b0b8d87bcc2fe60c5b0bad9107b64030801181f87a0472ae08710b5182824fb22098b2a198a32338033ce91bab88c1413161ef3068d8356cc142756f1fab8e55b48030c9506e185f0c11aa2c010fd38276c120e0aa717a287e1310031edd04da9d97b60032f890570833843db609db049d8291c2dea1ef506c182e429fff080537245dffe1a8e581705a359ffec91209f4a3ffc596410fa2c772c0b8789a97ff080519d494d84fd4228390bd55f7fed59e1776aeffc7c742dba726ea6ffc360c60f975ff864a82f3c2e4a0deea2ffdd5bc3cb979ff8b8e87ffc3cba2df904be5c7fe1ab608db0f798282c1316164b3e895bbfeeff64274a77fdc9fc2fe61eeb0bf582a6c2cb662ff06498224c2d460ca3243758bfe2e3a1fff3abf9bdfc12fa0ae3055e87c4c194650ff0fb6823b4be6224690b889682aa1ff1e1d060d87bccaf120c151cd55bdfe2e3a0d933b3785a8c2fba0ddd0471831342e9a1e1d060d8286c3de60df306ad8336c3ea6176506995d5fe10020d93040e821b4acfe766f047187d4c55920d5b05ad8205414a21ef306f985c2c2e967a0aab3fc5c743ffe097d243787af43e261f8d0fa65c9fe10021e0904458292c1a961f4b0b0d85d6cd766081d0636836249fa20a513d055a1fef8de08f6a43fc271c178e09db0fed82c9c18ce2c013e805befe983e501ea7dfc364c3e26094d04718de028f7f1e8d294f5eefea03e0cb6addfc7a84cb7d6bbf8fff834c4146e1eb70bdb831dc3cee4dbf05fe87cda9b7f439f0f9b5d6fe2ef62b593e12596fe192a0d930fff93afc1046095306a98595c12ae0977057f827fc2c0a655ea75fc7ffce67e0c7d0bec828b4957e0a9f05fe8287a957f1fff3a5f857fc14ae0a77047f9de4c5f12300125295d2fe17fa0897040087824f67e0be10bf087a24172e08310b858222c19161ef30bf98202c1ab6165b0f0d83494bd3d7b3f845b82cfc187e555f32af5ccfe192a1fff30ef9e77cf47e653f0b1b82a7c133e1605291f594fee27e0cd7059b826dc3f6e495f055b5c4fe145a6c792f1f988fc19fe4e3eaf1fc32542c0a7ddea71fc7ffc171e1e7f0aff9dfbc137d7a3f84d282fdc103e0b1f044f9a57aa47f0a2d311fdd0fc182e1df70b8f8787cf0be7678ba1fc20043c126c79381f87c043d120b97280f8325ae07f55df17c487b6c2fb60c3b04ed87f6c14760b27063387f1cfbbe53df04018323c2f7e77ef055f54f7ecabe08ad19008dd82fbbf1fff0f47831fc3efe7fef0b5f5577e187e1e3f28af9de4af3bf16e70b0b82c5c132e1f9724af82a5ac3bf7edf051695b7afdbf09a5050b82fdc103e0b1f372f55b7e192a1fff3e6f837843ece1e970bcb8315c3cae160523cf87c5af9bf1fff3c6f87a3c153e0adf063f87dfcf4a6779ebc6fc32542c0a535f37af91d7c115a099704db879fc8f3e0c3eb7afc585c2c6e0d1f04cf91e7c143d475fb63c9ad7c2dce4e5eb5afd397c19ae0b8f32af54d7e10ae08773aaf87b6c13b60b27064688092eabf2f890f1f5557e17fa1e3eb2afd457c17ee081f2f2f9e87ad2bf091f24afc28b4a03d715f8f3887e12a2bf565f05878257cc9de5e5f85b99b97e3d424e5f8ffc93e4aecbf1e4306065597ed4be621f05898bf64b4bf1ea11d785a97e185a559f3e2f82dccd59e1ea111c25f17eb0be74ef210f9ab3c80de0bfd21cf953bc1b7d785f84129527ab0bf0b13282f8283c840e7352a82fdbe7c2c7e7c9f05fe90e7c197d6f9f85f892e7ccf3d779fa8829c814fb3d679f8f5096e7a8f3f2f893dcfce614e5e55b9fa6b787fe4b3254b9f85fe97c24cb3e298505e350e7e3d1a7724becfcc0fc460a28853a028ff241639559fb6b7834facb3f0d3f05079104cc50e303eb4cfc3254173228a4b8cfc364c3ffe16b9065c878cc11055e9facd78324add3f769f0f718a322ed3f171d06c99d9bc2d4617dd06718de0418994a9faa469714c8cdd) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x452f2e8360646192a08a55f48d593c2f9dde91864a8d4e5ad2208a50be785cfc100a0c61258d75a4616de406f23cf914bc2f9dc691864a85c741b261fff0589b7d843f3a080306018280c3c060b970fcb87edc151e089f046f87efc3efe7c9f065fbd2442c0a6a5f06869881c2c7df491864a85b3d812209f904ea87954180a172f0b1f87a3410026c1b063e831845fae28851bab926d43db20c930f8caf8843d01c091eef087a851bc22fd714428dd5c2c7e6153568087a34953e170d0402bf78490fe6f493bffadb8418020c950f82ba44411aa1f73160087e9c10ce09db05ed8241c164e0aa70f13b94441a820db50f9082c8586021e435a208947c5f2a090d057a83334f2a5e5118600832d459060dc126ff829145e8a1eb517997a44618027d01059385c9c114e09db05ed820ec3ff60c070b1387e9c1ace08bb06838591c2d8e16a704b38361df8221f130bb1a484534220981164183704148a2f450f5abb38334230c0105c9835041b6a1f21128fb0c0411a63de6c908c325417260ae50be98350cb261fc1186008325417261f235f10b4044dba20ae5067285f4c9c0a0d432c98821cd70220d4105909dfcb70230c010f8e832d4590609c106fa8211415062db90b827404618020c9547f082555bfc20d411641837041489dfe184008308469721e8124da85cbb1fc30c0104848325417260bd549f085c143f0a17850fe0879c41a820b8905e4836d41642314120e18243414e617d2c9f0c325417260d150be987a0ce311fde1ae298f5dd99c1dde1864a82b542daa165505aabd7831bc347bf0b1f7d78617e2163f30a9ab4043d1a3d77254f85c34100a0c6117eb8a2146eaecce13e80921fc164e17273bff8276c17b61fbb0ba38231c2c4e1fa706b38259c171a8ae10f8985d8dadc2b6e1bc98829bbadc30c0105c98daa43d6ad2e123c4bb3842fa61f210b9082c842e663a4306e662b863e4609a30537b4b861802090905c98daa43d6aece105908c10c99127e890be97b38673a23d6d36a67338618fa3881064987b6413b209c706e382f1c1346be21058c823a4c0a209db05ed87f6c14de4aa538188362c2bf608070f7d87bcc1be60d0b06159423ca91ddf618fff82fc551420d0d75b0837843ece0ae7050b8345c3d2e1797062baed84c6a61ee6ddb0c32542c0a62070f8b7ad8612120b935250b18057cc2086505328785c3c6e1ff7060f821242da60d4f0b0fa2584192a171d0f50833845f1266e31bab87b6d5a421f136ad08276c2d7a09af05538e55c114a09dd06b1a058312c30c950f918268c135e08a506708be24597281618f9d8241ce2bdbe61860082424192a1f1d0fffad1841ad20b690fb482b5c3e1e168f04c782e042c1e08f70b0282ff5f8c21f2304d187bdc114a1fd90fbd82f6c11760d07042285e141b921e70fe30c3254d04e81016430b5684121e1ef73adf822943fb1b4618fffa568414ae0a770b6f829fc11fe09cf049f87c343ffe16bf4430b21875a428100c430c7ffd02020c7d69d087c8c2d460ca304d19e7fc3cde0cbd0f8e8364c17261ea117c48a2157c421edb0bed830ec13b61fdb051d8209c18ce1fc70f6e82864116a08bd05c185f4c2d6626850fa974e862e3a1fff0f508be246eae0ddb061d87c4c17b60a3b0b5e8789c3f8e79ff4f90abf043e5dd5a1e15085c732b430c01064a87c741726d6a1046e8240c1a060b0306e98215c10ee0ad30f67878fc2c0a0bfd101282c9c2e4e09db05ed87b6c1a8e16470b639a09c157e2aab0f5a832d469b1d6a1864aa1a8413ce16050f86bc2830d430c956550827e42c0a0c05052787a84ddfdcaa1f95087c352e41f2a18f86b1b04117e0ab704679881c107dc2a18638b5884607e16f30ff987bcc10160aeb062d833ac3e2628c90b5e879342fba79fed250c32543ffe0c0f040f87d7c15be43530b02afc8351435a5f6050b8284ef3df0a186008590410aea541054b7828615ce0d177f907028611b2635363007fc86b77e1ee6df90c7c35d3820a5ecf90c7c7413ba766f0f6e85d8c136a1f990fa1821f32e430c1f0b2f83235d381c7218f8e82e4c3ffe0add0b6e8208c12460d230b9187b4c13a61e5706ab835dc171e09df067f857fce4de0b134ce0832542c0af220d690e8404cc5e171d14429d104e3fe484104c587bcc10960b4b056da24843e2616bd0471be8042fbafc80c490c5c741b2616a3065185c4cf3fe1f53055eacc043eda17b2df10c5bcc17e61ef30bf98262c14960a093c64821343c39d6218b8e8dd5ce05e1f1304c58362c2d7a1ef306f98e55c2ed616eb0bee8a3243c99f2218b8e87a85338208d9275f82cfc17fa2f890f6d8376c2fb609db05ed87f6c2ef6090705938201c110e1efb14428dd5ccdc685c153e0a7f041ade702f06388268cafc6098b06c59f5bc3e261ef306f9821b41a561f2b26a4834143fba1e84cfe0f3f04195eafc185fc909d39f830c950ba1881641aaa08d513dc837642f09a7c1864a9d104e3fe484104c58362c3de60df3042582d2c1a560aab04a585bac9e1ef5c106b7824151b821743102c9a67c1aaa0def13dc82c64903d8dc1a77f832bbeb83171d06388268c3e264fbf0b5e85f7472ad85c1864a82294ebfe57e306b7667078c020bcef4e0c20058d8216810b738335c101e0b0f0692b8706141ead010f508be243eee25b91ad685b2c1b961ef304058212c2f164105063e8d4e4e25e641f267671b07658217d5058b82cdc12be085f56808be2470a6ad0117c490d4b65830c010f8ea95042c6a1e35049a85c5c2e6e0b5f05fa8317dda820d250f50a8305a98278230ba77530617fa779f6260a69042c5dc4c1848482e4c2e86205905938276c2d760d470fd385834181a0cd104f682d244c865848d060c32542daa0cf3160087e9c10ce0c6705338276c17b61fdb041d87cec148e0ac705938201c2c0e09fb3c1185d3c17fa178d3bcf8dd5ccdc62aab367d8360c11860c390ffc9bbfc2c5e5479067785c14afc6a40105d77b5062dc2174f049295035cc020c7d0696825d476b2) (ReplayFast.packedGroup 5 0x161b0f7985fcc2de60d1b04e58596daa624ebf4298754c6192a0d0d429885814c40e0c3ec298c333c6b724a6edc98c7ffdfba2082506ca82e559c6215ff052b829dc131e169f0b6f829fc11fe5a1f0effa78c43c4a09cecf18cfba43ffe6007049f738c63e3ad6310b6e83494e4ddd631864a82e4df8620bd30f4b8365c3d6e0db70f8782d7c3f7e087f04bf993bcf0be0b130492822fc159e160532af83435d381fc31f018a40c5d8620d250b7f7b0c6f0be8c3105bbb90c31863092572188239c1a6ee1d1065b790c788620d253d0f710c61a4a0bff31779087d1f221eff0bef87f7c2eee564f0be7abe441a1adb90c818c3494189de0318600832543e3a0b1305799087d1f226acf06b482da42ed208d70ffb8303c151e168f0bc78583c2bfabbd10f46b6f4377a3549f048776f46192ad3d10f868243d67a216050f12823db67a3ff91343f74f46c50ea3d1181f9689347a30c950b029287c11edfdd185d4820043ffe81d1064082a041a6208e7046b828dc1a6e1eb705db85edc18ee16770f3b9a87c1626d1d1068683254a6a616d70b029881c3e6dd1d1bddf94d4dc3a30c950b6b85814d77d81d1864a85c741b261fff6390b934418ba0a5d0f298595c12ae09770bc78367c1bbe097f057f82a741b3a09ff26778af9418b6165b0f7985fcc2de6acd17e68b0b442c0a82d0e168d457d05a333d906e77f347d9a2515f06e7820149e49ecd184fc91b1359a30d0d5a688373c67b23716da68c32542c0a6207069f7934610020c950b8e87ffd92a216810634829a42cd21e69067385b9c19ae0bf7040782c3c111e0c8f0f4787a742f3a421f0589b5d443eee160528af834343e1ae1c10f0775d4611b29b5137df8783c3d42402374e0827e4c60a0ad8cda8c34359aa20c95040287c342e1a35ad0f07ba7042d961ecb060287bcc1be60cf774a8830ac13361ed138cf73546192a08050f8685c3413a20bd10f07ba704180a0cf774a887bcc10561e9b38cf7a5462c560d9b31a4725463ffec6913177a3e4560a20a7704c785a7c15be16df053f87dfc11fe1dff4b2883434c50e303f0fff89214b6667792cb28e21443ffe093f742882364192a1fff0b68b2944154a452f0f377294744a2773305e387f6c18ce5eb104969d8bb44a30c01064a949bc125a1eb5301797ac411e61fa704338319c13b60bdb0fed85e1c198e1f4704ba82e342f8208b51ce89fb1c5eb1e851864a87ffc73d27006c428c7ffcd04e16bed828efe443fee0c0f0f8782a3ddb220c8d7bc87fe46f84a1fd8dfc8de87cc9de406f0546bde435f2344ef32af85f3b1f230ae72fd77de475b22ab913a779e9bcbf5e6acf310f9f7fc3fbebe916dc8c32542c0a620720376ae4618020c950f8e835a416d20ae7060782a3c2d1e0c4f76c890cbc2c0a1dfd3adf87f63db23682704876b646192a0cd552c882b9c181e0a8f062785a94d0fda591ba779e9bcbf5e6acf310f9f7fc3fbed19106df8baa4a2be17cf04029c87ba323de9140c882dbc80de))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb1b18fff827fc2bfe0c77053b85a7c15be16df063f829fcd1dd9eb18fff834358d6209ff0aff831dc14ee169f056f85b7c14feb2b0e358d77fcd43e6acf32779f7fc99de621f3d0f87f7dc5618ab18fff9e9bc11fdb2b18fffb8ac418fe68eef158dab3cd9de2099250f85f3dfe62173eee58c78241b261fff6798826941b4a0ba5060b8585c186e16370efb85fdc2fde1fef068f85c7c3e3e0a9f0f4f8267d5e620b1305d4afcc41a1a0a1f7f988253c124a4bfeff98d481c1929bf31cf9892ffdde619f318492bbcc6b77e094ed798c2ea4a43dcf318f048364c3ffeb9310456832b4155a169704cb85adc136e0d0f0b8782c7c3cbe0d5f05df85efc18fe167f0f3f87a8417526cef0f0e82c4c1836) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8d7060785c3c3e1e0a8f04c785e3c4132a3d12e379fdbbeb631fff4558b96c4e9de1f7ef2d8e7ac563625dff350f9ab3cd9de7dff26779887cc50e1fdf57c88cf648549) (ReplayFast.packedGroup 0 0x178d061687ffdb9621e7305b987a54132a17950fca82154c5de421f47c89487deb62))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 48 ||| neg 68 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 48 ||| neg 68 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 48 ||| neg 68 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b42 : f 42 = true) (b48 : f 48 = true) (b68 : f 68 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 45, 65, 72, 85, 97, 137, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| neg 42 ||| neg 48 ||| neg 68 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 85 ||| 2 ^ 97 ||| 2 ^ 137 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h45, h65, h72, h85, h97, h137, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b42 b48 b68 b103 b107


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x26c1c6d0636811b061b410db00360fd683eb40f58375b82eb00eb43b5a0dac05ad866b026b4035a1eac0eade06ac1aad055681ff06ff417fb01fe0efe837f40bf833fb80ab072b4195a04ac18ad822b002b43e5a09fc0f2df03960d9682cb406583a5a0d2d814b007f4325a092c012dc3c581c5a062d0d160516c0458385a0c2d02160416f00160fe683f340f983dfa0efd86f302f34079a1dcc0dcdc0b98339a09cd00e60f66c1d980d9a1acd05660166fc3998199a04cd037e0d7e8633608cc00cd0fa683d301d370da605a680d343a981a9b057e017e81534329839fbc19f8129a014d0f260726819361a4c0a4d012687130313702260426813f43f181f1b03c60dc682e3407183b1be0d8c058d0cc6863f006343d1b0746047e81a343518151b80a307234191a048c188d8223002343e1a0f0c070de1b0c0b0d007e80c3074341a1b02860c868243402183c1b838301834341a0a0c020d870303034081a080c000dfc3fe81fea07f50dfa05fa80fd61df41f7d07be837d017d70cfa04fa807d43de81deb037a0d7a82bd405e819ebc31e811ea00f50fba07ba81dd61b740b7501ba875d035d702ba0cba825d402e83ceb073a033a869d414e80efbe1b7c02750e3a831d011d410eb003a0fda83ed40f68376b82ed00ed43b6a0db405b5826d006d43d6a0eb406b5e1ab40ab5015a872d032d4096b0c5a045a802d43e681e6b81cd06cd4166a03341d35834d014d416fa037c1935f824d004d43c6a06341a35051ac0468386a0c35021a041ae00340fd503ea86f502f561d7c03d50eea8375017578675007543daa0ed406d50d6ac15a805aa1cd5066a026ae18d40d7d046a82d500d561d540d5502aa815f02557c02a81caa06550d2a052a809561c540c550c2a801507e570cbe04be805f40f283cfb0dca05ca876541b280b2bc1cf8332a067d0d3e04ca806560a7c1e95074a81a5009f70d4a054a80a541928092b0c4a0f8a83c540e28362bfc062838fa1d15068a048a804561e140e15030a868502857010a0e0a830540828102b0ff207f281f9418f837cbc17c807ca1de506f202f28679609e401e50f7281b9011f70e720672861f409c831cb0472007287d941ec80ecbe1b640b6501b287590159410fb003e0fde865941f7812cb8059079941cca06641a6582990099438ca0c641865e07bc0865003287e903e940f4b0dd205d280e943b48377b836901694334a09a401a587a903a940d4a1aa40aa5f80a902ef4077a1dbc04a50592c1b780b7a19bd04de0192e1d240d2500de87af03af606bc1abd02928649024978049078941c4a06241a250612c0848004a1fc507e203e2e1bc40bc501e2877102af602bc0dc502e2867102717c03883d8a0ec503620d6282b161cc41cbd0662832f063170462025e862f401883e8b07a203a2822f43688168bc06883a8a0d4502a20ca28251601441e450722802f07cf7079e0322869141488048b0e22039e801143f081f0bf81e102e14070a1d840d8502c2c3308130a01850f420742e06841a85054280a1072160c8418850d9e82cf0021787c103c14067a07041b050182c3a083a7a050504820082e1e040e05030286810281602041c050602810102017c1a780ff2053d01fc0efc817e619f809f900fc87be01be7057c017c873e419f009f30c7c047c864f401f0127bc3ef01ef20779009e05bc835e60578197904bc878f005e70f3c073c819e414f01c7b031e0d1e871e418f008f3f0c3c043c801e414780f72023d82ee00ee43b720db805b9c3370387a0c3d021e075cc357005721cb9065c025cf0c5c045c802e41e700e721b3982ce00ce43a720d380539c3270107a0939001e0feec1fb8027207dd0dee05eef878e038e407ba1a380a39011cc387018720439001c0eeee0ddc0fd903ec817702f6603d81dd906ec81760676782760677403b209dc01dd83b601b6435b20ad81cd9c19b009b208d9006c0facc1eb00eb21b5905ac01acff8756035640ab21958095900acc3db83cb20e59032c0d2ce0a580259076e871601b760c581add056e80b70116787370616419ba085800590fccc1f300f321b99026e0ecce0d9805990ccc8637006661e980e99046e81a606a67c153005321c99064c006e8126618980899004c83c601c670fae0d8c82c6406303a33068c028c8646412301ebbc02303c320e19030c0d0c8286602181c19060c810602067000c0ff483fa40fd037d305f401f481d7436b81bd3f02f40cf4827a403d03dd20ee981ba06ba415d202e80b5dc39d006ba0ce902740eaec1ab831d2055d04740074f0fb405b480da43ad01ad20569865a025a402d21e680e69c32b80cd202690e340634c08d000d21fa904ae03d4f86ea02ea407521da80da900aec0b5033521e5d072e032ee01a81a5d052e8097071760c5c1ea9022e861702177862a0017401521f9c1f290794c0e5036520b2901940e94e0d28052907ce864a024a601281e29071481e7068a7f05140dce82e7407383b3a0d9d816706674133a019c1e9dc045038520c2902140414c1d380d3a1a9d054e0fe4f07e403e480a74179007921c9d832707724093a05c8189dc11381392009d00e40f64c1d903e3a06c9078e0564f80b201c74363a1cc80b1d0664c06383a3a0d1d02640c64e08c8051d0c8e83d2024761b480b490ea48152065278252005243c9206481a490524c049038920c4902240424e00481f8907c481e206e2603881d8902c4866200477e098801890f0e87a203a240d130d44054480a243910091386220222401121f080f0981c206c24161203081d09e0d0805090c848242004243c130704070e8182434101413808207024181204080809800207fc41fe207f01bf1f05f801f8837c40be033e209f1807c07bc41de206f01af1c15e00c3a02f10e780678c09e031e208f1007807b8f0d0e03b886dc4143806e21d71815c065c4043a01700e71c0ce034e20a710e380638c08e030e208710e0e0038ff0fd807d881ec43760176203b1876c036c40b6219b009b1c03601d6206b10d580558c056039620cb1060e0c58f0458005887cc41e600e621b3182cc00cc43a620d300531c32601262041d00980f18c1c600c621a3101180e18f830c010c4106200301fd107e8c0fa037a20bd101e80ee8e081c0dd1000e81740674601d01ed1076886b402b4780b40734409a208d000d10ff6c3ea01ea21b5105a801a8e1d500d5102a886540254601501e5107f6839401947e07ec1a51012887140314408a30c28042886fb400a03f2383e401e4437220b9003918764036440b2219900191e1e900e91034886a402fb407db0e4806488124431201123802407c441e221dec1b1182c400c443a220d100511f0c880488804443c201c22061186840284404220dec0c11c0bd8082208110cf60008c3fc01fc209ed03f00df0f05f001f0877841bc00bc219e1827807b841dc206e00ae1c05c019c204e100f60f76c11c001c21f6103b00db0fe0eec0b6101b081bb06bb415db0eb006b08158432c005db8258005841cc206601a6182980098438c20c601cede0cec04ed0c7683e806e84174301d00ed0836840b403343806807a841d4206a002a1872803284094218a000a1f07900390823b43640164203218748034840a4219200921c3c401c4206210d100510c0440384200ed0fb60610f0210041087f041ed80eda1bc182f000f043b820dc005c1c3380138201c10f600760c36d80d821ac105600160fc3980198204c10c600460803061f400f4103a086d002d0701a00ea0835040a80328304a000a0879041c800c83c34801482024105b60e2083106036c04410420801007e0707c00eb6835b40f00370305c001c0815b43b0032dbe096c05810cc08260006043d0307400340805b4350005038720079b4190204800e6d86200220401021f000701e1b00066d058080c0074061a6c05010c808240004070f000700818041400040306000200829b410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff30f7987e2c3b16170b0404830241852168904d88252479913fa98ba382b1c56c137a984c8823e412613ba985ee830d43bb933a98f48824c2475316930561879ca5b5309830f514d6a62d0e09871cd4c2f6c18760ca704938e2a27d53168704c382f6c18760ca704938d60265530d710b4048aa63c62093104a885a44192229009c54c7a8c770216a29854c354c1ae60b730ae94bca618020c9d0af4827a43bba1d9906a048ca61216170b04f987fcc1ab61e1b1d4887c7262530c010af0833841a812e298b048579416a6081d069282c942b120b890ed487e5268530b5304a98e9846c8208a29814c5cb453c120298400824c43c621f410f1085a0277930c010af28268c132e16b7048782c7c2ebe097f057f82ffc2c9e09bf0fe28578419c2172d14f0835026593090b04c58b442799316810f10828c26993158f0481820fa71930801044e82b1419f237891fc4827cc3de62e490ec582e2c2fe61ff3058582f2c3c62093104ac83564124208c11d444b92610020a09044e8302410123b51061482c2c2d1217f304d88772c12b21fa9069085a027f13090b04c58ed426f130801044e87e2c189609f30bf98242c131609cb05f9878c412620c090404825641ab21f210f608ea263f5216809544c2004113a1fff042a8257413ce1de70b6b8275c16ee08ef05cf8217c18be1e5f06af82d7c12020b010b548e24445e239f10f8e85c7478021e8f1bc887e2c10960c4b05258592c13e61df30bf987fcc1816090b0f858262c13960c2b0655876ac3c16168b040d822ac105608db14d84f7c618023f010b7085d84500139f1860d8586c3c3609f30bf987fcc3f161d8b0b858f00476a21e8e9178c30042bca39710b8e8306c2c361e1b04f985fcc3fe61f8b0ec585c2c76a21e8f064f87be42bc20ce119a88c0441a81397186008327c68621f8b04258312c1496164b04f9877cc2fe61ff306058242c3e16098b04e5830ac19561dab060d8782c2d16081b0455820ac11b61f1d14d887a3c2bc20ce114008f0c253630a0906a982b1419f20c090404878c412620b4906148fcc42dda1f510ae985b642e660d330b1c835a417613f31846889cc419da35309398c354c2bda17710bd987864122a08390f2c4d4c61aa615d30af685ccc3c660b7105d8877e46c630d690b02498c618020d410bf08c8c63bb60bdb049d4f0c618022c510af24d0c6180227d10f478578419c20d410b1d878ec3b8e25d093e8cde443e3a161b0f0d85fcc3fe61d8b0b858ed424ba30c010af28a9443e3a161b0f0d85fcc3fe61d8b0b858cd4476a21e8f0f7c857841a821ddb041d82f6c187616270b538d7825ea317f1060487d142ee13b518562833e45a2133518600857942de62c01046f85a9c3d8a0c3b06048202410763a1106a0833e42bc21e8e9528c30042bca37910f478b1463df215e106a08776c10760bdb061d8589c2d4e24909bc8c2b1419f2219110f08ce465e421d8a91c8c30042bca0d410eed82f6c1276162711b085f8243230a0906048202416920c290b444ea4614120d530f7685bb47923168906368574a6923098d1ac049246580235e09c48c354c1ae60b730b0a878542ba6371186ad8236c13e60c0b04858262c2c962d1186048e844101125118eed820ec2c760bdb061d878ec2c4e16a70ee38d60274230a090f18824c43f9209490b444b0463ffa09fd0eee4904618023f0104f08a00260231ddb041d858ec17b60c3b0f1d8589c2d4e1dc71af048f8616a23de18b4885a225bc316ed1c704d7863d1a358092f0c7c7473c321e10b8e4a7862c762e011b704878614121e311e70824c26dc31ddb041d82f6c18760b270b538dc8279c316290ba485a2269c30bdb1270c2c9c3ca538e185048354c10da1fad1fb0c5a242ba6164b06058236a76c31fad0ae94ad8616a6081d1be048d863df235809eb0c78cc2b6615d29ab0c27cc2bd5256184c18228a72c31fed0f394a5862c4e092705ed830ec2d8e0ca70f9388f0274c31ddb041d858ec17b60c3b0f1d82c9c2d4e1dc711e04a1863bb6083b0b1d82f6c18761e3b059385a9c3b8e36a099d0c5a2413da15d29ed0c282419520aa90b44496861aa616eb06ad827d42dda15d29f50c27cc1ab52ea18bf98586a6d430c9d165082d4a75430bdb06534aa862bca1ee50bf6822a279433e21064e4b28612a61e530b898224c18661f630eee482865a4226211b904bc862fe60b0a9b90c327416a609530f298238c15c63d219e20830ca5a430c9d065385a9c17b60c3b05938271c7c4309530f2982b8c4681262185a985b1c17b60b2718e04888616a608e3055985d3268433dc105a9490863d1a0c9e9c10c238413c20d409810c327412a61e5305718f9026f83094d05a6832cc2ed92bc1848a8cf061aca168891e0cb50416a53dc18b138249c17b60c3b065387c9c638309530f298238c56812ec185a985b1c138e0bdb061d8589c164e16a704518254c3ca608e312a04a30616a61627049382f6c187616c7065387c9c5c812b418b89830ca668308930bbe48d0611261ddc9ea0c310c3bb92d418f298e5044a83087306194e506193a09530f2987d8c7c830d7d0eee4b90612a636419d208990611660c329d20c327412a61e530b9e8f10616261ddc9620c354c2bd60d5b0b66833b42ba53041846a8777240830bed04544fe063be61f6a97c0c27cc121537818ef98342a4f0316c30eee4ee06193a0b5306218590c4e013d81863687c725b033c810b514d6063d4629810b514e6061476158694c0c5b0c193a0b530eee8210c6d0309c3061949a0613863a818b21830ca55030a930f294ca062cca1e19043c4f206193a0b530f618570c3bba084306194c2063d861ddc9040c5de456013f01864e8200c2bfa1ddc9380c777415860c329580c59943c321db89180c200414121fff0b0f8797c18fe36009480c200414121e8f0bc78d8025c031e3b0ee34d8062d02168905f98a8062fe60c4a9900c32b42f7e2c009e00c340c193d2c018af282d4c11e60af306194a0061a8230018ee3878ec2c75) (ReplayFast.packedGroup 6 0xd40907ac2f6c118d3f75840082824113a0d530f798582c15161f8b0fa587b2c1a5616eb068d8226c10b60d5b0aed8d0d41436091b0ef98302c12960a2b0fb585e6c15b6086b129a8f2d42d121ea504648bad42ba616ed05b28230c3f6609150bfa821e43f7a17210542835741932168105c1899525d6b089d0bc1834e414ea1f330602824f416c53cb58400822741aa61eed06b28cc947a6a15d304d285e0c1a720a750b60824f42d020b2115e24f4d6113a08c3111a87eca4a6b0a09044e8354c3f5a086d107c8ea442ba61689046187ecc664a22358bfa821e4159a3ba49a1ac28241aa63a251eea823b4163a1fad0436883e42ba61689046187ecc119a33249eeac200414120d53182a89fa43dda16ed1d4885a242ba62cf90bc1899542d02091911928cd543ed608eb067582bac3be617f30ff98302c17561f9b05a587b6c125633a499aac227414ea0875168a823d43e6608a10b1e87bc42eaa08c90b3585fcc1a952655840082da41a721e2b049587fcc18160b4b05758232415820a74982ac200414120d531cf2835943bca0be50b3282d9441f2168904898574c163a1783120a829d410ea08f5067a89254140209b10ba085dc411920bf104a5877cc2b1524958400822743ffe16811b0a8b4543e66163d06ae85d542cfa0a6b0f7e877cc15352d15844e85b6c3db617f30ff9859ac3c561755049e834e26c2b089d0b5c8226412720d5d0f15858f43fe61edb0f99490561002089d0475833ac15d617f30ff98302c2d960b4b0f6d824ac11921f33069c878f4180a32e49cf2c28241aa62c650b44821b43d4a0b1d0b768574c2f0622e49972c33042dd122e59cb28232412960d4b05a585d2c3be617f30ff98302c17561f9b0f15833ac13b60915069c829d43e660cc5069e82d8a72cb089d0ef8826c42b62091505d5877cc15960a2b056d834e43e661e3d0b744b196113a0d530f768cc94163a1fad0ae98230c3f6608790bfa8ee963b0a0c7d06894ce9610da32590f52877c4119135a585048359417ca32590b444c69610020a090485878c42c6209f1054887a4410c216810af982fcc3be617f304658312c764a16889052cc2a41ab609f30485826442c613b258f7683594125133258f76824a2464b08010530825842d0135259492857924a4b1e190b3282e12524b1e430432822e2424b0d6104048ce443c6136258b40824643b713a258b8e87bb44f89322585a985b1c138e2ec105ed830ec164e16a70f298254c2e26264097e2c33f479f137c5861d8249a4f8b1f1d16f085c72578b0d531f628ed84113a3ec5185482c74183609f30b758346c45893ec5844e82d6c2eb61df30bf987bac2e3622c59e0c85fd2798b0801050482d4412a216810f7982fcc13e617f304858312c788a09309da2c2004113a090b068582c2c13e61df30bf987bcc1ad60d1b0fb58772c2d0209b506ae82a4419d21fb50bee83562788b1e910b444b116193a1e5310228254a708b30210b514a1166f0a0a089822c7a342d45204585718324c3bb92f8584d9830ca6f0b168919c2821b41ae60b1c99c2c28242d1238e10f4882c747a3230a89cc2c272410e1298585a98228c3c860c330589879ca6d0b1627049382f6c18760ca70f938dc82790b16bb0add82f6c3c760b2704d38da82610b1ea30b518310c4f012f058b0482d4c2b5a1dad0be64ac16147608a69982c254c3e0a3d058b938b4163fb616069a82c22741aa61f5113ec858c45832090b0685827cc3be61f4b0695879ac2dd615db0515829ac3ed60adb1efc830742dda1eed167c8574c2f061f33069c829d42c7a3ad89efcc28241aa60b1d043687eb441f216890ae9824a411861fb3043c85fd4119a0a7d048c85f5279f308fd06ae4b3e614120d530f52826947ec128f985ed82e9a61f315e30f59483e61aca0b651c704bde610020d53060e821d42f6a178305c18574c2eaa09ed050089ee272f3080105048354c16a209511f4c89ee413e6090b0ed58dea43cc216810af982fcc3be617f3040d8312c2bda16890bd98dee63d4a091493dcc200414120d530f7987e2c3fd616810b44857b43cc21ea50bd98dea4122a170b0ff987eaa4d730d510ba88ace47e3209f30f7987e2c2f9616810b4485b643cc20b690f528dea41472273986858ece63be60a2a959cc20041aa60c1d0b7687bd42dea0af5151c8574c4b42175b04f985fcc12160bf31bf48dea2547309a50bc1821d42ed60aeb04f98302c2f96092b181cc5b64127120398ed387aca7fb30bf50afa82ef42fa927d984008306c3c3609f30ff987bcc2e1616310f1882a4418c2168098ecc28241aa60a250b12824526db309a5053649b662ed20d5c9d6cc2da42ea92ad98f16876fa65b316870ac382f6c14760ca704538da8271b30ca705d38769c124e37589facc78b45eb30c8d0f9f4dd66193a0b531cac87c8c2d8609c30eee8b566186609e30b3687aca72b30c9d05a98310c2c861ddd0619877b44751265984b687aca74b317f30ec54a9662c321e58992cc7644113a0d530f52821b4122a08c905b2856c42ba617830f99834e43c7a0b629dccc772c2d360afd04ac835641232359985b485a024b331ea50b48824e253330d530b99834cc1a713e9984008282416a209511f8c827cc3de61f8b0b4085a243cc2086d1bd482c746133170b0ff98786a7e33080105048242c18360931058e8798410da36009e8cc20041ab6175b04f985fcc12160bf30b18824c412a237e89b0cc5a1c2b0e0bdb051d8329c114e37209e0cc7d0c1ab92c19840087e2c189609f30bf98242c17e61e3117f4c31846fd31e610b4049fa6113a0d53058e87eb42ba608c305b2821e465021fb3043e8344a63d30d5305a987db42dda15d30519830cc55d317130f394cba6730208a69174c30042dc2176106a04d3a62f5609149274c7f542d6938e99db48579251d3090b0585827cc2fe61f8b0ec5886424ed3382106004eda61af20af9115487c3a46d30a0906a9830a413da08090ae98fa84131531698400828241836161b0f0d827cc2fe6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd589fe1c200414120d530ae98ae341ab608db0b40827cc1816090b0b25897f43c6129c38400828243b6215b10b408db0e14e216889361c22745f7a0d589561c282417620d4904a4824e259871f570bb78c7643b5617ab0fd5827cc2fe61ff30f798762c2e162b438604880a4101123438f1687cfa7a87090b06858d50e13e61df30be5828ac628716d90b1c4850e3c5a1d969f21c28241aa63a91043687eb42d1215d30bb2829c412512c438f7487b626887093d041e8356270870a3104a482ec2608708e505728de0a7f071e2d04a74be0e3c5a1eae9bc1c59244f0717f90bd887c1257070bdb0b638329c6bc13d8386a885a025b070801044e87ea46505398384008780476a1318385d88302243070b530559822cc3c993683867c85e3a4d070cf90edb4ea0e3c620d5115b64ca0e1002089d0bd4879643b6d34838ee185a341945388385fd87f6c154d308386198820e3bba24f50b534bc0e193a1627049382f6c187616c704c387774186a16b49a81c9ab416e9250385ed8776a72071dc31cb64a40e18761f469881c57942b8616e5045187e541a4e0a3b06434a80e2d1a17749901c7d841a8122038b2188b3278070b5306218228c2b862d589c01c2f6c2d8e35a89801c7b6414f120038572859227ffb168705ed85b1c194e2c011ad44aff63b8608a299fec32945db923fd8fed8769a7bfb1e4306194b7f617f20c449afec27a41a8125fd8f2885a2273fb09f304858dea263fb0bdb0fe385df27dfb0bdb0efd4bbf617b60b7a9b7ec5d442fe926fd8b44827cc3f152afd8400822741262090b068582c2c13e61df30bf987bcc1ad60d1b0fb585e6c3b96165b04da881f462fa0d5d047e825643e3216810fb48f9f262fb089d051e8ca327cfb0801044e8354c19d216c106ae823f412b2087d0ec985d8c2c661fad053a4a1f610020a911c5e481f6113a3ddd17decb9746bb937bd844e8354c2b460ba305578e0b413220ca51b2e858146f520cab18deccc3476b921bd8504832941ad2365d1bd4858c418c23b5d0af98ae343be60a290f0582342717b1e91161e8dcf41aa2168117e68adb26e7b080105048354c4fb22c190f1885a2412161eed04f982c743de61f4b0b758356c176a1fad0b4082fd42bea15d3059082ecc66492c3d85048227418c23b5d05e8857cc4fb22c190ef985a2412d61eeb0f7682c74176a3fd89eeec24c44a1a0d589aeec33f41ab925dd8bc182694127129dd840089ae4141121dd8b278e0b446b92edd84008242c6cba09f305748b4b265bb1f5110528c69413e63f749a6ec78b4161d24dd8f1682dfa71bb1e2d046f4a37618020c210510832127ebb0b5304a98794c19c62b409daecbfa410012b5d8bfc87c1266bb0d6906a748d76179e38cd0f0c825ba6abb080106308796452bb09210f184c57618ca1eb290aec8e7416a53e5d8ae1830ca5cbb2b9d044e4d97612160d0b04f9877cc2f960a2b1dce4f1761ab615d2962ec22743ffe0d610f1882c2c2fe61dcb0b4d835643cb21dbd057e4ee762db20a3895cec35643b7a1e5891cec21cc14e617cc96cec30043d1a1fd5150e8790c1486271d160085f0c194e0aa70b5387a9c17b61fdb061d828ec2d0e1e47041d87e1c2d6a15b51f8ec5f043c1a0ca106a049c76193a0b53188e830cc194e16a705ed830ec2c4e09c713c085a8a623b09c30b518589c17b61d870b23856d442d92a1d860085794193a0b53117687a8c2c4e1e27049382f6c3fb60c3b0eed833ec3b0e16470b638329c2bf609870ada85ad42f820d410650878342d8609c30ee187774186609d9065e8cbb610ca17389176c5794193a16f316008ab64194e16a705ed830ec2d0e162704e385ad4425a0ca295b6c2004141209310f1882a443d2217511b004e5b618020ca10b50825e242db1ded05064f9b6180215e505a98770c138609d90619859b410ca3525187c85ce42b820c189436c2a841059306d956c881b63eaa24e89fd6c57942de62c01156c8329c3eaa33ad85ed85a1c49d13dad85ed85b1a5b5b3aa116004d6b63d8e09c70fed830ec3c8e17870ada878325d5b16151b888c2a24d5b1ea306238aab63fb61e269956ce9642c3522ad86198270c15452cad840087bcc1ab61681185482a443e3a309904984bcb66bc2372d9d5082c9a4e5b1e9104644ecb612621e3105488f312465b09f31e96c356c61512d2d8f7985a026a5b1dc31822494b62e1628e90ff98786c2e39212d856a89e027c5b0801044e8242c1a1609f30ef98346c3ed60d5d052a85ed2685b084f06b487cba705b164f06b482aba605b1f1d1016cba843b953fcd97c0834aa5f9b330d04854df36193a0b5305718238c4e0133cd8b0485794739a174d0f64833243f2939cd8b048579415921dc90fca4fb3616a609530f298c08411c6087304e388b3618663ccd861d85a9a599b160905a68e6143c9938cd844e8354c2b461da305d182f3c12de0aaf0b3285d14194a17850b0287aac13e60caa92a6c786c3e39394d8fc585a22529b0a0906a982fcc2fe60c4b0bad85a242ba60aa504b28ae32449b160905a9826b43b5a1e4c9226c28243f161f4b199285a22409b08a71e504fe362e16380d0ff982dcc3f56091495c6c7bcc17e609f30bf9876ac2eb626f492c6c2b8c14860953147a8228a431b173b0b3d827ec18a233f49346c30043cf215a1053c4ca36127a1fb49146c20842e713c8d8b138249c17b60c3b0b638a2363e4e3ca09846c272c2b9609f30ef987cac15563b0d8efc85812561b09f30ed54cc3613e61ef29186c254c3ca608e30f89830ca4a1b0b0b0bf98772a521b0d5b1e8c827cc1522090b1e62878c24c1b0ca70b5382f6c18760b2704e38b112581b1ded14c24d0363c3216651afa4e0361aa6090b0b85827cc3fe60d5b0fd58c2a42ba60965048a4cfd6193a0b39045c822f4183135f58652835a43cb229f584e58772c13e617f306ad85eac4deb30a9048a4ebd63ffe3cf505278780c2b1d3cf58fff8240c16060bde927ac30ec138d38f58549831da51eb37c50f934c3d616c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ddd05be85ad27337098b05c5827cc3fe60d1b05e589b0a6d370c010f5085ad275371f9105e44aa6e16a61f9106b68946c18652c9b94818291a693716a7061d820ec4ed1289b950085c6a61371de3055e4826e193a0b5304e185b0c6105271b864e85b0c3b863d1a998dc5e841a19231b9bc48baaa7a3709d90eee85fa42e71251b98818f86c3fb60afb0afd884aa7c3715e505a987c1c3c4e1f950b398228a6437088d140d824c27837168d0b618328a683708b916008e06e754209fa940dc242c2e1609f30ff987e2c3c3623290b8e4efae4b161ddc95f5c59b461f133eb84ec85ce247d70bdb0eed8c12a5bd70d2d19124d7ae1122168892f5c2004181221eb0fa0828c243d70a0906048202413621fc90b444ebae1616161b1cf04cbae2c121649056889daa59d70c010be0893ae3fc2323106a04a3ae10020a0906048202441961e211c2149dae2c1215e5064e8776c2d761dfb0b63859245e521ddd057287b0c12f1216b844e8354c2b461da305c9499ae3de60bf304f985fcc189632c89e35c2d242d112c6b8eee8d1ae2d8e09c705ed830ec2c4e16a7160082a8a5f5715e50ffd8781c128a0d4504e282fe2475709790f68835025b57089d052f85d7c1ab939ab8f7982fcc13e617f30625882aa5d5738c91da88cab42e393aab864e82a8c19462c0106018820a59570b9104a1832e2495716090af285aec4006372a9055c262c18362f2b952587c726e570c010eed833ec3bf60d411195c7b644d193d2b867d877ec6a571ed90f3c494ae2c1215e504d4856a42c91212b84ec822e27c5709b10b444b8ae5e960c009b15c26c44c5709710b404e8ae13e6098b06044c8ae7056342a9115c7fec3c0e0bf905224d0ae3ef20d69172e4e0ae13960bcb04f987fcc3de62fcb8fc582e2c419527cb8af2858641a321719066785ebc152608e505224972e154a086d0ac88232263971649061985c4c2fda1e729b65c25ec3c0e085904a24ab2e13e60d1a9965c29b41a3922cb8efc8281279970c5b04ad827cc18161ef30fc585e2c41970c0914e1820225e9716a1042c4dd2e2ee2080893a5c579416a60ca705d38b004186609c30ef6833943ce5394b8af282e942f620c8490a5c2d4c580222ac9725c356c13e6264b84e587de412b12a4b90c885c7264970c5b1fc58596a789716070b824b12e580235809a25c327416a60a830b418328a60970c0105708c3d27f1709f30bf98586c3e3a171d15c5c21b43f5a238b85048354c3f160d5b19d04962e3bc60c849cc5c5e4c3de609f3062d4862e3de60bf31745c27cc2fe6090b060d8312c4bc1328b9bd48264462653c8b8f8e85c7410da1fad19d04e22e180216a1065082b64588616789785c78b4107d370b8af282b7c2fbe0c9f0bbb8577c15de0be70aeb87b7c2d5216df1e058563c3f8a32251e5082c9c17b61dfb06538f20465653c0b860085794158a1dc316f9824bc2f8a32251e5082c9c17b60cfb0efd8329c6dc60d410be08dc8a5be729730646833e475e539f38af28771445e632251e5082fe4164e0bdb0ffd4ebce4ce608e91cfe8a3ca45e715e50ee282914644a3ca11c79cd58c3c0d28f38be587cac1ab616d918548e5cc3be615cb05d5832945f4609150b158a88c2fe616aa9cb9c28ac5f452973867c832941ad22e5d04e58d50c2b952673844e87ffc1aba0d1b0f8d827cc1816090b04e58326c10160afd067c8200457660d590fb48a5742d012bb38fff8272c19361e5904ac823a415f925b38600877042f82174c98d9c327416a6173d04218ad0410a526b38f2187774581a0c329959c30042bca0b5319128f284164e172705ed87f6c19f60ca705d385d1c6dc60d410ee085f0444420c330b7285c4c4a671ded0f394e4ce18021ee119014c4ce12160d0b04f9877cc2f960a2b181c4e8ce2bca082504a94c8ce132221bc9119c264455f93c339009830042bca0c9d0be0822d43e7a35d3055385a9c5ea61fdb061d822542f860bfb041d8e5b41a8135d386008b00449a60d410eed858ec17b61e3b0b138954a4da70c8d051f4eb4e191a1d8e9569cfbf42c4d32d38bb9878543e3e0bff0b7f8bab249a71dc31a968589c17b60cfb0efd8db8a5ea70c9d065385a9c17b60c3b0b138271c610216a296a9c20ec6aa73ccd16004954e3b8e2d809ca9c342c7f02087498a9c2c9c2d4e1dc70af287f1468512653928189da274a72b9306b982dcc3fca0c150b0a8c2a41ab608db04f98302c1216098b0b25824c473061e911fe14ae4e3e3a0c1b188989f6413e61e5116564964e10020b1d053a821d449c60af505aa85b0458b926938b638271c17b60c3b059385a9c7eb92c938b9e8777269270ae504bc4924e502615e49c49c200414120c1b0f0d827cc3fe61ef30fc585c2c12621e31054887a442ea20d510b44829dc2ede16809889c282418361e1b048d827cc3fe60c0b0fc585c2c10d609310f4885a24151e0ac518ec4a04e4ed2082514304804e7ec60927061d8261c41c527e384008282418221e1104b387f9c12620d0b0585877cc2fe60a6b0fb58772c49c61fb49b71c30042bca0b530b508328472da16790b728f7f43db124e395918227271c7170b129687fcc4a9920e38f46893a27ec7352d16008348c675a0ca69db1c28243f1636c3122648d8e3ca6334114b182c9a6ac70bdb05934958e158a0cc504474a58e17b61fc698b1c272c19362e5d057e835626cc70d2104ac4998e2fda15c315744a98e1aba0afd1131c346c13e60c9a9631c2a942b62091505f8828143d0a1df89031c562c7f471df305554be8e194a16389bd1c2824113a0a9d05aa85f54138215910b4487bb43f920b1d05da857d26347089d04858342c161609f30ef985fcc3d960d1b05558762c3b960bf1172e879641ab20d5d054c87f74130a09049b91c300417821dc119914ac8e688617549991c5794103a17c50f718254c2e4e1fdb0b0385d1c158e0c85111085d34174a176c9d11c56c44e592a2384748e08c3cb216850efc4b08e2bca1fc518148c4a27047089d0474858143fba) (ReplayFast.packedGroup 6 0x15e50ee285f1412de0aaf0fc28a70c3c09288f8404856c42ce216889f87cef24584608010fff8202418122ff7120787bcc17e609f30bf98242c3e1609cb06158326c5cb61fcb057e8330412b2382d0af285f1463ee2d6716d44903e2bca20cb055785f145ace2af70b514bfde10021fff0fc58312c13e617f304e58326c5cb60bf3057e833046cc6168098fbc28243ff20bb104a4824e42db21eb906184abde2bca20cb055785f1460523ecd059382f6c2d8e2256987bc5824615229f515c68356c2eb61f5b046d827cc2fe61ff306058242c3e16098b0615831ac2ed60b6b0b258eedc10220c4905248599c172e172d143b8d1de5ace16a31fdb8fb3250ef15e50be28832c3ecd3fb7859382f6c2d8e0ca71ac04eede10020a091cdb8304414220c3096dbc589c6b6f0bdb0eed88ba2736f15e51feb8dadc13ee177f0be28cc5a6d6f3f3705878eade10020a090af28832c10120c090f578271416de09710b388f8ac2d013f378af2877143f8a17c50b968b60c6fce2511151b82004180224370faa8d6a46d360d4105a085a044196080904b8820ba546f16c705ed8589c2d461ea31073890de419608090604834bc191a3a109febc2824452e1e0913cb8db5c2d8e0bdb0b1382c9c2d461ea31f6b85cb47d9a09530b3b8bf9a7daf089f107388d5a6daf0c0110ab8227c161e2d57049689d5c124e0c3b04c388d5c3eaa369b1065830241a820b4105d849d5e2d4633570f514ad5e3ce2080899abcf55c46af2f5919694f55e6b5221e696abc776c10760bdb061d8589c2d4e358090abc5cb454ae16a3112b8c0846ac61dda952bc249c1876288c912bc5a8c60420b270f9382f6c18760ca7063d8221c45d2276917148d6024f2f09f70bbf85cb4791a16a30f518bc5c60420b27045382f6c14761ddb0ac38879c2c7e2e170b0e8ff0c43d61e30914bc28242d123a1704fb85dfc2e5a3c8d0b5187a8c462e2f178b6382f6c164e09530f718cc5e4196172e918bcc084164e08a705ed828ec3bb6158710f3858fc71c22e17989487e3c191a3a529d0bccb9c2e5a36e70b3b8f2342d461ea304c189f9c2d8e0bdb05938254c5fcf1ee31bf3c832c145d27e7981082c9c114e0bdb051d8776c2b0e21e704f78e38445ce31290b474879e193a1f5506218d66a6dcf2d670b518fb3457060b269973c2c3c74cd22e7844e8ed9c558e1d9104da834e418ea0c3d1d6c4839e2c860c43104d4bd9e2c4e376785ed8776c62513b679c70876443e1a0a75132a8938a5acf28c11b428a58468d53967844e87864681a1e590afc830f42f0a09bd06ae4e99e10020a09040483024136209490b408788418613867864e8329c2d4e0bdb061d8589c138e3d410f514ee9e1aa60bab052d88e9e5ef609149ed3c22741ab6175b04f985fcc1396171b1563825641ab20b67068c89b62754f0ce718ec8ab1c2fe617aa9e53c5da41ab12ca7844e8354c3c6616631ced4a29e10020a09062d8256c13e60c0b0f7987e2c2f1616890604820245a4f09b119544d49e113a0d5304e582f2c13e61ff3068d8356c3cb615d30fc985e4c2cc62227860983572784f0a09062d8596c13e617f30fc582c2c2f56161b0b448245418da15b9135d4af1e1aa615d306ad827cc17360c5b12e3c5d8c3f2539c786ac85da41002089d06ac8256416d20d19048c8a61a558f0bf30ee585c6c1ab2176914034d31e193a0b531aa3830cc7d7615c30f638271c2d461fdb061d825f41af60bfb0b7d88cac18b135478b53830ec138e3f010f518310c5ea53e478ae18baec17b616270b518fc043d8e09c70fed830ec17f616fb0f6c8c61a508f08010600825a416d208850b4087ec42c420d4095c3c2004113a0d5904ac82da42ed21719058c8a61e74760d5c98c3c570c14f12187850482c243c12208704d282454175617ab0ef985fcc11161d8b0ee58356416d2308786b48c60a410f2507048a82eac2f561df30bf985e6c3b96165b06ac87e4c1ad226069283c3294740e09f304e582e6c18b60d590fc98981e2ed217629d03c354c1a360d5b11c58574c1a3a2007052d8dbec2cb52807844e88cec1ab92007844e85e4c3f2617e31cfd826742ec6179b0fcd877cc2fe60d0b0bf58cbea73f7089d06ae85da41ab215cb0ee58dbee3be617f305f582c2c65f7307b053648bee168e20f504164b3ee1aba15d30b8d85fcc2eb528fb84708904261f7089d060d8bf6c2c352f7b8ed985e4a6ef715b9061849dee6f7216889dbdce8ac1ab52b7b8b2187aca66f70d530ae987d94134a09149abdc227412b2233b043e8e62a62f70d5304e582f2c13e61ff306ad8796c2ba617e30bc9489ee13861e729e3dc2da419220d590f1c8e1ee767215ca943dce54c60f70c8d1bd4481ee2bca0af90ae78fd6c3d4a1691049c828ac3be60d0b0ae582eac186209590adc8245263770bdb06538d2427d773f011c544baee19f61dfb180149aee14120d1d057685a242d220c309e5dc776c2c760bdb0f1d8589c3b8e3f010f51482ee113a09cb05e5827cc3fe60d1b0f2d885ac1ab9233b911d820027a770801044e8262c1396264b1eed8202418120d5906ae8348419823a3b8f8d85a041816080a911dc356412b20b690f8c85a024877089d0ff78247c63b21dab0bd58bf6e13e617f3068d8772c2cb60d5d12ed825627bb7089d062d8992c4bb7087d0bc94e76e1a3a0d5d15658306a43b7089d0fff8a98a5db70b2b0bdc4db6e141215f305f9877cc2fe60b2b062585a2416a20d65043c4e36e13861f22946dcb1ac193930db91c58347241b7335b05044fd6e14121f8b069585a241aca0b510fdc4cd6e3f1633c11eadc354c1ab615db0fd98574a72b71df304a54a56e16ca15d298adc28241aa609250b1c4b96e3ffe31629b2dc770c2cf1265b8f5c878e274b70ac50f628253a64b7160904ba82dd42b922b9a9a2dc770c3cf1245b84e1877b41a19285b8ae085dd260b70c9d05a985e8c18c61f049bcdc2a84194220409dcdc9a0c5b052b9b85a98207419660b6c9ecdc34ec2fc12d9b841a85ad26b37)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44a1848c825443c623fcd0edc522861a5a70a196b3882fc2d462cff1c545fc8615de158d2e9099c84145a206d0af759c8669de472185969b484194e386705ed8224c49c153218bb996904122a2b0d068d5748670061686b690c2cb4417e36a1147a8faeaca4315e5044e9f304dd821f1f0b798d3bc15de158d27e09f0843de6080b04f98302c13961dab0f8d82564122a0d5d068c82d3c15f27ec0b110c58ec5c022b7ebe10d1084e3822807068d827cc3b5641c0b210c5b1c3bb9442184008579415f20b4f156385fcc2c56172b107f85a04123209510edc53f062bca089d0fff82a748b8279c104f9834ac3b3669c1057c82d3c111a2ac70bb48330c2fe61fb90b1585f44147145c1aca09a702f38309cb0615893fad383176906ac9c7063b9617f30bd590706122a7ec1992f82cb4517d6ec18bb9824543b5617ab04f985fcc1a361dcb0b2d9a9044d8572c18404830241a420cc10b405f306145a48c10af2878b42c5a1f1f0577857bc2de650c10ac68e7ba918359410f0e8ea9aa18315e5044e877142f8a09af06178a9bc725e09cb0ae5827cc3be61eab068d8216c1556179b3aa082a7411d21613050287bc43f097541844e835741ac61719262087812b28308010af282be4169e2ac71ce385fcc13960b0b0b15827cc3c6220ff0f79825442d017a41aa2087bbab4832fc5044e5a906113a243b0f1e87e4aa4830d2d1a108c894794231bb05935b10642de089ca620c7bc41709744190ef88ba2a8830c8d0562857943e9a62810516981042de61e2d0f8f58106ff020aeea020c27646a497f81bdc08c1ec1a160b0b0ef985fcc14561dcb127f5ee06db02307b04008242c1a1609f30ef987bcc14565d81907f85a02db0315e5044e8c1ec12160b0b0b85827cc2fe61ff3069587aac1a361dcb0fd583574122a1f190bb9825643e3e1ebd04de82ee42f0a0b4f04d782be43b8a4700b140c5794113a0aef350092804c602307b0485827cc1a561eab068d8357411fa1dbd0f5e826f43e3e0bb90bc282cb469de0b4f04d782be48e030a930f2996c06164e1f272580c2f6c187616c71fef58c061002089d061e85f74ec025e01049882a442d021ef30af9827cc3be61f0b04c58272c1956168b1c118f3fabc030d0b0ef9828ac62b5760184008c1ec161617f30ee589ffc3cb16a0184b98b30a94036801183d8227412160b0b04f985fcc15160d1b0ec58772c1aba09590b8c87c646e956801840088ffc57fe1681183d82c2c2fe61dcb04ac89ffe12420d2110924affe19d20a911eee48ffe10021ef30af9827cc3be6090b0f858262c13960cab0b45824c43c6209591c1182a4412423cff85d88bd4259ff372d1f664d3fe3d7a0bb8927fc22742ed20d590bee858e241ff0b690648828e25eff17510b444ddfe1232168093bfc2cb43b7d3b7f8648834e256ff1ddb041d82f6c187616270b538e2a24aff0969172d4e5fe10020a091a5f8305c54fe0b310444824dc196e29de953fc28242bca0d53183f8789414ee1fef048f8d7bc3e3d307f8af28defc161e1fc51eef4defe157e15e5175f877142f8a086f04df8ae3461520d5b04f98262c5cde0b2e90dfc5a8c41ce1ea2975fc2ffc571a30a906ad8236c13e60c0b04c58592c756d34bf945f876fa497f16a3134087a8a517f1def121f882fe61be0b529f9fca4fc3d46162704938a58417b60c3b1a358329c3e4e355e9a9fce4fc102d253f9af585a02727f2e3f149fca30418861643104d85a8a5c7f1ea31a818589c52c2173505ed8591c3c193c3f8498832442d223fc2921fcdf7c707f0b270f9382f6c18763fdf86538249c6bc137df84a98794c63be162705ed8329c6d413ddf85fb8583c53ea2d8292efc818c3c0939df9c158acba53bf3b7b18544c77e49be0c9c90efc32743bb6163b1e5d82f6c3c76162705938771c2d460953146f8794a49bf16a30f518a37e1afa2c92986fc5b1c138e0bdb061d8589c164e16a715afc5a8c3d4609530f29822cc4a81355f864e82d4c12a61e530b718338c7a413e5f844e835a4681a2e5b0b6c85f745f45325f8af287ffc693e09ff064b87cdc181e161f0f2f87dfc3bfe30a915c685cb41ab608db04f98302c1316164b0fd08c67c2f8a20cb06574c67e3ffe32c9106583234195e0d3f0f7187d5412a608a7051d8561c49d1349f960f8279c2dae176f047782e7c10be0d5f046f8c2a42e5a0d5b046d827cc1816098b0b2587e84141215e5130f877142f8a1daf1d97858ba4c3f2d67154485a8c3d460c8d107385a7a583f0a090af28354c575e0c250f128249419ce1f57053b82fbc3fde091f0f8f85cb43f4239ef1af7c7f1469de0a8e9cf7cb59c2d461ea31f668260c164e0bdb0b638329c71521eef04c88c1ec4e7209389a77c5794113a1dc50be2826bc185e2a6f17378262c2b160b8b04f9877cc3fe61eab068d82aac179638231c978357442df09bd0ede85e125cdf08010604820243b62262a9537c22743de615f30405827cc3be60c0b04e5832ac13561f1b1c11835742e32095904de85e12575f089d1e1782974162e1f17049b82cdc183e1fbf0b4e876742dfe172d1b57c28242bca1fa116118213c68ee1dc50be2829bc3e5e382b159787bcc17e609f30bf98262c18963b2f944783022565f1fff1c9782bf419361e9b04f987fcc5f95392f8400825641ab20b191f17c7da42d012e2f8615828ac13e61df30f7987e2c2b1620ca9e17c2004141237cf059885cc4196e30a906ad827cc13161ff09be7c7e84679d27cf8400821842cc2168099e7c30042c1215e51727822c42d621f89042487e9c10ae16b70f44856dc61522b8d0b968356c11b609f306058262c2c9620cf0be28832c1aad20cf85a9820745ace16a30f518fb34164e172705ed87f6c2d8e0ca70ba382b1c715237cd06a682acc2ed92e4f844e8354c61ee1e5d0ad18768c1746169704cb82c7c12fe1e9d05ce82ffc2e5a3f0f04c58562c3b1609f30ef985fcc3de61f8b0f5582aac1616328f16b385a8c7d9a0b2705ed85b1c194e38a9183d82cfa651f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4b0b25827cc2fe60c0b062d85c6c11b617930fc98798cb4114b0986a98316c981209f304d28f172fa130c6d068e574262bca164329a8534262cca5ff0ba84c57942f4a0ce30f8251426e2a20914bc84c354c134a1ea50ae9829b4e721510985f185e4ac213095b2f048302c2f155e0995ab8a29adc134a312b18977c482622c4ab304c57942de6090306295682612c66a098ae985f8c1ab972098fb888102a413165b260485fcc155234e8ae04c770c19a23d2aa604c282418b6165b04f985fcc3f1617ab1ed08af02901315e51ce68c572a013084722988311a801316090b6482142bfe3091515c685eac74b22e6eabf8c300413aa15c105ba5efc618020ad9063c85f04739a2a02a9f8c58ec4a221e3b0ee3977c6193a1dfd3518537c6180216090af28327416a616270f138349c17b61fdb051d8776c2d760cfb0b2385b1c194e15fb0643835042c9209d916009f3c42d8609c30eee830cc2bd232ecbe78c30042bca0b53347885a541a2a086506199ba443fda331ab478c58242bca0c9d0b9c857a43bba0d35068687ca4165208d90fca55dc6180216090af28770c9ae2162705ed8776c2d761dfb06a0859242da216991a49535c619461dfd1d55555c62bca7271044a87a5458026931065382a9c2d4e09a70ee182f6c3fb60c3b0f1d8d1ac13f60bfb041d856ec197257311794825e2e4e358713718998c415461ea305ed8271c3b860c0304fd830ec413616fb2020561c6180215e5064e82d4c2c4e1e2705ed87f6c3bb616bb067d877ec2c8e16c7065382e9c177615fb05438311c3b4e533120589f2c43b8676b1065c827a42bd22f2906a08777465d609790efe82c542dca2a9b061985dd43d663a9b0b2687752ed6316090af282d4c1a2a1fa504328592418666e910ff6879cc179a0d0cbe58c3004193a0b5304ec9fd446a4a1f390619827a42bd209c30ff6835043bba0d350686502c61802573104ec9fd443e7216d11afe55cc6180216090af287b4413a20d410b24827a4c6a153318600857943e2a1695045c832e413b209e917948770c4755453185ed87f6c3c4e6e30b498cb004c46271318f538276414761efaa098c5a9c1876083b18255b8c62d8e0ca71600998c2ac6323eb0b13598c6193a0aa30f51879f4d4630c030eee528c63b8e1e3b0b1d8c12ac46315e50f4a8d06af8630c010b048327416a609d10f68859241a821f91065c87fa414421ddd05ba95384181a23a9061957f4619a2345ab7e8c354c13960bcb04f987fcc1ab61e5b0fc985e4c10260a130ae98598c417543d18af29954416a55dd1844e8354c3f26179304b18798c10260a13167d56746113a0d530f818320ce1a151d1843e83572c3a30ce30b82507462c120b530b5d8329cada266910b2455b4616a60ca705d3830cc3e26227ab568c28243f161f4b049485a22c5a32e2f257050b462c1215e5068a82e943ce61fed0b2455346185215ecb268c28ac2c561df30bf98296c3f3625c6b868c7cbc685a4ae11c3d83562fea316090af28589c3c4e0bdb0fed85aec19f615fb0b24827643f4a08b8b9a8cc3ece42153518bd28afaac6a31fa5065c50d4693221648bea8c329412295d5185318294adaa3098b04e582564bfc20d58b2a8c33cc3ee60c32bca8c354c2ba60d6304b28c232e2a3080105048354c1052168905a4826c41a3a16810bd9835c42bd9465184c58272c18b64251060483564180a1f92b128dd444794d42518f858262c63055c51864e82d4c1886164318415514614120d5315638e71ca92217f304e58572c611a162b04f9877cc2c660d390f9582aac129222cab3c8c272c18561dab0f2c92b842d720914b9c8c28241a36171b04f985fcc18360c4b307083472eb230a09068d85c6c13e617f30ed58312c5781499186198590c19c60d6d0f5950646413628dabf48c300413aa285ab748c2d4c2f760ca7045499a463fda0c32a348c327416a61ddd146d8880c138d7291868d85c6c3e3609f30bf98302c13160c4b04058832aa9230a0906a98ab1c7b4e17f30ae98312c2f560b6513bd58246193a1ddb0b1d82f6c3c7616270ee3877743ffa0c430f515ec462eca0928ad88c354c2ba60a6d04b282a941229631185048354c2ba60a6d0ed987d241229751185048354c139615cb0ee582f2c13e61df30bf987fcc1ab60beb0bd58586c3cb61f930bc98598c2ba615b30ed983474122a1f4905365c84614120d5304e58772c179620bb04f985fcc3fe6317b0ff585eac3cb617530fc98d49c12661e33048a83474ffc31e290af657f86e5820800b7f0c77cc15560a04bbf0c5a34e14157e1901685c72cfc32d8304e58772c13e617f30fc58356c2c364760b1f0c77cc2b160808bef0c77ccdbc15de18ad89d782dbc31f6b0bda5378618761f26baf0c977c181155e185a4829b2cbc3080104858262c12621f410604527861002090b04c5878c43c420808bf70c7c742e3a0a0906a9833b415da3c90b370cd3845f5546e184a9835342e4e6ae18fed85d1a95c30d6917d15cb8614121ef305f9827cc2fe6090b0625824c447c21e30aa70c590c1ada1774a270c282412621e3104488bdfa91c30a0906a98c2a4791560e184f685a2281c330a90f8e8c2a47522171ca7b0c28241aa60aad0b56824728ec330a93db0cebac3e395b6194fa83562d6c3090b11968a06ae6c30a0906a982a24184a0a250b1287894124a1f57053b85dbc17de1fef040f8247c1a3e0d090b848234c19a67a41056293982dcc30c910498539862bca089d329094c843e3e16f33f9082be4169e44610f79857cc13e61df304e5830ac165624ff10ed876f469fd446184009f284111a7ea1048a87874143a55a10500883fc16d20c2b0515827cc3be60a8b0f35827ac2bd6085b0ac58572c3cb22e5d0f0c82f543c2608090bb885e342d9955a1840085a04123209510edc834ac13e61f0b04c59e704610e2e5abf50c2004113a1dab05d585eac13e61df30bf9834ac14561dcb107f893fc2d0221db048c8d3faf9430801225085a0441fe0c9105158de041261) (ReplayFast.packedGroup 6 0xac30eee9106417ba17f910ed8a11c5cb95d398b048579416a65e392b0c82e942f4a5c19066785924186616650bf685c4c158644190bd7578e6125e0bf92fec82ae4a2320d690b468327416a60adf3e1c82d743d8608a30b5982d0af8730c9d0eee9336417ba2e5b10ed827cc5cba17cb06ad8572c2db21df3051585e6c95c217833ca857f66141216090667915642cca0d650b5e8224c2f5e39f30b228586411e22bb30b24827cc3c92394cb6ecc7df412061ffd1d7a827f4ff320ac50b6387b1c138e15c705ed87f6c18760a3b0b9d859ec13f60a070b8382c9c2b4e0d7b048385e9c137616fb0b538301ca9b2092f266c87de4a8b14cd98bf287f9489b154d9ab0c82764a73144d985048354c125e0bf922ac82ae41ad22ac706ac85fcc139615cb05e58312c3f96162b0bd585d6c13e61df30ff985b643e560aab05c592b8458c616890f3285d94611a16330ae951566199e739934ac565663e260a44b4acc59942f5d4959864e8254c3ca616e311a05056672661ddb041d858ec17b60c3b0f1d8589c62a5465984fd857ec17b61fdb065385c9c6d4152598400832941ad229f515c68fe346aba6e610b40551661ad25b60b22cca7d4571a392ebc2cc30ccb0b317133b445a1661216170b04f987fcc1ab61fab137a5fe6658220c9cafccc200412621e3104a895e6619221680b3ccc579416a60ce50549830cc11c60a52b9ccc2a4c971153998b048579416a61ee3052985c4c15260c330bfc974242f4a75090b8287e5419921fb11295831446a4a0818bf4cc7ec412d2164906a0835647bba17c90b108272c13e67018b54cc25943cca7c98b94cc202c2e320c0b0f8d83572f9330a0904e58772c13e617f30fc587fac1616161b0b44878c412621749380c82c741aa215ecbf8cc5a443c620a290b4453c662f820d40bb8cc2004571a29f506ac825643ed2377eb58cc329453ea2b86b98cc59b411c62b7ab18cc58242bca1ee506728de0ada3316090af282d4ca2320d150b7282b941866164904718790c4cb151198b048579416a61f950fd2821942c9226630619558662bca0b530f719c8643f2a5c190bd28f972e43316090af28345460854219946e87ec42e995c198b048579416a61f9505d285e94639544198600823c4185a36cb0ed08aa82e0330801050487bcc3f16253ebff4c2634dc115fe98b469c9c43f2217912bb855fa63b1a4a31214451fa615260a52bdf4c57946e5624ab068a823944f0553e9bd348774487d3160905a9923a4135a1dad05d682f4c2bb209df2f748f2343d4616a32db482f6c168e0c272eb482d0abdd30c010faa933a417b616c721748789c3fb61f3b062385d1c1aea094d0ae09002285d31ea30b518879c65d23020a674c30042d0e084705a38da6c1aea094d0fe08350291d350e913b4999a2a1d334770b7791da417b616c7112b8349c14760a7b06438b8a28ed3087b0b838b8a2b6d30c9d046385b1c794217270fed85d1cead25d69864e85cf43e7a224cbab4c77741afa0b7d1782515a6d2d21f8f18948277ad2d376691894999a2e2d30a0906a982ab43d5a0a3f04c88a1eadcd308ab0b558ec32ecd3168f1a3b559a63b8616a2b334c5bbc68ed466984f98ae2af4d31ddb0b1d82f6c3c76162705938771c70894269860d9d2242c355c69a83485792d8d31fe5060a8c2a4571a0d5b046d827cc1816098b2434c592c41957069854982912a0d309f93a20581a62c120b5304d6876b42e5e1ee323705dea618020c9d0b2a879543c5e16b50f718561c560a0952a9d4cba841a3963a98b0482d4c1a4a1725051787b8c660975a98af28327416a617a3063185d742d5e66a904a995ca43b4a1727040c87f6c3cf56ea9843c834641a2609a5106d59aa6193a0b530bd185abc60b63d0504a95caa6193a0b530541859bc3e460a930493937843ca574a99a1085a8aa953377b0f2c592a6113a0ca51afa982a453ea0d191ce387f741ab960a99a06835a4194a1df9048a858147f460baaab94c7b8c12a63d0504425eca610020c091b1582022965343290f0d87fcc2e167928a194d54a4191a290d24705b4a63e3a171d0fd688da2aa531f8b04f98242cf2530c8d1d96564a62bca1dc51306882fc6d0a3490b094c786c91c141298b968579416a61e8d0b5a85a1c3d0e09870ac382f6c3fb60c3b051d8329c2e8e0a2704938229cf05209950b7c8254c11c60c3305a18e36af0530b530f5185a8c43063680b814c5c6c2cb65bc8b014c5aec137615bb05ed830ec3c76162704e38269c589547c9841d8d54c4a215bc9ad2087e4ad7931fff0edc85ee416ca0cc2b1e4c7764177143c984d285e0c3e655dc986ac8256419d2377ebae4c770cae920cd11b2d877ec17f617fb05ed87f6c3c76162705c38251c6a5a15b50f9a87832ed930d61286455b26113a0d53068d8356cd4115ac986a987bcc17e609f30bf9876ac3bd60c1b062d85d6c3f2617930b318574cc62215b3068e563262bca1e9516008e06c2e7150c98fbc9bd242fe60c4b1ed09dd22de93171b2d208ab1aee935b89272455d262bca089516008e20c14f15b498504822741aa62ac7187d9c844570e17f31abd856ac2f5617eb0bad83574f2120d1b058d8245413e61df3062d8ee9c3f2615d319bd878a4594d4e49844e9292461f672111abd835741a3609f31e9d52926b4820d1b058d85c6c3e3609f30ef985fcc1816098b0ef58306c10360c4b0bad8202c181208093c849c544a64140498b48830c412a209b92ec053e26558e17f306258f684b71273511ce356e2619fa6250b5c4c78ccc6214b898600829142c8a0ba1042c50e2614127d89aaf083022bb130a0906a98574c3c6654d1068e596261aa60c5b0b2d94824981209f30bf982d941aca1feb06ad8586c2bda7d090ae95da2613862532ab44c2004113a098b0665830ac18120d390660830f42dd16289925f82d4a85132b7f18255f226122a2b8d0ed585eace91309f30bf987e2c3b1620cabc44c2de49a11588985e082062d11309a50f52829b461b55089844e8354c3f16))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c70fe38769c3d6608433c6257156d0b23c3eb62ac24c467520a911fe1551562d7216d8b22ac5fccde914455844e969044d8670290bc982564a0ab1e3d28e85815613161d8b3fcac27cc2fe61f8b27cac586cf6c1779586a99c254107e2f0b0bb98e6acb12a09f3054587e2c1a360d5b2d209fa542b161d8b0bc5877cc2fe60c0b05f585eac2c36095b0f8e923842f266b890fc95fa5610020809060491254b52a168106609f254dfa226c2ad4ac200414120a71069085a2412b20b4918165f25610020a090500833042ee226c3061495f82892b08012f8a82822b12b6d5110558a26cb48170958af28564c9e2a17af0ee29e492be2b2b57169385a229e2b15e5229282c54192a17c504979a054194a4b1584009916453ea2b8d3f0a827cc13160cab0ed593054122a1db1185485a0416b60b190ef987964576609ab04029b102fc2b08010f558356c61527c89048a82eac2f561df30bf982aac3b164c150ed887bc42d020b190f2c8201417094c15840082fc412e216810fb487964130a0a04b40ac28241aa61de50ff2825943cca166506679c194bbca16890ad890f94181220ab0ec5827cc2fe60d5b0b0d8f6042ba543e585169ab942dbd5de58400822743f16084b0625827cc3be617f304c58272c195609ab05f9822acda4a2a2310ed8b96c3b7a09bd0fb485a0412e20bf1040282112d5cb08010b0482d4c3c9215b10b2497d948aca16c70f6382f6c3fb615a70bd38998c8b4a0c3306ad828cce63209f314a69359415bd5f6584008354c16a616270f1382f6c3fb60ba70ed38998c18660a33398c8574c529a0adf06ad827cc9acb098b0f2582fc44b96262aa2b2c2274193a0d5305a99119413e60d1b06ad8574c14660c6d061985c4c2b8617ed0451879cc13060ba705ed82c9c10a631b30531877743e6616bd0b6d835742fe608e90b558341288cb098b04e582fc42b0a0d690f2c5c19610020a090b5d87aec13760bdb0fed830ec164e17a704e39c6942d1215b122d28356c2eb609f30bf98262c19561dab05f9822ac17e22c6304b88f8ba8b4b0d5305a98574c14667858a4d2c5c34f14971a5864e8354c16a61f8b06258592c13e617f306058262c13960cab05f9822ac11b62e6f36928a88c2ba60a2d10ed828cc2dbe16bd0619877742e260ae304295e296681a0ccf2b348589c3c4e0bdb0fed90296174e1da72cfc85b7ade4b1f7d3fcc85b1c3d8e0bdb0fed8569c2f4e6d2504e5827cc1ab616df1854967e4d5326b18b692c22741ab209591c97823a4e531452585629e4962bca0cf93ec2829941a2a1f152fa29fe64ab0a4cc53b1295314110d7625844e96f1417ba6825066785b7c1a5a53e93ebc8242c1616685904f985fcc1a560d1b0ee583574738e2e5d068c87af4c79168258b048579416a60ae50b7285924186608430fb185b7c1a5a096d1b5087acc47fa1726ade2c32743bba16bd2e6285b7c1a5a36a1059385c9c17b61fdb0ffd87f1c174e1e7b0b038769c1002089d3d628333cfaf2090b0585827cc2fe61ef3068d8772c1aba52c52ee45eb162bca08e5368c85ebc2ff25b84a962df5e4161617f30ee596312b98b16df3662c34b4a7d14cc5a2c28249ca98b0c3b0f93996146d4178c58eee96316113a16bd044985b0c3c6a21db0bbe830f454b15f458b6387b1c138e15c705ed87f6c18760a3b0b3d8281c2c4e0b270ad382c1c3c8e09bb0bc38301cbf0a170d23228582416a620bf0f5185a8c2ce60c330b21822cc2b6a0c530549877342b9a160d0ee185ca413c946458fbe8323415be704504e58a7d413e61f8b06ad9f1161412160906a982d4c194a09a50f52824bc2ba6168904d985f2486a170458af28ae1c738e17af04728333abf0b43850ffe85b7c1a5a67990bd785fe42bb25b85a92c824bc3dc61f0529c2c5c143f620818a1c2cb7ac2dbd7d85bcc2826ec187609c73fcc95616790a6585869685b7a8b0b170d16255e61683f21f7d0ffe827f4ff3216c70f638271c2b8e1dc705ed87f6c18760a3b0f1d85cec2cf609fb050385c1c164e15a706bd82fec120e1e470bd385bec2f0e0c070b1d87aa43f4216df069685794158a7f050fca82294dbb17f058600858242bca0b530b4a894acb3f2750529cc87b8c3db20a530b8982a4c186617f90f219d4242e0a48093f4c5d416125e0bf93a028208c3c46160905a985a34b0b20adf0ada830cc146608e324048294c2c920a930be482ca41a5217af14a682c34725e09350ee5831642fe6097905859e4a4199d7405865296fe4900a1e310b2892fe43b86352aa402c227412160d0b05859a16413e61df30bf987cac1a360aab0ee582564544651f8adfcc333c8ab27718a5fcc300416a6585906198238ce6321e4324048a36c3b8609d9045c88a34431979f99c7188c6ab3f30b53064682b7ce3f373193c2c547e64f960d5cb0fcc770c14f141f98b6f834b453c2342119128f284a7d24659059385c9c3e4e170d05ed87f6c187617bb04bd833ec3ff61e07046382e9c2c0e0a870ba38289c3b4e08872cbc824bc17f208c50f5487e84daf20ab90ee18228ce6f209831e95835a4194a16511ea1878c2e6f30c9d05a9896344d6608a2bebcde4a4baf3168d056f5b5e6199e5fd91a068d7d42f5e161905498e7cab2f31ee3056285aa41ac215e5303c87794dcf216952e9c5b9e616a65db905048354cc8f20ccf39708599416ca0d652fcc85ebc121609f30fc58356c2d1215d30f24828cc83a16479864e82ae497721ddd1e0182b7c65161dc312b0581e62bca0c9d3c5c85a54db727db925dc877743b8608a33df4822f43f620c84a5dcc7b0cf7d22ebb0fd882e6456b97db985a9976e69b727858b6dcd56e4199d4db98f2189c6c114555b98504858241aa60b53397097e6412160d0b0b859a16413e61df30ff983054134a1ea50fc58356c17d61e1b11c585a242ba60b1d0be4826cc2f5a0a6d0b24830cc61f242190eda8cf34108615d4bc5cc58242bca0c9d05a987e54ac325c19045282e942f4a0ccf14fa8ae342c920c331ce385fb42e26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x726d85bd9e6343ef5626d860083274d0da16550f2a87e7c153e546d8acf824b488db16b53c36c5a1cf31a0986b436deeb4f95a67ad068b927343d8a0b45056285dfc197e7bcd0b96915a2cf5b622135569fab2f75b09df10df8589c3c4e0bdb0fed8781c194e16072ad685f9ce05a46ad34d6556b6180216090458832c4156260acb4d6dc0b42b1e0ac53bca546b618b67f950b2d506b610720914bf56d5ab49d5a0b37189453ab6f95a562cbb56dd8b4109d56adbd5699ab674b649cca356dd8b42c9d7aada31691c82b55b092d10365aab6939a0b450f6291c84172d62ad8ee58596c88a97cad86008582411620cb1055882124437e16270f1382f6c3fb61e0706538581cc15b15e505a992734168a1ec5066287d142b6e0d570bab9ecb6ea120c33067287c4c2c89732d84008300414121609068885c44102e600d0f18824c4765a33a9054885d9c2d021dc31a96879442c4e168905ed9c1342c8e1f6d04865d8b6158a49ccab16d10b4f45a462d85a292732f45b160905a99c734164a1f250f46877bcd85a09ef300694f32d85b1f55049687f542d6a37670b43510b6163e41ccbc16c9da4115a21deb416c5cb4a7d1482d9e6582e4ae05b15e50aef8327ccf9a0b450ae282f142eee17af1737824bacf9b16ef04ef9d732f79b1ddb304882f6c2d8616270b5154f363c6216512ee697e642e9d5dcd8ee1879e455a616a2bae6d97342fbe71ccb2e6c57942de61777064f9ec34939b38e315a15c736c39a41cd0bbb58736bd9a41cd8f469fb36a7e23128af66d4034e59a170b0ff98786c3e3a0adf3c7a85b7c91427b0d12965cb363c6209310b2887c4415be08010af29dd342d1a21bf3da697e64192216270fc58333c2d020bdb04f98770c93c23d2b0fa2823942f5d774db9a682b7aae9b0d1b174585c6a8e9b6d4d0ae75ed361412093131a68f782969b168d2ab85cd362d1a09432ab858d3610021e31049887944af316d4db97097e6412160d0b04f9877cc7eb60a2b12cc5a53613967f950ee55c536174e1da71bac5853616a616c70f638271c17b61fdb061d8569c2f4e16a738fc5e93616f608fb05ed828ec194e08a73126c2d4c1a5a31c0be26c2a4c2d1a4b8cb626d28c4bbe14c4dac4483002e89b0b530b638271c17b60c3b0b1385a9c75021ea2b826c7e2c2c9609f306058306c11b630a90b8e53e363d321ec3056c8bbf45d75478d8f8e8e6ac84d15b8d85bd8e6a43ef54b8d90df996342c4e0c5305ed8338c4e955d8d86ad8236c13e60c0b0b25882aacb1b0b270f939e63617b60c3b06538249cc511718d85a98231c194e215d06195fa362e4e2d0506425ba362e3a466904c55da3613e617f30fc58356c2c3640e0ad46c7de43cb16a8d86468e38c6f51728d84f985fcc3f160d5b0b0d92382b91b089d06ae82d8c137a1ebd3c46912363f5a43c8bc46c354c2ba616ed1ead5223612c61e632b64542363de60bf304f985fcc18360c4b0bad92382ee1b0be70f6f8575cb61a7b0d8f62820fab61b32d31c7192c3611f2093104c882b7ac61b15e5063289962fa1b080105048272c3b960bcb04f985fcc3fe61f8b0b0d82e2c9ec25e0d3f068302416622190bf06db8342e395e0d8f8e9b8369ec2177304db8cb4aac1b0c9d05a987a4c1afa0c332e848590c3b4e2aad0451588362cda164315015f03649d60c00ae06c201c1a0e2dfca606c23e45985740d86b982dcc3fca0c150b0a97152b01b25eb147585a02901b1f2d20ac5c036672237a8a806cdea4c01b090b0b85827cc3fe61f8b06ad984a2efeb1d9f154455fd63d42177cb3fac2f9c15de17df0aef87b7c2bae16a9069694bd2c7eb1fe5060a858543c2a30a915c68356c11b609f306058262cb3eb164b34fac2024892a0c08b8fac599495ea098b0ac58762c13e61df30bf982fac2f56161b344482452f5eb0ca53c4456bd62f5e166515c652bd63e8a0b71040454bd653c253e9182585c343f4274f51bd4975e2e9eb090b3c7a827cc7a5a5f74bc7ac242c2e1609f30ff987e2c1ab61e1b0b469238415bd5f7596f58f284791a3c85059385c9c3e4e0bdb0fed830ec194e1f3b05dd8581c150e17470ed38221c2bb21fa10bbb8327c11f2517506678aff41306168d1b85545d6141216090af29f5e412160d0b0b85827cc3be61ff30fc58356c12960a2b0bcd82b6c3f566fb50452820543bca09a5065287a94f88a092f2ada85a243dc617ad0be4956e44b6616490f8a82944bf6b17b105e45bed6db6a0be50fa2857c42f5e0a930b468282415be274b04c88ce941466238b0b4482d44d5a16db586a982454936a295aaadac242c2e1609f30ff988e2c3c360b1ca4dac354c16a61753051982dcc18666d350fd682694141244b50f04857946752090b0b859a16471c609f30ff9829945e161feb06ad8786c3f8a16df04e191752896b7b35183d5e2d6141209310f188ea0cf86a0a290b4487e2c109609f30ef98306c10361f1d058e858b42bd97b3585048242c2e16685904f987fcc3f161e1b0b44878a416396d35856f93b5412621e3104e1826942d220a090af29f0d4145216890fc58312c2c9609f30bf98302c18360bf3046d9c8d4cbc22f0b0fe2900d42dbd72358400857942d0256d524f05f0d610020a09048a8ae343b5617ab04f985fcc3f161d8b0b4487f243ca20bf10fa085a02806b0801050482994145216890fc58212c18960a4b04f9877cc2fe61ff306158206c17e6082b22ea9fb541182168124f0828b42d1a53e8a2eac2c743e3a0a2d0b16857b45bd636a118f48a3e4164d7ed586a9834ccbf323142a76ac579471c656d585168bc2c3f8a77e10b6f56b56141215e505a982964ef2a1715054a8265415f20ccf397097e6412160b0b0b85827cc2fe61ff30fc587cac1a360d5b0ee58ab1cde921e1b1854820fccaaa0a3304d2830ccd0b20d650b3285a242f5e1e49063687c4c3e3a0a2d0f2982c9c17b641d0b2aac32741aa60b530ae9826cc16ca0c33342c992a43d4a092f11c58338c2e3a0b1d051685eb412a60b270b9382f6c3fb6) (ReplayFast.packedGroup 6 0x76891f238264c698d47438f24858242bca0b531f808200c2d8e1ec704e382f6c3fb60c3b0ad38791c2f4e09bb0bc385a9c2c922c010fa687f5417da7c432521828cc2b4a209b0619834343dca768904e882f8c3e9e65890bc95290e16a674430b178af1cba122f84be21c5a7c2b6a160d0b289e20ae8870d530ad882a941812098b0ec585e2c13e617f306058356c2f56095b11d38574adf070c9f0f468aa24191a169f23c1c7d54f7073ffd35c156e0e3cc65de0b5c1c24b449d14b8396009c4c4b191538385048354c3ffe088d190d8e38cc0aa7ced34a6946b4181208090bf98252474220c8b0f45822ac2d56169b05d887e2c10960a4b0b259c13413e61df30ff98302c2dda0c2b0ed58306c3c16081b04158236c2ba61f1d14d88798c2dfa1f92bc41c3234c01a1e30b441c79c456ae0aed04c58d5843d99408384e1877b413261e72b781ddd74580277038b53830ec107622e8a381d1f2445d17b03a3be98c0c2cee1ef704fb90ff415ed630385048354ce2060aad0b56830dc3b3e0bbf0b3f85e3c16fe0d6137a485dcca7517103bf0185a3c3f1e43fd05c75f80eb40608ef05cf90ff4133d76038f2c876e417b21dd9342c830c2b4070d613bfe876d4bffa5c030bb98227c2efe5802ae01d100c3f7e097f0bbf8273cc5fa7748a201da00c113e5803a1fe876fad0071f7520019dd24163e43fd04df5000e183e43fd055f57ff611ae0a3721fe87f5aeffb7bfd04db82f5c2ee6517cbdfed4ff4191a32d3302a8862c939953fd8f9f85dcccaf943fd84969bbf2fbfb0801050485c043e020c11050882c5c2d2e1d9704b385dcc1ac20c31048582c2c13e617f3068d98ab2ddfb5cfd247e85b5c2ede085f06af87a3c1ac27a7d0b4f9cbf660f60c8d300658bf6111a1f5135b0878c2b9fb0801044e87ea414ee1db706b08ca0cfa1a0c8d3d3e823da91fb577d04db85bfc17fe1f1f04a787f3c1ac24b293d3e87cfaaefb17732dbe91df6151e0d6139b056df6c6fa0a5706b09e9f4a2fa0bd6b1bede9f486fb657d0646945f41ac2084f0b27942344f9d657d8ec782cfc3c7e597d86b0929f4b712088d2724545f610020a090646929f41662700d0604539f63b1e084f0b278295c75a6500cbd3ec7d543faa591d0b5a529f6431660553676549f62bca0a2d156c8d37449ba38dd10a195374bb7a7dbd383e835e4172a1ef936de8fe0ae0fb607d0aec901f2c0fb3fad38ae501f62bca08f923e48c4a47f066dbd05798b004194e0bdb0b438309c3faa22ed0b5a82b54168543bd97908c1eafb7b1e2d044f576f63c5a177eb6dec2b14d9ba23430f168227c2efe09b70b7f82ffc3e3e16a9281e8fd641ac20a09044e8354cd7da0991183d8242c1a160b0b0b85827cc3be617f30ff987bcc3f161f4b0be5834ac3e561eab0f35835ac2dd60d1b042d8356c14160a2b053587dac2f360adb0ee58ab1c3f561e1b2d1e826d45ef21fd5188e82c742f5a086d0fd685a242ba61765048a82294194a2f83309e8e5e472ce09293754829c43d7a3b45041e83572c27b0b530fe78d4b42c4e1e2705ed87f6c194e1da706198f0cc61f15a3d8400828241aa6350514ee85b644bba15d30b7682c7410da3e430b4485a0467fa1765199282da4b91a1ef11bd1540f6100215e5044e82be47eb21fcf06b0826447a32307b39709afb465ba090b068582c2c2e16397904f9877cc2fe61ff313ec8b0641a561f2b0f55835ac1a36085b04a5828ac14d61f6b0bcd82b6c3b962ac70fd5826d46b4a2f79192c8e59c122a6ad114229baa414e21ebd0b408ed1416aa0d5cb66ec78b4113e177f38ae553763c5a15b6b26ec78b4172d44dd8af28265413f268dda3ae85f8291bb15e52e9082654bc3960dd8af285f143dc653e904a982a54fd19775d8af2827e4c44222e8a3aec24ecea3a0b3aadaec2a4c3ca60b2705ed825ec5c56222aa1aec317414ba5c1caeaec200414120b310b9887cc412ae0a5705f8832941ad26fe10ac55c576973a1fd523ce87d5419aa08d52b2e8285c106e459cab2ec30042c1215e5064e886fc8e4216270f138249c162a0c950fe2877142f8a0bdb0fed830ec12f61dfb0b6387f1c3cf615fb069d87774183216c319a085a843f3217e1165597f4416225c08a3cec57949c3a16b504ca97482973b15e5156c8c1b42d0e1e8704c39748417b61fdb061d85c54152a411ca2cec57941af21715054a826543df20af9143087aa4b13a16c704e382f6c18760b270b538794cf13a614d05c78fd7415261fa112b188774a93a0abf0b67821bc681a0b2eaa4ec339ce6c1649d86739cd84151d789db0a6822fab13b0c01064e9387419aa08d50b9a835043bba16a10b618224c46c5771db97082f3aae3b0c01064e87f542d6a0cd5046a88e443bba16a10b618cd02863b574d34a6946b4f9da17f326765d47617b60a3b0b63881328a3b3891302a92732b23b16870f438261c17b61fdb061d904762d8e38d8bf0ec7d549c395e1d8b438f6b46c314e1d8fea85ad4ac3b16871ed68cb628c3b53ed04b9835cc16e617730ff2830542c2a6c1d25f6970769bda15e4b60ec5794113a1fff25f682be4e81a1e9d05ce8593c179e5f99068582c2c2e161df30bf987fcc17d61d8b0b4d8786c87120afd1c6482472d7db0bff3a0652fb664be277f1cbf54fb62bca60553b5699ab4ebda16f33a76537b615f279ecbaf6c5794172a1715054a947b2f3db089d06a987c0c11060c8323a6547b6cd5a52ed048585c2c13e61ff30fc58786c2e3a27d12376c2e3c3eaa172d0fea9853465b216b4a976d2734158a634d1c745f3b618964f94ae76d1f2462516ced8f629273299db16c5222a5d3b6193a676d04bb833bc2e3e16ef0ac6877bc3eaa1fd5049685ad42d0e098705ed830ec2d8e0927184259db62d1a0c9d05a9959b42f461fa3043187f7c92da170b0ff9856fc3c36092d0faa87f543e3a16b50bd687a1cd5c21e4ca4b6d39b4124e0c3b0f93927343d8a0b45062985ffa9cdb352d2fcc85f3aacdb626d0efb87ddc2dee092d0faa87f5488d9))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83eb205d402c2b26177338055602ea8a21688b405d3e24b7125b48b805cbc2cee91500b841f98fcc85e67f9904e3830ec2d4e7924bbf9c28241aa60b6506b28574c2d120a333b318260c429553f38b169a7d2c7e715e5058a832543b8a17c50bd7824bc2dbe614d3fcc886fc2c4e0bdb065392694b5a951f384e58572c3b960bcb04f9877cc2fe61ff30f7987e2c3fd60beb0b0d82e2cd1120c0904049c54453e942f3ae79886faf9e75a413959573ce2c4e0bdb06539e492e9e715e50aca82c54192a59b32639833e4f6c65473301491f24b482083f0be287714125e17af1c15971cc437e16270f1382f6c3fb60cfb0efd85b1c194e0ba70afd8311c94e60943363982004180216090ee19f0c412f216190f2c825a43ed20cb90fc885e442c920d410be485884174216813748828cc52994a738f6c835a4681a5a8d066785864c3f15c73b99982b7ad8e7340d0667531ce3efa0cf92a39c20042bca089d3dd9820fce566092f04e285ebcdfa20d5904ac98d8c16321719062d8357413e60ce916965eece2bca17c50ee2824bc2f5e382b369258ece194a322b06b49f2241aba1e590f3285a14bbca1fdd2ef085a22b3670a090af28346c2e361f1b3948827cc2fe60c0b04978262c1896080b04e2820242f5e16713d9485a229567088d3cfc5cace113a0d531e659ca442f261f9304b18798c1aba087d0bf18b92c2ba578b3852c9ffa42bca603305a282c543f8a15c505e2820fc2f5e092f0bb98f32ce5225dd10fbe85b7ce6666d33056f5ccce191a508d300691e34bdc66e8d17375b4ce2d1a21bf047c8589c3c4e0bdb0fed833ec3bf616c70fe38329c174e17c7044e8327472b27c330eee85af42d861e3506ae8258c17260be30bbe87a64199e4233865293422f867089d05ee87b541aba09bd05c98298c157a15e905ac87b64194a788930fc8333ac06771e325e9858543d8a1f450662820fc699217af04979af4cf89a0adeb5e9c3234d5c54bd3b6e985dcc7122083f1a6485b7c2e1a6cc4b6e9c2824fca61f7d1a64977c418061dfd0b6387b1c138e15c705ed87f6c18760a3b05038569c17f617a704dd85bec2d4e0c072aa982b7c2d1a08f93c69824bc799643e30bc987e4c3c12488d0f31827cc46d24722bc69c2d4c2dbe5d09061990644413609b304a187b64daa60ccf3ea985ebce3ea1ded31a985e4c3f260be3053190b44c6321e72b1a9d96243d4a4b08bea9c579419ca4082b6a9c57942dca1f5918c35554e1aa60c8d28469803464965ee30b8e87c74da5217930ad98e382fca76e533171820fadca71593332982b7c191a770cb329c76d42d1a21bf3936980a42c4e1e2704938349c17b61fdb061d828ec19f61dfb0ffd8781c2d8e1fc7065382e9c2c0e0c470be38769c1a760c873af187b6411f25e930f7982fcc13e617f304c58312c2eb60c0904049c64c125e16df06a982d4cba120c3304d98270c2ba64d133c4982694b5ea0cceb8c9c2824194a7c890ad8820a42d115e938b0485794193a0b530b6f9244cba120c3304e19e24c2ff24b13068a87b9418e663190b248778c2f621ddd0582878d42eb2177cbc49c3274a1260ad92b89856647a8150938600832742eb20be90ef4877744722560d2bfa55c4e193a0ad904cc8566459d6309b0eee52c4e193a39590ef688ea43bba1ed50ef182fa415794d138600858242bca388b0b728c61cf81a6a130f3c5244e1802160905fc824bc7996426906529f22414ca421306678770cc3f25dcd1b959a84e2eb209d11cac85704f7e21648a109c20049a120d6505b285ebc8fc609f304c583024101220cb0ed8831c41096164b0b40859143be60c0b06b882f8c103608db2ec482e4a8fc70a0906a987e2c3e560d5b0b44877e4b70615d2a1f1c28243f2650890f319d10c2d1175e386009dd3412865fe90fc8857043fc20ca126f85c78e111a389135718e6ac11f2451caf71c20041436161b18b4877cc2fe6704d04458762cb0196ae3850a87b14431634c930e658b8ecfea16dea171debd42f5d7ce38fbc9dd22b9c7636304ac5b38e113a0d53308487e4c2f260c130ff1835742cc615d306ad85d6c11b609f30bf98302c13160bf32cfa5dd8e113a0c3d127f951543cb17b638b8692d8ab6c708f70ac685dda96c71e8d0b469e3d496196363844e87e4ca0aa1792aeb1c2004113a085504ae8779c13ae0b7704778767c173e085f062f8357c16be09010580826742f3a6a62a731cd26c580176638f5285a444b325b23048a5e98e2bca08253c165a98e2bca16f126518237c2de661a306b982dcc3fca0c1518548356c11b609f306058262c2c960c09040487ac4ff46170d1c485fe8e141215e5064f8780ccb4616890fe4859c43b5e0b2d0ee282a4cb8d2561d0f2982c9cf1060bdb0b4f9368e2d8e1fc7065395c72cb4715e50ad88267c2c5e172d192f983743df241a2b0d1c9084fd4541a392bf87a3afd470c9f0f0198a8c133d4ea38485876ac5cb641ad061851a8e437e162705ed85b1c3f8e0ca72951c2cb4ae3962a38b969728cd51a169eae51c7d5491ba6b82a651c57942b26177304cf9a08c172a1715054a87be415f21e8f0fa794e0c193e1e8d354685a7c3eaa6b233391c7df487f947238ef58306c65955b2384dc830c2d64743fd0b0482d4c12460c231f8085b1c3d8e09c705ed87f6c187608470ad385e9c137616a731119c88c3c921ea525218592414660c330ff6879cc17c617930f2d99624784e1ff305e582562e4470a09137e91942c44716090be482d441aca164910c3879b43c3617750ff987c442e160c30b411dbe0c3efa2421064f8340c7e0208030afe87a3c2d8e1ec704e38771c17b61fdb061d878ec2c4e15a7045d8791c2f4e09bb0bc385a9c2c762c010504858241aa60b530fba91d0c8ca209f30fc587cac1ab616890be4859243faa64c30ee9828cc2ba61765316185a7c191a38e3302a8ed42c5875d090b2191a442c5e630d0ee18298cc1521f4eb261c30042bca0b5320c88826c1866245b10b6856d4128622e90650857442dca) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c711a0820b2a477158d38ae588eee522382b241d85634106e15e50b968833c3b8a1757369282824c766089ca41dde82c2fad703b860083274c5b616550f2a8255417021f5d2ded82a7c8252159ea3edc32941ad251daadedc2a7c2b1a0ca506b49476c145a16b50acf85a1c3d0e098705ed87f6c18760cbb0ba38249c599a16a304719c632a3b7089d39488e0ac5c5e322b3e448b6ac1ab21fdd3bb185f2c3f9609f30bf98262c17e62e6f373458b6e2bb27cdaa16dc7f74dab57cdb8fba9a96ce9b61e8d3bc55d36e2bca4fcb3bc591c0ca6b60a2d37ad94fa4162a1dc534ad9846c3f5e340d05675bd6e1aa60c3f064695d6e60f60991350d8329464663d1925adc574c16ca6858a9addca447056555b312d83234187d6d5bb7349dd8c2fe61fcaaaadc57942e5a53e90ee29cbf4ccb5695b86008770c6a5a162705ed825ec3bf6372b175d8e40c2f822d9b062c5996e1412089d0fd798eccda496a5b8b4693f2cef166f0323515896e7356451ca12dc5c3c19be0b97041f87a34df9672911c158b8bc88562f5910df8589c17b60cfb0efd85764113a1ed90652835a468565a8d3e44835742c320a65127f987e42d721fcea9cdc356c2eb608db04f985fcc1816098b05f9921a2ab370b8d23815966e3c5a642aa2cdc2a4c2b0e2b050f295a66e16a634210b518570c2ce61fb70522831dc2cca4b14a74dc2e345b6e16a3254d9dc0c16a60c330b8998a6a95371dc70f1d858ec45d1629b9be68214c6b6e0b26ae4dc2004141208110608828443c2216011611828c412ce0d0b0585833e43be617f313f1829ac3ed61dcb04c18938c2f6a17ad0af287a349f961fd535c194fa43d460ad5064a8789c4e3a1fdb0471880e2aa3744eb16119a46c7736591ba1de8772ad237611b26159423411f249ccb08dd6c04d835411b86a98a1f4cf967f2b05b187bc4fb56448d0ae95186e10da1e9117bc82c72d4370d530ba987eb42d4a7c1b19d49e2d2f8370d0b1cad9d06ad8374f6b047c9106ae8371fad0b528e88cf669441b8600858242bca0c9d05a987a34c0524fcb23e48b6743faa6b8329f482b542daa1595058a832544e3a0d4105198238c2c420ca1042982f8c11261ddd0b6387b1c138e35ad05ed87f6c187617430ee185cec3b7616270fdd8791c2f0e0a510f519c8242b6a0ab30b24858343c920bc90fb687ac460f6090b3675827cc41b61f0eb675c242c13e620db19ae8c68c1a9d44eb860087a042f0260eb0bf0824ec96020d3ab075c57943f8a342116f58bcb479414f6b8af287b8c2f8a0952b3b5cb08c3b6d476b84008227418aa0a5504ae8279c3bce16d704ce85e74ead60d61161187a3aead70a0906a987ffc58461e8f067c8c1ec1322090b068582c2c2e163e2d04f9877cc2fe61ff30fd6821b43f160d5b0fb585a6c3f5615d30b4487ed415fa17651eee830e412294c6bafd58585c186e26d3051f893749ec20c1b0f0d827cc3fe61ef30b859feae4f9e307aafd5ddeac3d8a0b9720e65deaecf56086720e659eaed756081120e65eeae17261fdd0bc95aeae3f4263ab35468205c839963abb26e90eae3d1a6fcabed5c28242dda0b1d043685a242ea27b10b2d5c27ac2f1a2c40bcd5c3234a11959ab8b3390732d35771ab05df960aae3577ecb28d5d9aac7f063ad304b38295c3b1e164f284689f3c9cf966abb4559b2ac9a965aab86b09972ad5576ce3068d85c6c3e3609f30bf98302c131678aab655c33e41ac248ab17ac8fd64191a657cbc55c312c101653f2b455c850c999548aba21588d0cc9ba0cf92965988aafe57089d1d419892c50fa389304858342c161609f30ef985fcc3de60a8b0fc587d2c2f961e6b0b758356c14160a2b053587dac2f360adb0ec58772ccf960bf106ae968f412b21f193d15578ae193a0ca70b5382f6c18760a0704e38efaaf457089d0b8c85ef418fa17710f768dbf2c4571e8d37e587df460f62f211563530ae1316728d0ec5550aedd961e8eb215dca44f9e5442b867c9f7f4bf95582b8b0b859fc2f1e368305bf89b4c49ba41cb27b057f2ec0aa61cab7e5c58b4a4f94fcb8b438f6b47d5157cb8ec594fcacf97080105048354ceb9615d30b7682c7410da16890ba885d9476c61681067491b2aeb971fad06c18964acb970801050482cc4196e09b70604833e4a29551cb9ffe85ad2c397218b33565072e1ac2654abf65c78fc191a7acab765c279c2dae38dd06b0833e4bac546cbad1e8f772f5970b17049b8213c2dfe1e2d3a6554b2e2d2e0cb73d2582ffaf9970ce7054783584ea954ccb867c9f7f2e9970d61067c929f2c9970c9d0bfe8580c3bb958cb86a987c747ac2171cb865c200c16461fc30b11857f451b55f4b864e90f443dc60ca70b5382f6c18760a0705938201c138e0c850f8285fe415261653059e82ff43bb94d4b8f16826daea970a8f067c9cd82ca977d0d060d8586c13e617f3068d8596c99d9514b84c582e2c2f16399b04f987fcc18160d1b05e58256cb4825ce2bd25c78b494f95a4b8626820b2d49727690470890448f91524b8fff82f7ac4970801068d85c6c3e3609f30bf98302c12160c4b0405878c489c23d82b425c2824194a2ac706b485fcc1ab23ddd05858312cfe3229f4bbc5c2a7c3bae1fdf04ef9082c15be15e52ac582994162a089526c59b62c5e167a0ab6c5c564ca2154d8b86b982dcca315558b8af29c82c107e16f32b45835cc16e61fe528c5c3054d0b20c8d362a5fa2e2bca1dc50be285ebc962a092eab45c5794a2160c953a79877142f8a162d0bd7824bc193a0c8d39859b4943efa5ad5065382a9c2d4e1ea705ed87f6c18760a3b04fd8589c17f6082704e387bec94e658c50eee82f74148621db04518b9743b86096919f55cc2e10020a0904e58772cd53209f30bf98a7d43de61f8b058582a942d1209310f189242e3ca20a910b405442ef4160a2d0b6f9e494194e16a705ed830ec164e09c73fcc8f282f4170c8d10c598154c01a2b42b905c5dcc191a2232b105cbc2c94f9420b8af2876d42d1a640b04b985bcce016) (ReplayFast.packedGroup 6 0x1ddd044998a6a9f2f15e5044e8354c3ffe771704d18768c132e16b7048782c7c2ebe097f057f827fcc12e709705ff85bcc2fbe0b2d3ccbdba5c137d59978fff8242c161609f30bf987bcc3b96169b057e8e4badd2f0c010af287a34f12e1f550b6a82cfc191a64970ee282a4c4c1a576729f48a784164e171506a082f6c2d42222ab24bc8774157237bcbc4bc5794d7064e1d04ca93f2ae12f1e2d1e65885aac12f1f7d0bef8780c17fe1e2d1e6585e4aee2f1fff32cd99d9c2bfe0a97045b8283c3c3e095f053f823fc3bfe0bdf2ffd828b43d7e4e170b868354c3ffe1f75054695d6c1a7d491786aa82b542daa1ddd06a085af42c423b45183d5385e180215e5064e9fb9cc02e1d9521e88329c154e16a705ed87f6c1876168705938331c107609c70fea9ae0c15aa16d50eee8350411260aa12d258594ac02f15e50fff832941ad25dbb0f3787714bc3a0d530fff87dd4d7061f55069f83234d4365de7191992d6c60f55de78400828241ab6175b046d827cc2fe60c0b048582fcc2c961e3119d4824c492161688bf73c32743efa0bfd0501877742d8e1ec704e38571c17b61fdb061d828ec164e09070b538301c87a20bf92873857943ffe0ca506b4976ec3cde308d0ee282a4cbaa150e78af287ffcda4a09590f37858643b8a6799383455d9e461a0b52b3b3c5794ad8e0b950b8a82a54132a09f9057c9b99c2e1a17230f468777c153e083f04ef87f7c2dde17e70fbb8775c199e5ad53db18d0342dbe0a2d130685ebadccf0c01064e95f1c884e5c673033859543caa0cdf046791f6c681a0a2d05d79166c2d695c67850487df43c061fcf1ce38d034194a0d6915638a7d42fe60d6506259602ac0cf0c9d05a99ee9c8b4e16830f7f8773c681a5ffb05169caa2f74f0c9d05a985e8c3f460c63066e85ffc2f9e0c531a0682c9c1ade0bdb04bd8781ce73145a7acd382e5cfff559a7affd83004145a162d2f5387a042f0244dd050b57a9ecd4e0cbf0ef7948ec3eea6f5ab353c3004d54e09810fc091372d54f0c010b0482d4cbe4e17250ba78d0342b5e0a930f2982c9c114e0bdb051d8776c12f61e070ac39ce64148a0c350b5093c642d695f2785048354cf44e1f75249383234d436307b04858342c2e1609f30ef987fcc3f160d6b06ad829ac3ed61fab0f0d826d42ba6461b0b4485d94faa14927860082b3c2c7e340d14f0938743f5e17c1054996d741a821799067899b82f44f1f5538ae8582416a609ad0ed682eb4139e57071a068561c18de0a3b05498229c3ca5442786008327414d21e690b8787edc3c06340d2ffd831dc145a38f505228e3cc3ca557c78eef82a7c3eee083f04ef87f7c2dde17e70eeb8333c681a17af0b6f97fec145a69c70fbe9fe64d0960c8d30a682b7ad38f260d1a1098934b5aa0b270b938323417b61fdb056f85b1ce29956c78b048579416a65c47069287c943dce0ad704bb833bc143e171f0ac485f4c113e16f30b778780c3d1a6b4704f7877bc2e5a1f5527a38310c3d460927061d8261cd7054f47864e9ae0c5e0616870b5182f6c2d866420b5a3c57943b6a6d470ef785cb4a7d21dc53999856bada8f0c010af2828b42c5a1def29f4877142b5e1fd5312383234e6166d2539239691c17b6168706138589c2d6a1ea30be08863416855a47864e85b1c3f8e78c4b923c2f74685621dab123cb6dc6a5a340d0ba75711e2bca0c9d05a994e1c15ba16dd054185a0c3d0608970b9b87bfc2de61ddf0f018228c2c4e092705ed830ec3bb6164704c387a342d7e6b87860087f547e3a6b82a9c3c5794193a0b53294387b7413ba17a30fd18218c2b2e1eb70bff85bcc3fbe1e030f4682cb410a60b27045382f6c14761ddb04638561c45d215bf3d43c3004d7061fd50b6a8a1b44c6152878b048579416a644070ad6876b4175a0d170f1b877dc3f3e17890bbf85bcc13be1e030f4697fec2bca0a2d065f94fa43b8a5607398355c1e1802369b1318877042b82094d164d835d2e60f0c01064e87f54c20e0bdb0b438589c2d6a16a30be082b542d8626310eee832843d8e160d0fed8791ac20f0c01055d8591c118e160d0fe68268415e1560796db87a8c2d464a9b35035681e11262f04b503d081c45d25d690eed82f6c168d4207864e8777445d20b7d044985f6c2f9a1fdb06635101e2bca4ffb0b7985c3c19be0b97041f9c32c3d1a7ffbb7e597fee70562e2f29bd53fee193a50fb0fbe92bec3c0608030afe85c3c19be1ddd0b638271c17b60c3b0b1385a9ccbf61f3f0ac6917eacbf71db534d5517ee194a0d691563835642fe629f505858312c3f96162b0bd585d6cefe616d90fe792b843b860983055156bee12863e6d146d52bee2bca0a9f0bf387ddcef16083f0eeb9fe64138e0c3b0b5392acc2c5a7925058a832543b8a6f250bd7543ee18020c9d212d9aaec12820a690b34879a43cce0c5706c0821043eee797b3db182cb4aaf5537b844e832941ad2342b3e44976ec1ab242db10ed555ee8af6407b0b7b515eee2f616f6bcbdc28b42dee407b0f469c5eeecf66e7b1ecd830ec124e352d273d5b9eeeb924e7b9a0687edaecf716090af2831dc71ea1dc51a108794c3d46352d05938260c3f6e0bdb0b5d8781c3c8a0a450478829942c920ca506b499e443c9209f33ac887cacc951407b8ac68579416a60ca506b4976ec18ee38f50ee28d0843ca61ea305938590c17b61e0706539a66c18655dbb850492c54bbca1e650b44856c4ad761e5904e58572c3b960bcb04f9877cc2fe61ff30f9582aac2f560b8b163155aee2d0a158505028818c17e15abbbc369ae0ad5770c010b0498cec14820d110588982ec145a0a170bf3942ec2bca44eb2920964a4162a08e72ee68d0342ecd50bb85c6913aac17772911c158b8bc9e766f3b8b869896a9e77089d0652835a464567c890f2c8357414ca24ff2ee685ae42ecd633b860085824e0761e410458832c42d621e890eeb82d4cc4760a2d041b948ec3d1a4fcb0fea9ae0c15aa271d0471968ec17b60b470b138353415661ea2ad1dc3274118e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9df0b978780c165a0cbf0f7193dacc0d20b270b9387ec417b61fdb0eed8231c2d8e174706a08793415aa1ddd0b1a9681abedf16870ac382f6c147616c70453925628edf0c010b0487ffcbcde1641045882ac42d6208b704c082b14e89e1dd706ab8780c106e172d0f7195ca49ed617270fed879ec2e8e0819056a82d32bcdf1fff2cdb93c3caf9e15ff054b8283c12be08ff0562858b417be1ebf3bd787df414066657156385b1c138e15c70bf982f6c18760a3b0bad859ec140e0b270b538301c615259af065787b8cba9d77af94f09787441420b270b9382f6c3fb616bb0b638329c2c0e0a270ed3936bc3c3a740ca6d7c7ffcb35e69af0b8683234fc3a0d3eacd7c7fe49f2d69af8600832743ffe0caf0f7199cbced5e7e1d270e9245c1a7d76af844e832743ffe624b23978242c1a160b0b0b85827cc3be617f30ff987bcc3f161f4b0be5879ac2dd60d5b0505828ac14d61f6b0bcd82b6c3b961e1b208d834fca65e1f5506ae8eea42d69672f8546984ba8e5f1e31049885d441aa20c910b4888c02a65f090b0585827cc2fe61ef306b585bac3b962ac70f5a82004113a2e5d0ade87af416d23d830efa584be141216090af2832741aa60b530fff834fc60f65de704c887dd412160d0b0b85827cc3be61ff30fc5835ac14d61f6b0f0d826d45ef20b1d0bd687eb410da15d30b44826cc2f920c330b2485e943d66394b045e8350aaf9f0c9d05a99973cf19e0a830b4182b14e89e1ddf0b5f822bc3c064f6b0f93830ec124e1e8d0f915973e18021609064e82d4c3dba09dd0bd187e8c10c61597052982b14e89e0b270b9387f7c2b7e16af05ed87f6c3c061ddb0b5d8231c2e8e64cf0fd885ec41a821649051a87dc4105964cf85a685b54eb5178cf864e87744da9e1e0304fe87ff42dbe1f77056282a7ce89e1ddd049785b1c138e15c70f7182f6c18760a3b0b3d8281c164e16a706039753e90ee0a52b6a7c3004d29e0d81042082b14e89e16f731db821dad29f624f0b6f85794153e17e705629d13c125e20a120ab82c9c2e4e79252d6a82f6c3fb61715054a82e9c3b4e59f8b127c2b142c5a444f0acf9d13c3d1a77a8ba27c7fe4194a688f33b35113e10020c01044e8a184b51e0a17291d830fc191a307b2ef382644e81a090b068582c2c2e1609f30ef985fcc3fe61ef30fc587d2c2f961e6b06b585bac1a360a0b051587dac2f360adb0ee58ab1c3c365a3d04da87a349c3a0d550be087ed41a820b830b10835742d020b69172e56a3ebc3a1e8d38ae9123ca51f20a1059382f6c3b0e16470b639323e2b6a0c9d270e884b4d70d448f860087a042f0268dcb447c35a4c4ad488f864e89a4c92b21ddd05938224c2d8631fcb787c2e34b8d14f0f85629ac3c3fca0c1536349ec3ed0b2307b38db5ac3e193a0b530fff97fecef6e520f056e85b74150616830f41823fc115e1ddf0f019bcec3e4616270f138249c17b61fdb061d8776c2c8e0c47056387c9c9ed6095306009aa34127e325b0fea8fc72a41f0c01064e87ffc3ba2625b354685c34111a51f323fb831a43cd20a0f0687821dc3eee0cf70f0185bdc2bca1ee327b585c9ccb1a1fdb054a8f12a8fef15e50fff9a7dc17be1fdf054f9b6dc125e778b0fbe85c54152a269324ac82c9c2e4e0bdb0fed8329c814969f786008327416a651770f019f3dc3dba17a30fd18218c2ca60b27045382f6c14761ddb04638561c3faa082d0b5a82a849e317cf7a7bb9dea4d9ef30292f0e8327441420b2705ed8761c2c8e16c737bb87774186a16b50faa856d42d866b86b7bbc2b54d7054f77860083274faee16550f2a878bc2d6a16870ac382f6c14760ca704538fd72faef0b2f0af2830fc7e7e0af90b678e71c4d264e1d24ac82354164e0bdb2d23545de18021fff0aff8257c195e0d3f2e3b9f8744d261fd5270e9256419aa08d50593898c417b60aa106a387e34b4755c778fff87df4ccae2b870b63879bc17b60b270f5f87b8c8fd148778af282d4c152617130bfc830cc2f4a53853a8453ede11aa5a46bbdbc30043ffe0a970f4085e042fce1f670f0187744142e63b7a7b58229c2fc20a3b059d5b6de558e17f3058592acc60f669b728f98e71ab36f0b2d32c25a6de2bca54d73bc55c6de3ffe0b730ff28305461522b8d14fa8356c16b61f5b04f9877cc3fe61f0b04c5830ac13366d510595820ac181264d70b6c883fc49fe1f831561592de113a1fff0f5e8330ab16f0b53040e835d416ea0ab305b6582de2c2a5e36a05bc57943ffe0a0f0b7985c3a9e6f0a0906a99fb8481c2171d0bd99ff82b66f1fe5060a8c2a453ea0d5b05ad85d6c3eb62b8704f9877cc2fe61ff30615826ac1156171b0415857e4d882396710ed85b6449fd7e378ac698882bc6f1fe5060a9775a9c6f0d7305b987f94182a4beca31bda8dc3bca0d65291b5a8de93ae1ea53c1b5c8de3d1a7256a91bc20041412443704e58572c13e61df30fc5828ac80921688a21bdbb5c738d7837b81b827cc139657d71ce35c0de10020a090fc5834ac2d120b510618832443fb23624abebc2004113a0c2b39ab834641232165910ed85a042fba0c91132d830c2bbaf30a914fa8ae341ab60b5b1ed3827cc3be60c2b05959935a93af091514fa8ae343b5639c704f9834ac81ad6ed7840082824113a4cd70b408254412320c310f2c85a442ed20bd90b448876c10961ebd0ef98bb6a99af0b690648952a2a9af0af906675935e1002089d3dab834641232165910ed85a042fba3b7ea06bc2004122a7b57342c9fa8412321eb90b408324418617b5784009d80c3cb209511acc5cd5efaae1e5904a885da49d457d5784008227413961dab1ce387964122a176905b487a9443b616810f5e8db6aa2af16c706538d57a82af0ca70b5382f6c18760b2704e392562acaf170d3a065995e193a0bfd050187772b4af1e030fbb5a95e7466265305935c95e43be2768a92bc7a34153d62578ff28c2a453ea0d5b0bad87d6c68560d5904f985fcc3fe621db0615832ac1156082b1c118f97c3bf17f9786528d8c2bf2f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ef067c85ddc2bbe0aef0f6f824bc1ac25c470ff283054fd158c418b7787f7c13bec4410bf38563c120662e2e220c29642fce16df0bef8327c2eee15df057787b7c17ce0ac5482083584f2499041865385a9c17b60c3b05938271cff3220a0efc0c2314ff2d9f81c54085793df03b5810fd085795170209e70ef385b5c13ae08ef0ecf82e7c10be0d5f05af8267c3d1e09030f7c92035d9018b818af285bbc69921fdf0eeb85f9c13be16df0bbb8577c15de1edf05f38575c2fbe158f0f7c92034f165b581852c8577c15de09df0bbbbba042dde0c9f0bf387b7c17ce15d70befbaa043f420cf905629de2cd6c209310f1885d441aa2701904f98262c4cd62b42f740c5c342dde17e70eeb82f9c2bae0c9f0fef87b7c2fbeea810646833e415be0ac506b09402bd50315e506bc85be539018a8186bc85be43df20c9f0bbb8577c15de1edf05f38575c2fbe158f4e40c7e848c7dec81864f85bbc2eee0aef3c597d2063ffeeb015240ae2043d1a08fed240c7ffc75ea094f0681877fb71031fff444087a342bfe0a0f053fac20311031fff0f468257b61031fff5f8087a34152e08b70f0f877fdd2020a4edf80c7ffdb602af010f468787b5e031fff0f4682a5c116e0a4f0fff8b08c3d7de7018eed820ec17b60c3b059385a9c6abddb018fff87a343bfdeb018af287ffd5a02170f066f85dfc172e094f0eff8227c3dfe15b70bff87be5ba03ed013f66674062c2a4e36f680ea4045801ad018af287ffc75eab1010aff82a5c116e0a0f0f0f8257c14fe08ff052787f15e202e901a1e8aa4062d4e0c3b041d8c4a3e2030b2d3e9f6c406180215e5064e85bcd14020c690534825dc3bee080f068782374176e1ef90fe282b642ef61f7b047d87f6c18760a3b05138249c114e1ea3393682d4c168608b37c0062806180215e5064eae0042caa1e55067787e7c2cbe1f5f04c787be43f8aec01859682d4c2d6a168704c38561c17b60c3b051d8329c124e08a715af7e006165a0952dc00c327416a6d001054185a0c112e173706278bd9c3e45d0018af28327416a647ff0bd187e8c2b2e1eb70f2787f14cc123767059359ffe17c2168ea3ffc30042c1215e50b7897efc168a0cc50fa29c1fca9fe477f048885c441892098906b387d9c11ce1ef9277f886fc7e7e1e270b9687f6c188e0ac7065a962da9dff08173e7f82f6c2d8e0ca71af08249c18761f2728ab828b4191a79ab39965f3fe164e307b064698034145a2a80aa7fc30042c1215e5045885ac43f121e890b2b87be4ab7d60ff8af282d4c2c4e1e2705ed87f6c3c0e0ca70b039ecb28eff15e5263f87be413f2168f06478958cf4fe4e7d28bf8776c2fb6083b0b1d82f6c3fb60c3b0f1d85a1c104e16a70ee394a8aa2ff0c01064e82cb44d261fd5270e8235419aa1ddd244785e641a817a7f851682e3c50c2715d2fb789a4c41420b2705ed8761c2c8e4c8ea63fde1fc145a53e90ef798cfc171d787fa43f85a3c8e424e7ca43fc2cb4c57d707f8af28345c3c6e1f8f0f7c9eefabf7f15e535df8345c3c6e1f8f0f7c87f14b77d7bbfb416832fab77f0b2d3e5f5aefe180216090af2916fc116216b10fc487a242cae1ef90fe2956fe106e172d1067516fe2bca793f2e9f9c2fcb97e66bf0b8a82a54132a1ef92376939f2dd7f08d5066a9dafe911e16a1131859afe165a62bf0ee8939f4ba4221bf0b1382f6c9b4562bf8af287f14f97f21df1894572fe180216090af2824441a22171106b387be43f8a0b2d35468d4fae17f15e505169c5743ba2773f06b38285c3df244eabb9fc5794967e09950f7c8a184171e561d294752cfec67e0b8f308d8763ac67f15e50fe29f4fe50c23128ae9fc57943dce168f0f7c87f143ba2453f9bb391da2f27f0d7305b987f94182a6859209f87874787d413f8af2966dc9c6e09950f7c82e3c2d1e0d67367b518fe2c1215e505a987ffc14b216f13f6f834942e4a1ee7056b825dc19de0a1f0f0f85c7c113e16f305629d13c2dde0a2f0f0185f143d1a73df3bef87f94182a7b0ebbefdaa3413de1def0b9693dac114e0a3b0ac396ab2e7bf0c010516877bc3dc64f6b31d497dbc164e17270fd882f6c3fb61ddb0f3d8581c1a821705051a9313415aa16b4bf6fc30042c1215e50fff9857c12e608950f4a87654172a1795205b96d7c2bfe0a97045b8257c14fe08ff0eff82b14b35e43d105ef832bc154e16a704d387f6c18761e3b0fdd820ec2b761ebf0b9697d2c3f6217b106a08de6c2c915b5f8af282d4c2de608f305798337c2efe0b970f7f85ffc158a0c330653820fc17b670cb0b4387a34df9677fd2d56876fac2bf1fff370f85c3c19be177f05cb877fc3dfe15b70bff82b14e89e083f0f579787caf3e0d7305b987f94182a30a915c68356c2eb608db04f985fcc1816098b15638592ca7e61f7d37cf9595ca4fa4becb7cfc579415f260b70fe755e7e2bca699f0b8a82a5415f21fcf22cf85634fb3e1f7d37e59680afb3f2ac71ce385fcc13960b0b04f987bcc8c6d459f8f9f9dff42c5a503cb4cfd147c3efa08030afe8fc04558e16c70f638271c3b8e17f305ed87f6c18761e3b05858312c2c5617ab0bad8589c2b4e08bb05fd8791c2f4e16fb0bc385a9c2c761ed9238f9c27cd51a1f3eb84fc57943b6a4ab328f98ae1c738e095905b787f3c2c3208e530fc51c7e1aa60b53156c9647cd3565d090619826cc2ba609a5048a87f54efe6245b3261827443f9d451fb48f9bf2cb23f158d28d55a47ef6c6625b17ac974843faa16b50faa876fabc3f092d0edf5b87e2bca69ef05a2826542f8a1dc522f79b7bc165a4a1f8fff957bc3ece0d570657822bc10ee1e2f0b57820bc3c065b372bf79ed8cd51a625b069782234ba4251f310df87f54570e16270b5a82f6c9f6d57efa91d834bc165e611b2df7c3274171a4a9b16db93a6cee061ea30b518210cbf2d6def8fff82f7ce89e092eaaf7c3294d11e4f96a2f7c7ffc14fe744f0b975a7be18021609064e82d4c3ffe476f04d6876b41a2e1e370efb87e7c10fe0a7f06bf82b14e89e) (ReplayFast.packedGroup 6 0xab70f5b8783c1a3e0b5f0f3f833fd5422ea110af2b5844168a1fc50be28793c2d5e0cf906b09b1a4b35dd611862982c9c17b61ddb047cae845f4230d614e086e84662521e4eed08d8034a11a7faaf508c22b4d4adaa1185168214c164e08a705ed828ec3bb608c70ac389da42b7e1e8d0ee88c4a4f50d9c118aec918fbd82363f5068e8306c2c3609f30bf987bcc3f1657caf208c2dec7b5a5b8ce208c7d34165ac3e1061282b9c3dce08d7056b859dc11de17ef060f82c7c3f4215e577f08209411f2dfe1231fbd203bfc315e50b7c9c8dbdfc315e54bf085a3c3f8a1ef9229f82e34f97d97e1852c82b1419f215e5231f85be5d7c2d3e105c69d103d7c315e50ee285f142b5e0a2f7d109dc5ba7c3476905ed8776dcf821deee1f0c30042bcaa7c1052cb06841af21715054a826542df20af904fca23842e1a1fa1324ebc7841a62086712498323417ae0ac50fea93874dd7e5d5cf8f0c5bc505c2fee14f708779c122e1f1704cb9a7bbfdc30c8d047b9e9f415ed9ee18646a3b84147e7a7d045f63b861002089d0562a9b8413ae085f7bd069b8751c20c01044e8354d45c269ef0f818320c3c7e523b0fea93874c5a20cd5046a9dafc3e5da2e1859f9e9f4137d82e184008282418220a110b088340416120b67061882b14191a090b058587f9c13e617f3291d82a2c1a561d8b0404882042ee1a8e1859b85adc8c7d88e1ffb08204410ce16670b738779c122e1f1704cba7203fec3b761069887e9c10ae0cd704eb858dc166e16b74e406dd8610020a0912499f32c3f428961533085c043e020c110508858442d2e160106808242416120b67049882b1412160d0b0585827cc3be617f30545834ac3e56088b051582aac2f361d8b1040877e42ee2212505f8948ec3fce27e305d88977417060d636fc06258610020a09059885cc43e621e5705629757417e2269304c58762dce0209f30bf987aac16162525183d82d5c17ae158d28bf699861412089d06a9be1843b6aeba138b482ab42d5a1ef70ecf82efc2cfe1ecf05c182b1460f6090b058585c2c13e617f30ff9834ac1a361dcb15638786c1aba0b1d172e876f43d7a1fe50bec82ee3f0c3c0610f7b8767c147e1ecf0ac69c5749ec20c1b0f0d827cc3fe61ef30b8597e6380c3089d056290d755f42160f33f0948ec11edafa18400822750f42f7a186af824041602099d0bce85a7ca4766a62c3d0da7bc167e771d0ac69c5748c39eba18400822743ffe0ac550d0a76855b42165d0f4e82e74179e771d183d82c2c2fe63b98ced0c227418ba5c1cd6d0c2004113a1fff34f78315414aa099d0bce87d3c60f60991068582c2c7c5a1df30bf9883e43ed61dcb0b4d9a1643f6a0afd061c835634343591b16c1706861002089d515082a042f520c670b3385e5c10ae0a770f7b82fdc2c1e159d124982b15a542559b134183584cfc22e5b291d827cc11ee0af706ad8c2a4aa35d2a18b86b1c84191a08f6d150c2004113ac0a104f38779c2dae09d70bb78767c10be0d5f048082c04133a179d124982b143f42a8a10b86832342d3e715d067c9a98b51430cf92eb1948ec133e169f23b587f94182a6859183d702862bcad7c105a282c54192a1dc5041285f15ee421fa12eae7dc863f427ccb4510a6c84147e158d6390c30043faa51cb0be082354acb99b21c49085c35e6421fe73d3e8305be643b92138aeb8c85544209bef190c30042c12b521068882c443e2e1f6729cd9ca445c5e382b1854833e49e75b521844ebe484166e169d0ece833e46d5e0abefc90c33e4943db921859f878fc1a5e0cf9294387874d8d18921d7108305c187e158d38ae826fc113a0cf94b1085a743b3a1f2f0537899ac73bdae21d510bd88594421fe6fb10f588594421e3eeb10c33e5cc419621867cb6883cc43da21069787ebca50efa218ff2830549629da218ac69c5753a02625ad510c2cfd9443158d3d3e628861aa61db5411082b4c2d2e09970b5b833e4f32d8221cc10a0084191aec210fd39726bd843d4210fb38355c3e5e5bef62a09a46ba843089d5c1085a743b3a0a6f067c9665c60f5b821867cb1504b88d982185048354c155a1ead045f89b4c3d1a789706aa8c1ec13227de1068560086182e0b2f055f832343eeac541047c9bd6b9f830bdb0fed8589c154e2c4aebe0c7a3468ee34bef3e0c7a3487d1a7c18af2b770577821ef955e06ef0614ae164f0f4785e3dab81abc1c1e0b4f0410ce1de7048bbd703a783a3c156e0834c59c81a3c184eb8b08c133d83c184cb85adc584609beeee0c599c10ae676b057b6b707b382d5c172e0bd7062dce1f1764e075706151e084f64e079707f382c9c1066b8b08c2bddf9c1859b8b08c157dd9c1848b858dc2f1e2c23045f7270715820b45050aa6b05bd821f4506628239c3ece0a9313498e0fc3ca5dec1fd60830042c121f4506629073411620cb105588355c2eae60ff13498bcb492b1fac192b189a4c707e4958cd60c57942df21ef904b3ac5031583bf4157a0b930585820d79051187e851401c2c18af2bb3043f8a9e410beba5904187decc18ec785634193a09c30fea85b0ce89a304123ce793063b6ae9410b78857957a8298c10fe2ba3033183165776a07a306180216097fa08b08c414208b10b5887a242e4e20cf0fed822d47f51ff41841bb39037e8308110fd38259c58460c16d7a0c30042c1215e554a0876d5d28283410458832c42d621e890b2b87f14106e0c9d3a548d084414208a3059385c9c17b61fdb1fd482cd43e7a5a3ac1a0e75042de2bd418ee8913ac142d9d41e720bb506171e15e55aa082094b7de9540daa0dbc3c492695419d6987e84aa36c54186b982dcc3fca0c150f0a9a164d8a9e941c4a085793528315e568a0a25061af216f958a0c7e85e901d1418af2a0505dc8216576f2085f5b028315e506b38205dbc831fc54f20c56348e41ee41c7208763d9c831e8d315f639062b1a7a63047c87e84bf7d96418ec78205c5845a641f7c0828b53f0215d70eeb8579518820b450fe2820942f8a17df064f82f9c2b1e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f30bf987fcc1ab6165b0f0d87b15a061f8718eeb87f7c3dbebf316f987a1c62bca1fff6758bfac5f762c071066b8587c1a3e1ef955d8701c7df62085704eb858dc166e8f310beb7bec63c5a77f55bd8b2ec419fe97b0dbd8c57943df2f1b0cbd8c7ffc3c1e1e7f0affa0b442e7dfbb18612859dc11de17ef060fb3cc357631e2d65d8f8ec419ce0a770ff787bbde2624c0cf1d8c2004141277f576d885c0419120b17796887f9bdb63a1b118948776c1076163b05ed830ec3c7616270b538771de362a9b10b8185fdc2f7e82d1049f6a6c7be620cad19008d783e3631fff0607831fc3efe92d1069f686c63dbe1ddf5b989492bfd6316670b738779c122e1f1747988205b9d63f6b10f16a9ac3ed630c250573859dc11de17ef639869ac62bca1fff7958820443f4e1e170b8b8325c3d2e1ef97b1882f9be5631fff4e5882a5c116e1fff29258c4a43bb60bdb0f5fb72c62d0e9190ce58c57943df2b0b15258b62c4195a09170b1b879fdec621eded258c5b9c19ae0bef068fbd8c415ddd8b1bbfaaa2c42cce8730d458e1cc410ae1e0f6f987c2c6b55a0836d858c225c2e6eff310eed82f6c2c4e168d1a257fcc662521ddedf98c340c3bbddf31db98859dc11dea731536873cc613de8f318f16bcb43ee6317dd0f996dcc7766209f705cfb2d454e6317736398c7e850e6308f93d257ecc705a2163edd98f2cc5f5a215931c6e87e845511cb31ca98a0cc52662b8510ac98bc2b26630d037e98aeb442b2634dcc198c78b50ea1fd31f6988564c5e160be157287b4c74d220bff5c2885bc4df96158d7aa887cfb2a63ba317c9885dcd4d221fa119697e4c7626287515d68a9a4570a20d037d18bed443e7df13185a2aaf4362631593509885dddda0259aad098f78c42bbec7d10681be8c43c7dde31c16885bc59c621fa16b18738c61a06e631056f7d8c66252b63196a99f8dbac63c151047c9882bcc630d032ef8b68c46aa609c6fd18c5634b9d9ba31d0a885f7bb463e8310bef8579508620b4505e2857142eee78b30bd7824bc4f9e1ef30af982fcc13e61df30bf9876ac3bd60c1b040d8312c2eb608f90f8e93cdc571a16a52d88610c611f21777301989f3c3d8a9030f418db134afd1a83186a987ffc3c720a39059987e0ba063f7910fc9640c63de615f305f9827cc3be617f30ed5877ac1836081b062585d6ded218fd1b7819c32daca1b7d1862d8c6f4a35997d193b48a3ec9cc66220e3e8c7aa43c5a0c8d047cbaf43b7a3312916a9931abd7a31fa1253e6af463ffe16f10f6287d14198a0ac55d68a1b45fba215f753a8831fbfba38dd104db82ffc3b2e08df0adb85dfda6a18dd18fffa174413fe0c970f9b822dc3cbe0a7f69a861746180215e5064e82d4d4d220c690534879a412ee1df704078343c18ee087705db87be412060ad905bd85dec17b61fdb0f038329c2c0e96d1061983394b2b196d18af285e94c3a1a6d1d3488227b8da3a69104db61b463ffecf50fd68e9a4411bdbad18fff82ea4181ea69105876ab4618ce1ec50fd09aa33e5a392d1053387e5d22a192d18fffa0b44192e1f3748a860b47b9a208110433a4543b9a315e5486887be5d1a2f4d10f4ba4543e9a3d4d10fd3a4543a9a3e4d10b8ba4543c9a3c4d10af3a454389a3f8d10f0ba4543f1a3d8d10573a4543b1a3ef5105f3a4543d1a30d31046b87b5c146e0d37055ba85442bad90d1c068a454414ae16c52d556034610020a09060882845e0a20966f7a8c57943df2a150e7a8c79dc2c3ea6910f8f6dd4618021fff0620b9944152da751d34882dfb8ea3a69105ff61d474d2216fefda8c7ffc2de216a969a8bad463bee0a7f65a8e9a442efd8b518af2a9a443df2094ee9a8c7ffd72a2f5510aff82a5c3c3e095f047fb75463bfe0a4f0fffae1443d7ee90162c87d5478ca2a691732887bfc19be0c8d6d088bc2d490243aadca8c57943ffe097704078283c1a1e170f205b82edc3f8ae790c8a8c78b51ca1e1518497a85461a06c1518f46973b302a30c09040487ac418e222fb05a67b9463b8e3f00d728c340c8755ce51bdd5822731ca31fa10f549cbf36ca31ea95e28759467be2775ccb28e9a443dfde651d34882e5b4ca33b5d2676719474d2217fec328c5c3c816ead915bc87694744a215e504b985dcc2c2a170f5bc8877142f8a0c776f48821db44a31f757b8885b14ed92bc5186469e6ad50a19c51844e8354c1a360d5b32d5835742ba60bbd05b2833b47ab5a451844e8354c18261fe3167d6e1463ffe885105ef661463ffeb051064b6a14619f23b5d218e621474d22083ef828c5b15a0a1b051d3488765ba0a30cf90b188242c1616170b04f985fcc3fe60d1b06ad8596ce0521e1b2d20bde46b1961792dbc8c564c3d52a69173c8c5bdd0f221ea9534861e4618020c9d05d4831a414d20a670fcb879dc16ee15f70ffb8243c3d525a570af29e9353b220d790f7cbe844176d9d91856cbdc44176dad918af282d143f8a1dc5041285f14176e0c7754c8821db8b231fff53488325c3e6e0c0f0f2f8257de321a991ef48833e41ac27716f8c8efa443ffea19105ef646463eaa0a8d35c1686463ffe08f97d08a3a43fd230bed0b246fa47ee223af4ef48c7f94182a1e1515c688c9496298e9196118293bed23508d0f8e93cdc122a1ea51b6c69a46180215e5064e85bcd292208550b2a879542bce1ed706bb87dbc19de179f0fcf8297c2cbe175f0fafbb2441af21ef97d088263bd92352570af2bdc44131e09030fe2bb004153d9491864e82d4d6e221703054185a0c2e2e0897069b85cdc2fee081f062f85efc15fee0910f018777bc12315e55f88835e43df2fa1106276fc461146162705ed8776c3bbe31290627bdc4619f2fa10db88e99043c06c51106568785c1a2e0a370f1b827dc17de0b9f0fdf825fc1afe16f14e88a4c443d1a8310c988c57941af21ef97d0887e3b06231fa12ddf87e3c19f29c10ce88c5794168a1fc50ee285f143f1e0c6f0b97833e41ac2fa212cd771446193a0b5362088268c2f461fa3043187a5c2b2e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15930bb99f6f41ac2dff13e71744a75f9217730f16af12342531e8d4f14704a75f9215930bb9a43450ee21d8ecf14c7aa58452ea295b14be8a417c21d8edb14ebf242b2617737d14827bc3b1e0d036de87e8a75f9215930bb983235e5a1ea29d7e4829642d8a922957e48564c2ee651aac914ebf242ee6b6514114708a63c5aafc8c114c27bcd495fc2985a9832b410661e17051b827dc3bee0bef05cf87e7c3f7e087f04bf835fc3d52afc90f1687b15d052902904ef7a0a62bcaafc90bb9835e43df21f8f6814ed944b2f99029d7e48564c2ee6bfc90b1f83235f661bfc9d7e485dcc3b6a158d5e246bf263ffe16a94368add4575a298c975a887ffdbb92ebc904ff87cdc3cbe0c7f0fbfbdc43d79397f151e487e5c12ee0b770afb87fdc101e090f432868f278da2a75163a8beb450ea2f710eee4c7ffd72a2cdc96bf8822db9b931fff54e4a172413fe15ff0f0f8257c18fe1f7f6ea8617274d2297f16368a9d454da20cdf68e46a7263ffe9651047f627262f1e368353286c7262e1aa1c8e8e4c253d7192170d746468727ba0215d6e0e4ebb243b6e1ef95b9885c34191abb49047b6bb2614b2c6c961b8823dc3f425b634ba4835e4d29a1e58e364c5c35799215e5067c83234111a3b9b047ba5d24139615cb057c827cc3be617b74264828ac2b3617d154186f3262bca0cf90646822343fa20831047ba5d2415f217b74264827cc1856099b5418613261a561d9b35e46e32716a2df3104a76632614ce9850f464c57943df2dd015c286232619de1e9f0b46a5d23a1931fa14fa487f7c1a0631290eed82f6c2d0e5aad0adf67d263c9e15bf0fef87d54125a0cf928a587f5502a19749c8a48599c10ae0d7704fb87b157693177747e8b09243f4231291dcd82f2c3fe61e5b61a487df47ffa9191057b70d2615ee1f5523c18200c2bfa3f01386587cd4156a16c70f638271c17b61fdb061d85cec2cf609fb042382d1c2c4e15a7045d8791c2f4e16fb0bc385a9cb5f6c108c8a4f392410aa1de704eb82e7c193ec24918948e96d849231292a157392618020c9d5124859543caa1f9f0fba82a7c3d8a1fa17524a6924f9c6098ecd24c340ca8d9ea4996008329c17b616873e718263c1a0616b504968567b44931ec55e24709262c76b6310f1dbb9437893160905a9b8124135a0bad068b878dc3b120cbf04ef87d55109231290ef0857843bb60bdb0b9d8211c12ea0d7504a18214310931f8f0fd0a9dc4111a0cf93ba478127ffe2d40977848563c3bae16df6a44823e59f121fa163c473e26bbe209c70ee3830ec3c7616a70b1d8b005be11c7898600857953fe247c930148e4ccf16608950f4a876542f2a08f305798b004194e0aa70b5382f6c3fb60c3b0edd859ec140e084705e38589c3c8e0cc70403ada2418865c510be1a66241782fe8927c68333b33130c010b0483504194216a10f50834343c1a0ad90f3a859d414325fb57f487fa2618020bc10ee082b642b3217af0bfc82c148466e150db44c300469060ca31e0d8333c41361ed5714483504afe20bc13f48a72243fea080d055e8213417c60a4d0be678a26180216a1055082b6417d2092f2e0690b8b39130c0105e087704bc560abd04978298c9059d48986008579412864b4d0fc885e44aee2a08923e4835043f42393306509e2cc9be20af325c18f06c2bd24190d044c300c3bfa28db0fe194fc5be131fa11c999e2cbde13ea0905c78595c3eaa8fd10fd09ee0c3efa3f010401857f4e1960ab50f9a85b1c3d8e09c70ee382f6c3fb60c3b0f1d85cec2cf609fb042382d1c2c4e15a7045d8791c2f4e16fb0bc385a9c2c76c6092d7d823e582120c5b052d8596c12b609f30ef985fcc18161ef30fc587fac17d617ab0b0d85e2cd1120c09228482023821315e50bc987e4c17c60a635b048590cb8a20bc3326187b9472c1b60990a5859b4c41a630d12d9821438c13088d1c718e6acbb1adb712f71b40c3d4130d031ffebc2c5ec618a09850487bcc17e6080b04f985fcc1816098b0f258332c18560c1b066d8312c2eb61f1b06048ad5c78d6a7f0ea04c30042c120911068885c441ace0a170bf387d541a06800906218590c193aab71104d87774106a1e0d0b23b3f043c8d8009a80482dd3ffe31f7506b09f38bbfe3088d43b867fc616f62dad72086bfc619f231d929909bb04637a1daaebf8e9a442b6d97f1864e827758ca1a7f18504822741aa60d1d067682bb42ba62cf90b4485a44119209b10ad8a8fc4b5921fdd7b9868fc6113a0d5306ae85ba418260d390b1982e4bdbe3089d06a998424d556bcf15978bb04419da0aed0ae98b3e5b5e2c6f10609856f4172616330f31b07c413e6090b0615876acad12766306489094383e30801050487e2c13d615eb0b4494fcc2f1a09cd0b488562c1ae21df30b408252c136208c8e378c22743ffe0d5d113185bf3b5e3089d0fee85f759ca21f33066698f8415b5b2f1844e8354d01e20a9d061eb39443fc68cf10ae96f3c61ab608db04f98302c1316164b29f9633c610020a090636ac3c413e61f8b0695879ac13d61d9b0b4485e34c96e688306b282d4410f2172105ea6c3c61002098b06158202453320d712bcc603c6113a0d5347b8878cc134a0c6d05c99d644444d8f718504a914538a209f304c5877acfb11a771e5a887e3d0ee316c541b87edc6f496903113e776dc618b6768d0b2d7adc7b4a20bb6d5b8c5b1c138e0bdb061d8589c2d4e2c0110df78dc614b2b730d1b8c2965cae1c371d568bcb4306e30cf95be8aa1443de60bf30405827cc2fe60c0b060d85d6c3e365a416818795c61002bb310440b65c5e5a20bd6dcb8c7e8582e1d9718fff834c411ae0a37069b87cdc156e917106818575b22e3fa310aeb785c616f62dad3936705c62bca0d530fffa59c4134616d30f6985a5c132e16b7057f827fc3df2df30cb38c7ffdd0e21f7d066c878b534e2161f068182bbb34e31fff7138857fc152e08b7047f9492c625230013265789c61a0617e7040082825f0e20c11050883224162e0a31048582c2c2e16) (ReplayFast.packedGroup 5 0xf018c40cc7b155f91f019d7e4878b42bcaafe9054787be41a06f63157e48564c2ee61eef0646ae5c35fd3afc90bb9abfc31fd315e5044e8354d5f9215930bb9ae7a410ba0c5d052e87c0c11060c8304e982c5c126e169d0fa9b1f45a0d216a90f1687b143c7e0d7905ca85c54152a1ef9057c85634109e0d61316899c8d5f921773103d8f1ecc9a209f312cc9194373d30a090af28354d5f9215930bb9adba4155a16ad0b0b830dc3dee1d9f0b3f89375f35216a90f62835e43df20d1d0bc78586c1ac26454db74c5794113aafc90bb9a13a42cba1e5d0b4b832ddf35216a90f1687b141af21ef9057c885ac2c9e0bcf062d8596c12b6b7d106b0827cc2fe60c0b044687bcc3f161feb058585eac2c36178b713482024e2a20c08c274c20055f92b6694474bdda4190216a90f62bf1a311d308010af2abf242b261f0110a185aa43d8aaf6904b387be41a06fa317d1487f9b5ed3afc90ac982964d155f7698af2abf242b26f9a906bc82e542e2a0a950f7c82be43d8a1ea92a15abf243c5a0b5357e48564c2ee6437d4734876d43f42fb710446af9a43e1ea1693d8187df47e0216c70f638271c17b61fdb061d8569c2f4e16a744b48223cba120c3304d99da24c6a65108c4b4ebf242ee60ca51e659f2241aca43e2d0b4ebf242ee661094504bb7c37cd3afc90ac9ab9a43efa5a02d734ebf242ee6680ac734c5c342b1ac128db34c2004113aafc90ac982a042f521fa904348319c2f2e159d0fce8d3742d521ec50af2abf242b26177360e4789a75f921773048a87a94e06dfc69850487ffc1a621f09043387e5c11ae1ed7051b834dc3e6e0ab76c348295d8452afc90ac985dccb555d8698af2abf243df21e2d57e48564c2ee6b1c951b8741a6113a0d5357e485dcdf352085d062e87c0c190609d3060f85a743ea6c7d10f1f8563584921ea957e485dcc3c5a1ec50fd08c4a4109e0cf923c187df47e0208030afe9c32c3e6a16c70f638271c17b61fdb061d8589c2b4e08bb0f2385e9c2f0e16a72ce898b4478f65d09326889664e44617c932617e6a77d5208ef0ecf8357c3f421ea957e48564c2ee6a1a90eda8563471ba9148d0d4c5a7d5f920c8d0f168aa237d530a0906a9abf242b2617737e5482ab42d5a17ef0b3f87aa43c5a0d1d060d8586c13e617f30f798346c3b96165b715487e85139226d3052c8340d9761e2a9d7e485dcc2b1add0144e47f2a6113a0d5379948568c3b460b1f605482cfc3d52f1310646b8dc42c9eafc90bb9878b442d60c5b0b2d8256c13e617f3060587bcc3f16161b0bc588c955f9217731795702a75f9217730faa856343d527b830fbe8340c2c9e16c5067c8764c18b61e5b04ad827cc3fe60c0b0f7982f2c2f163b5d06ac825655f921e2d2ff07cca742521db50ac6b14a5865267ff4be870ca75f9215937a949bf2d5a52168f6c948c4a35a53afc90bb987aa59c91f529d7e48340c2d521e2d0f6285a3d7f91c529d7e485b143d52e9296894764a63bb60bdb6e587a4a75f92))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x16eeecccf98642b1e0d670b47b9a639333fa29069fb986462521ddb0b1d82f6c3c7616870ee39932d2321be99f74cbea63bd3308f9434c67a663ffe9a98f74cc7ffdcc32c699052787e3c1ace168f0627b9a662cae8fe905c771a6619f2dc18c34cf2c653131fa998bf387ffd95329a9984bb877dd72320a0ee54cc563c3ffe0bdf57e485dcdf8520cf96ff8835842dde1ddf658c9de2bb9330c9d05a987ffc13ba17a30fd18218c2b2e1eb70affabf242ee6e6197d1485cfc3fbe158d6864662675f92d7190f16abf242ee6e6197d14b0265c092df190b869d32b8133e619056f85f5da8320c3eef8cebf242ee6e6197024aff242e1a158f0eeba54c3ae33afc9730c85cdc3c5a1ddf6e0c8313c1a06fa29049f856345ece344ae58cc57955f920d790f7c87b15863283196e0c8313b8633dc190f2760c675f92dd194b0ca7463ba33dc190b2b674678452afc90ac985dcdcc32fb71044687e858a32b6e938058563b8a33afc90bb99dd24171db919860085794193aafc90634829a4101e0d0f0b7b878b43d8afe1906bc87be5b8320bb6ff0cc5795d6e2d6190fbb856341a061f5570b882b643b2a5abaeb0cfe8a419ed96198f16be8a3cc330c9d0fff821542bba15e70f6b835dc3ede179f052f8597c12be175f0faf87aa42bcaafc9560c835e43df2098f0b62b70675f9217730f16b40a35833afc90ac985dcc3c5afa2944647506614120d5347f4828942c4a0ce70fab829dc2ede1fef048fa20643d52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb770bb7823bc173e0c5f0f2f82d7c133efb99064f769663ffe8259061285b9c19ae1e7705f78207c2c3e0d1f0af7b9865a8320aeec12cc7ffdd8b209ff063f87dfdff31ec59fe14b11642e061f17059b87fdc183e0cff055fbee642bbdc459c42c8268c132e16b7048782c7c15fe09bf7dcc85f7b10b3ff99048b858dc2bee17ef0bdf879fc117efb990f6f7fe675f9216a90f6287ffdf8d2bb99040887e9c14ce0ae70f0b85c5c192e1e97060b82f9df733e61947f46ee67b9329e990fffb8e64152e08b7047f87afc17be1fff64ccafa63c7330b537e14af6643fa608976f4c6f6673b320a595f4c676662c1215e5730cb66643df2a599062485f9d7f92fa29040b69667cc32de99056b877bde652) (ReplayFast.packedGroup 1 0x15f921e2d0fffab96417521667042b829dc2cee09f70bfb8303c3c1e0af77dcc85ddb5cb31fff6d2c8779c13ae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 42 ||| neg 48 ||| neg 68 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 42 ||| neg 48 ||| neg 68 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 42 ||| neg 48 ||| neg 68 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b36 : f 36 = false) (b42 : f 42 = false) (b48 : f 48 = true) (b68 : f 68 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 45, 65, 72, 84, 97, 137, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 22 ||| neg 32 ||| pos 36 ||| pos 42 ||| neg 48 ||| neg 68 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 84 ||| 2 ^ 97 ||| 2 ^ 137 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h45, h65, h72, h84, h97, h137, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b32 b36 b42 b48 b68 b103 b107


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
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b32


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


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof)
