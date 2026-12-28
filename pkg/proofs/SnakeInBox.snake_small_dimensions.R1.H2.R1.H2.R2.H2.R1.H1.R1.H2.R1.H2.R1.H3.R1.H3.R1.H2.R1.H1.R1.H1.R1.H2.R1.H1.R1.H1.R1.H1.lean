import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(55,true,true),(15,true,true),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(55,true,false),(15,true,true),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(31,false,true),(55,true,true),(15,true,true),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(55,true,true),(15,true,true),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,true),(31,false,true),(55,true,true),(15,true,true),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,true,false),(31,false,true),(55,true,true),(15,true,true),(7,true,true),(38,true,true),(44,true,false),(21,true,true),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R2

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 738238467))) (.fork (leaf 1275109379) (.fork (leaf 4496334851) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (.fork (leaf 1275158531) (leaf 2348900355))) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313))) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 40134925950981) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481))) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))))) (.fork (.fork (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177464438922))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429028706310520840))))) (.fork (.fork (.fork (leaf 114908697059469) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 47832447000599) (leaf 30238650327047))) (.fork (leaf 47832447049751) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 119307280507017) (leaf 123317222723171364021371016))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29139809902597) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188))) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875298439)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 22542605918217))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 103915460010125))) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 105015105872015))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 106114751733905))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749))) (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 100617327796375) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))))) (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 66524816023607) (leaf 66524816023605)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 136902151184553))) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))) (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993))))) (.fork (.fork (.fork (leaf 8657575969) (.fork (leaf 12953575613) (leaf 17248559295))) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 97926681115941660810297348))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676))) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107132035271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128107132035269) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121510062301381)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 130306960662733) (leaf 121510062301325))) (.fork (leaf 130306155323533) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))))) (.fork (.fork (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452))) (.fork (leaf 61028197556295) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144))) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594172850320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327672045637) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941))))) (.fork (.fork (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426915254343))) (.fork (leaf 47834326425623) (.fork (leaf 103367511405016791359471638) (leaf 122609976631495)))))) (.fork (.fork (.fork (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 135804653068487))) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764505))) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311441666201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726983196))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212113) (.fork (leaf 123710025179345) (leaf 141302345490649))) (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))))) (.fork (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15772475619)))) (.fork (.fork (leaf 16309346531) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 61030211084387))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 1974385))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975031351) (leaf 65427854778423))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 66528305946681) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (.fork (leaf 8389615675) (leaf 8255332459)) (.fork (leaf 8255332411) (leaf 8255266875))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 141304358985951))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4260103))) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227345)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4243733) (leaf 4227353))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4276519) (leaf 4227369))) (.fork (leaf 4276521) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4342093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4424105) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))) (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461))) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549)))))) (.fork (.fork (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4506093)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067))) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (leaf 15771828248)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 109963377180726) (leaf 112162400469046))) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 14698512460))))) (.fork (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 117661971955796) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 97) (.fork (leaf 9329221763) (leaf 9329238147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827))) (.fork (leaf 13087563907) (.fork (leaf 11545744547843) (leaf 78582687194285503361908741)))))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 39033669476355))) (.fork (leaf 39034206347267) (.fork (leaf 83022322917507) (leaf 40133852209159)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134926016521) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 42333143965709))) (.fork (leaf 95117487743109) (.fork (leaf 119690002524450360552145028) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43432789794823) (leaf 18143082831885))) (.fork (leaf 18143082831881) (.fork (leaf 18143082815497) (leaf 114908697059465))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114908697043081) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))) (.fork (leaf 46732801122309) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 122109330011296305306026116) (.fork (leaf 47830433718279) (leaf 47832446984199))) (.fork (leaf 118208171532423) (.fork (leaf 122712686017380005652349062) (leaf 122713866717087114120544390))))) (.fork (.fork (.fork (leaf 13745439023113) (.fork (leaf 123318403314792081432674440) (leaf 3959660571))) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 124806046703747) (.fork (leaf 29140078338053) (leaf 57727112224777)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 59926403964965) (leaf 59926403964941))) (.fork (leaf 103915460059277) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 61026049810471) (.fork (leaf 61026049810447) (leaf 129968307114531869905174670))) (.fork (leaf 62126769446953) (.fork (leaf 134702859460787) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 134702322458773) (.fork (leaf 1499191) (leaf 136902151184567))) (.fork (leaf 138001394393243) (.fork (leaf 8657575999) (leaf 12953575601)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1630279) (leaf 56630687948871))) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 57730333745161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 42336231399437) (leaf 59928551661581))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 130306155323589) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 134705007206549) (leaf 134704470204565))) (.fork (leaf 65427317907539) (.fork (leaf 65426781003847) (leaf 103367511432038939215151174))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 135804116066455) (leaf 48934106505241))) (.fork (leaf 48933972287513) (.fork (leaf 103972048137830297584173080) (leaf 136904298930391)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 51132995575837) (.fork (leaf 144474900589715786290544798) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15369789603) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 15235309731) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 56631493189671) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (.fork (leaf 149311710749391465442033838) (leaf 70926084202605))) (.fork (leaf 68727329300533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775308983) (.fork (leaf 152334099125940578825339096) (leaf 152333840858011647692439736))) (.fork (leaf 16980599019) (.fork (leaf 17114816755) (leaf 17114816747)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 16846315707) (leaf 139105067180221))) (.fork (leaf 69827243532351) (.fork (leaf 141304358969537) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 4227333) (.fork (leaf 4292881) (leaf 4260135))) (.fork (leaf 4358447) (.fork (leaf 4276531) (leaf 4276533)))) (.fork (.fork (leaf 4358453) (.fork (leaf 4358455) (leaf 4260169))) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323)))))) (.fork (.fork (.fork (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4342101) (.fork (leaf 4260183) (leaf 4342103)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4292957) (leaf 4309347))) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4211063) (.fork (leaf 4325755) (leaf 4424077))) (.fork (leaf 4456873) (.fork (leaf 4555177) (leaf 4538825)))) (.fork (.fork (leaf 4473301) (.fork (leaf 4473303) (leaf 4506089))) (.fork (leaf 1335435) (.fork (leaf 1990795) (leaf 16643981323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 136349643374616) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 136351522422836) (leaf 136351656640566))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 16309125196))) (.fork (leaf 136353133035596) (.fork (leaf 136353669906516) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048)))))) (.fork (.fork (.fork (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 38521847846))) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 4964915) (leaf 41478251061))) (.fork (leaf 5145195) (.fork (leaf 5227125) (leaf 5309055))))) (.fork (.fork (.fork (leaf 5390985) (.fork (leaf 5472915) (leaf 44968337983))) (.fork (leaf 45639508545) (.fork (leaf 45773742657) (leaf 46444913219)))) (.fork (.fork (leaf 5669547) (.fork (leaf 5751477) (leaf 5833407))) (.fork (.fork (leaf 48592659017) (leaf 5939787)) (.fork (leaf 192) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 6 (by decide))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.scInitC), (sz.scIncC 1 1 (by decide))⟩⟩, ⟨(sz.scPropC 2 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩, ⟨(sz.scIncC 7 2 (by decide)), ⟨(sz.scIncC 7 3 (by decide)), (sz.scIncC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 3 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩, ⟨⟨(sz.scIncC 11 4 (by decide)), (sz.scCapC 12 (by decide))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xad832da096d00b60f36839b6066c1a6d0536809b071b706360236861b410d800db0fd607d681eb43758175bc07583b5a0dad02d60cd6826b601ac1ead075681ab06ab705560156872b41958095b0c560456802b43e581e5be072c1b2d059680cb074b41a5b02960c96824b402583c5b838b018b4345a0a2c022d870b030b4085a182c082de002c1fcd07e681f306f360bcc03cd0ee68373017370ce604e6807343d981d9b03660d6682b340598399bf06660266863341198019a1f4d83d301d34369a0b4c034dc3a981a9a054d0ca604a6c02983c9a0e4d03260d26f05260126871341898089b0c260426801343f181f1b81e306e34171a038c1d8d836301634331a098c018df0f46074681a343518151a028d872303234091a188c088dc01183e1a0f0d03860d86c1618061a1d0d06860286f0c860486804343c181c1b03060d06828340418381b830301034301a080c000d87fd03fd42fea07f41bf5fc17e807ea1df506fa02fa867d609f401f50f7a83bd01bd70d7a057a80bd439e819eb027a0c7a823d401e83eebc1ee80eea1b7505ba01bac3ae81aea05750cba04bae01741e75073a819d069d60a7402750e3a831d011d7c30e810ea00750fda07da81ed61bb40bb501da876d036d702da0cda826d403683d6b075a035a86ad41568056bc3968196a04b50c5a045ac01683e6a0f35039a0d9ae0b3403350e9a834d014d619340935009a878d038d7e06341a35051a808d070d4186b021a0c1a820d400683fab83f501f5437aa0bd403d58775037540baa19d409d5e01d41ed5076a81b506b560ad402d50e6a8335013570c6a046a803543ea81eab03aa0daa82d5406a83aabe0d5405550caa8255005543cab072a032a8695414a804ab87150315408aa18540855801507e541f2a07941b95e0b9403950eca8365016561994099500ca87a503a57034a0d4a82a540528392b064a024a862541128012bfc3e281e2a07150d8a058a80c561d140d15028a864502457008a0f0a838540c28342b050a010a870541828082bc3028102a00150ff207f281f961be40be501f287790379702f20cf28279403c83dcb0772037286b9415c805cbe1ce40ce5027286390239401cb0fb207b281d9436c816cb80d9075941aca056419658259005943cca0e640665e1a640a650132871903196046418650432801907e9707d203d286e941748074b0ed206d2816943348134bf00d20f5283a940d48354a0aa580a907294194a04a418a5c1148014a1f2507920392c3648164a03250e920692f02920c928249402483c4b07120312868941448044b870903094084a18240825800907f141f8a07c41bc5f05e201e2877141b880b8a19c58271007143d8a0ec406c5c3588158a02c50e620662c0988318a08c500620fa2f07a203a286d141688068b0ea206a2815143288128b8051079141c8a06441a45829100914388a0c440445fc3088108a00450fc207c281e161b840b8501c287610361702c20cc28261403083d0b0742034286a141508050bc3908190a04850c420442c01083e0a0f0503820d82e0b0403050e82834101416190409050082878103817c0c08340a0a0501020e0283016040418050402800107fe707fc0bfc81fe437f017f301fc0efc837e40bf033f3c13f003f21ef9077c037cc35f015f202f90e7c067ce04f818f9047c803e07de60f7807790dbc82de00de7e1d780d7902bc865e025e402f30f3c073c819e434f014f3809e071e418f204781879821e001e43f720fb807b9e1bb80bb901dc876e036e605b819b904dc806e07ae7075c035c86ae4157005730e5c065c812e431701173e00b81f39079c81ce06ce41673019c0e9c834e40a703273824e004e43c720e380639868e028e404721c380c39e04381839041c800e07f660fd807d90dec82f600f670eec06ec8176433b013b300ec0f6c83b640db035b3fe0ad802d90e6c83360136431b3046c006c87d641eb00eb386d602d6406b21d580d5981560656412b201581e59e0e5806590d2c82960096438b3062c022c8616410b000b387e603e640f321b980b9980e6076641b3205981999f04cc00cc87a641d300d321a9982a600a6439320c980499c3130113200990f8c078cc0e3036320b19018c0e8cf068c028c86464123002330f0c070c81864343014338086070641832041818198206000643fd20fe807e9f86fa02fa407d21de80de902f4c33d013d201e90f740774e06e81ae9057480ba073a60ce804e90c74823a003a787da03da40ed21b680b6980da075a41ad205681969c12d002d21e6907340334c34d014d202690e340634f811a061a410d200681fa907d4c0f5037520ba901d40ed4e0da805a90cd4826a006a61ea80ea9035486aa02aa780aa072a4195204a818a9822a002a43e520f280729c3650165203290e940694c0a503252092900940f14fe0e2806290d14828a008a4385306140214860a41050005387f203f240f921bc80bc980f2077241b9205c819c9e09c801c90f6483b201b261ac80ac9016487320332702640c648232401903e9307a403a486d2416900693e1d480d4902a486520252402930f24072481924349014938092071241892044818498212001243f120f880789e1b880b8901c48762036260588198904c4806207a270744034486a24151005130e4406448122431101113f00440f8483c240e1036120b0980c2074241a1205081909c121002121e0907040304c3410141202090e040604f02040c048202400103fe307f80bf881fc437e017e380fc077c41be205f019f1827c007c43de20ef006f1f0d78057880bc439e019e204f1863c023c401e21f700f71c0ee036e20b7101b80eb8c1ae00ae2197104b800b8f0f380738819c434e014e301380e38831c408e030e3821c001c43f620fb007b186ec02ec407621db00db1fe05b019b104d8806c07ac41d6303580d5882ac405603963832c012c4316208b000b187cc03cc40e621b300b31e03301d310698814c064c6093001310f18838c018c70d180518808c43860186302180c18820c400603fa3e0fd007d10de882f400f443ba306e802e88674413a003a387b403b440da21ad00ad180b40734419a204d018d1e08d000d10fa883d401d461b500b5101a887540354702a80ca88254402a03ca3072803288694414a004a3f0e2806288114430a010a2005187e403e440f221b900b91c07203b220d9102c80cc8c132003221e9107480348f0d48054880a443920192302480c488224401203e2383c401c4436220b1003118744034440a2219100911f00880f08838440c2034220a11808407044182204101811c102000221fe107f003f0c37c017c203e10ef006f0f02f00cf08278403c03dc30770037086b8415c005c387380338409c218e008e1803807d841ec207601b61fc16c006c21d6106b002b086586096001610f308398019870d3005308098438c018c302300c308218400c03f43c1f400f421ba105d001d0c3b401b4205a10cd004d0e01a01ea1075081a806a860aa002a10e50832801287c3140114200a10f90079081c861b200b21019087480348702900c908248402403c43071003108688414400443c3840184204210c100410c00403f820fc103e00de0e0bc003c10ee083700170619c009c100e087b003b07e06c01ac1056080b007304198302600c608230401803e8383d001d0436820b4003418750035040a8219400941e01401e4107208190069060a4002410e208310011070c200420801043f001f0303c00dc082e0407003b03e0d8005810cc08260006043d030740034086a0415000503872003204090218800881802007c041e0207001b01e0b0003010e8083400140619000901008087800380703000d008280404003803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd430b488270c75933f41055a4ab2613b21e789964c206c3c360c1b048d82f1c2ece26209c64c5c142fb128c98451858a4569120c99c048334a7e931653066982f8c3dd61ef305b54ad263f2609dd0fb587bcc3f552d498bb885b142ca616f10b228264469e20cd29f24c5dc472e21df09b24c7ed419063a49862a8cd442b8532498f79830aa44930bb512b88cd4418a9344986a1826624893165304a18a98460933e1106694812615e60c6a9fc4c587415ba08dd13c4c7e4c77132e310ae14ae262e5215c099c4c286c2c36095a9ec4c24e412f12d89840085d043e820b6505ec8268a63131fc104cc486263c121ea5194882b6a6d131fff059585aac195a09f49944c2354126922898f2982b6c2bb60c1b0f8d8339c11ce32010ee9826b42e652f09848d8786a6e1332010f5249c263de62b089d84c33942f292b098b258586266131e83066948c262ca60cf304f982bcc2be6176b1d04827ac676121098579833ca7c132ef10bb54b82650e22c709b04c334c11c609b29d04c587418d6176b05618f026167a17929604c5e4c19a6176b1c04c2bcc2dd528098b29831ac2cd60af30af985bac11d60cd3047185e4a67e316530679827cc15e615f3063585dac13d60ac310f8c5e4c7de308b306694bbc615e6170b163849bc63de61eea9d78c58741b3a32f185d5857cc79e3088b16384b3c6190a16c49a78c840415c60c689c78c58741732094b06a582bcc3de60c6b0bb5836ac158633718fc988dc63eba0d9c9eb8c2bcc12952d718af9859ac4ae30d431e384e5c62c3a16530b858222c15160af30af985fcc18d6176b05d5857ac6b613c7185da8270a58e317710b6282d2412921df09438c594c2e160a8b057985fcc18d6176b0af582b0c676317930fc98238c5b6317d306694d6c63f260d9d0fae8348c1586094306694fac61a460cd29758c2bcc2be609ab0b75859ac55c132b18f0e820f449613cb18400822843d4216809258c28f42e6538b18f748316461630b190ff4482c611fa25309f98c7d642d892f318554832a42f0927318f0e82fa42b7a1ee89998c200413e6178b13b085a026a6315f30475494c618ea30609c98c26ac1b392931912087ba262631fe9052c484c61b3a3e318579826aa5c63315104754d8c62dc60d9c9318c2c8c3f253a318fa485b12546316f704f18203a446338310fb54f0c615e6176a9618c5dac68630af30465490c614d638318f7982caa50630b830b994c0c610b63051058d826b46fa30827050e49f4612361edb0f044af4612361f5a99e8c794c10361e1b060d8246c178e17671e488924263a31e1d0f5e85af42ce52ed18f2982b6c2bb60c1b0f8d85fec178e08e70f5282874183a09ad18c84a3463ee20a4910c887a94135a0a07050e87c6c184d2b51842a8cd462cd615f305e54f54615e615f304d5859ac72a30d9d06418570a62a315f30b35485463ee21e530f6d8201c3f8e1767124887824183a0a490fb687a9416661dd29c28c201c3d4928519ac887a9260a31f710f2985e6c10b60c1b058d82b6c1ace08270f048774c3eda0c1c9ac8c23143ba52591853987a9273230a1d1088834d263230a730ee9486463ee21e530fb6829243ba61ea506b38ca46183617fa9148c246c3f8d3c91860e826b469231f6d0ee9492463f8e176719008287261231e1d0f138599c16ba3711842987af414a53b118bb882c242e1216329188c20042ee208e10670825424a2316c50b298db0474c215c29088ced84170d3e1185d5857cc13d536118fb88794c15b61fdb06b38cb8244230c1b05e34f04618020bc71ba08306c10c2166111b04c04617a61dd29008c58742ca60cf311f08fe824fc3161d0b2985c2c434223e185798300c140628809af0c78742bba1fdd05294a7863c8a099898f0c272c2b960af30f79831ac1b561eeb1570cdb047ac132e18f048774c79c309b106628592269c3080105508850271c316d50faa4a386108a1f790b5c48386100217010fab8f5826ec31f55055a49d8613520ae89db0c586c2f8d2b618b0d835ea66c30c1b11b0c206c18813d618b0e8594c62c20a0315308870419a531618b62858742ca616c304e18300c74c30d7306694a9862c3a165305018fc8278c31dc3046b835dc2b9e085f05ff8c186434239a09030c5d243be13fa18b62858742ca60cf304f982fcc15e615f30bf9831ac13d617ab12504e6862ee2252118d0cd4843be121a18b62858742ca6170b044582a2c15e615f30bf9831ac175615eb1250cdb0419a60d7310e08270c7e43164306ce4bc862ee20d9f0ef849c862ee21fff0b4f877c2664316250b6248c863ee208c90664878226a430d490b62494862e9216c49c90c350c1385292185ad87d6c1836091b06b387f1c4c433201060e4e8863c3a15fd0b7e82d72444317710b62858742ca62bc106a485d242c4a15c304e18200c2c860d9d0fa9877c2578316c50b0e8255c3eae0d9d0b128590c138539c18bb88594c13e20cd290e0c5b141ae608830ae14db062d8a097304a18270a55830a830ae14cb061a8616910b5a4f3061ae20b7105d88930612620c409c60c350c2d2216c30b5a8fd0618d60af30f154dd063c3a0bc70fe38306c1236081b051387d6c11760b5d05b885bf444821de890a0c36842d013e41857987caa5c830bd10b384d9063de60a6a9320c3674748316810bd585fcc17e5224186008787416d215bd06208e1062d820be89420c3224143930418f7e877a240830c1b048d8206c3eb62781862082ec41ae12b818bb38c8046d012381860087d6c1176298105b885b043dd1298186008786c3eb60c4106d8835c26d031f9b0f6d87f1c3ea217510fb883074143a0c490b448782271030c1b040d4a20618d616c29840c5f743dd1208186008786c3eb60d7105b8836c456031e3106204cc063ee21f3b065d8306c16360adb046d878243d620d709080c250c2f313e018b6287a0c190a0d189300c25a418813a018b6285d641431320198008794a44030c010f0d859ec16f60c410aec878c42e7130018bb987dcc3ba5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c10454859c416ba1eb1069e894562d8a161d047e82df43e7e0b3f0fc78597c2f5e1e3f0b1f833bc1b3a08f906518278c13563c3106c94a0561002161d15f283694174a165f05d7831d441892be58bb885b1459ca15f1048b8585c132e1f97047c8328c18ea1f930bb5823ac15e615f304d585bac2cd636c110704b39664ca30e5063b825dc4b4a0bd69872c5b142ca62b6515328234c3cde28a50fdf4ad962c3a165305e185f0c163a0aaf0f9f87a4c18ea176b047582bcc2be6170b04d5859ac44412a659e528a49264cb08010bb885b142c3a09c905e487b5c2d1e1f0f0b27823e419461f930bb587dac15e61ef30b8587d2c3be21fd1041c496962ee216c51e52827c43fae1f370b5b823e419460c750fc98ca962ed62eb104754f2962d8a3b250f0f85ebc2c7e28a5847c8fb12614b1e310b3887ac42bb222011f02822e2764b16c51298826bc2e3e089f047c8328c18ea3fc50fc94a4962d8a0b0f069782f5c3c5e0b2f063a8ff14504a1fcf0f58859c43c6217cf1212c23e419461f929412c5b143ef209e30bc94ff162ed60ceb0579877cc19e609ab0be58d38471b13dc5846a82cd25b8b176318484d7162e9a3b5892e2c30743d4a29c5861387c6c140d21c58fc487a927d8b0ca31762c7e4c6d8b176b1362c2bcc758b170b1cd04ab163c3a17551c628577416b92cc5843a8257a698b179516b882f2a718b1e1d04aa826f42ea920c58b62859342f9a179505af85f2c11f20ca30ef9833ac3f252d458b1f825343c7d25458fb88206c3c360c1b048d82d6c178e1edb05b88e6e414392a4585b88af44492122458600830b416e20d71060e87b043f620d8d04aa481163ca60c3105b882d6c3eb60c1b048d8359c100e336912484b6163ee21e530f0d8cb2412360b6d0f6d85d9c492235690f0449a1610020ba11bdc4aa162f26176b057982d2c119616d90f5c4921618021f7113dc831043c6234b905b882d6c2eb60c1b0b0d82b6c14f60d7b05d3878242bb208b90f5682eb42e723e0585548258a5c0b08fd18304d81610020ca104d085a02540b3a211b0c4c81616b61f5b066d8306c12361f1b05138359c3f8e0967169c4ffe65eb2306097fcc7f841306091893fcc291419a53bf98f838321c150e0c1b048d82c6c144e0d670fe38799c5a7131f9863a8597a43f3170b044582bcc2be60b8b05d58a8e42dd132f9866987a0c2c313cf984f58dc6259f30d430f614d3e615e60a831c984e3e62c3a0cf304f982fcc15e615f30bf982e2c18d609eb0bd585ba46e320d9d066e8570a4af30cf304f982fcc15e615f30bf9831ac13d617ab1b8c8e54254f3161d05058f56415e60c831c984d1e63c3a171b18dc87c6c13fa0afd049382d725f730a4306ce4dee62d42168093dcc7dc410361e1b060d8246c16b61edb124882dc473730c890f044a6e668621eb898dcc206c3c3632c9060d8246c18ce17671b0c8924265730b4b046585b642d712cb99b1c8200269731f7112488287412360bc70be3859ec1836161b0aec82b6c17b63f690f0482cc413112d398f0e820b4143a0c1d1b0c8c4e615fa09fd05ae4f8e6145a1e3105b84d8e619e62ea90b404e8e615060d9c951cc58741afa2998911cc5eac1b393c398b29826ac17560af30af9831ac13d636c11fecccc244a212fd98b0e8594c18060a030f614af662c3a2f591b8c8315410aa15c3046e8fd6273b316c50fa4857da63b30801062a8215471b20b65068a8e90275b308dd0b9e8367265b30b650b4048b664fc239a09e6ccc18459b3325917ac4d3662ee227e118d04e3662c3a0c55042a835947eb3091506ce4bd662c3a177d04be8367276b316b70fcb8c1841a5d235986a1820ba7ab30a0b0b0582bcc2fe616eb0f358ea6262b308d50b9a4856618021e1d0be487f243dd126599b8c8e96670121dca952cc367464b30bab112cc57cc78b3088b1cd04b1663ba6345985d68a16248b3098905088f66250b30ced0ff64c1663ca6081b0f0d8306c12360ce70bb38cf2257331ead057688e6611ea178c9eccc230c1312091105ba4966674621df69cccca464492129998fbe8367263330c41055482ae27d330af30f7985bac14d63a999b8c8570a5533091b0bb34ca661ace1dd2914cc23dc14620b71184c8ad842eb538998516820b417ed30998600878742f9208290b9c4dc662d8a165304b98e98256330af30bf54cc662eb216c4918cc78542d013d198439833b25a331f3b0b9385ff43bd139198b1c829e25233091b06434c46616da1dd2908cc2ed4142a39e904e14d8663ca60a530629878cc2f661dd2910cc7a943c720a78960cc2bcc2be616eb0b358334c3d0615c2900cc28541a8625710635859ac15e615f30fe5878ac17960ab50bca859943ea939e9863582bcc3f961e2b1bb04fba611d617929774c59ac2be60bcb050a85e5255d30b7115e88ae0245d316eb068c82bcc149534e9860087dc410360adb1874c310414221e089fb4c300414360d7b0620833041182173899b4c2eb446d31ea50ba28774a5ad31f2306ce4d5a6175a1dd292b4c5cac2be60a2a94b4c81242b8531699eb88292a42d30c010f0e8230c3c361f5b045d82dec3e4e0c410b94878c417d227310f74859c42ffa1fb90eee832e25f530c2d0be6858fa4f5316530be982c8c2b860c750b1f4f6a616b60c1b0bbd4d6a61802330106b887ba416b6172919b04faa652420d709754c20042c3a165304a5826ac1b3a2a610f018c624173134a98b0e8594c18060a0305614c2a63e461df49054c9cc416b93f2995a88570a5e530be9139889ca63bfa0b5c9d94cf9042ed52b298f7e82d7266530c1d1194c5db43c113d298fb88794c168a17450f048774c2bb61f1b04734f8a62ca616eb19844d8a613562a611d14c3464158632299b208592a445328290ae14f0a615e61ef30b7582fac2c660cd29414c9c2414d5302984bd835ec1836161b056d8359c3ff623211b844cf262e661dd291e4c59143be13dc99f0487e4a5b9315c31b608cc224b930801100885a02539308010b0e82e942f4a) (ReplayFast.packedGroup 6 0xc0106b882dc42d622b009ce1c930464c929c385828e90a63871f3110e1c26c43d62094f1b61c323c504a09e31618836e265871f710f2987e24198a0d7105ad87d6c1836091b06b387f1c5e871dd31ba1c5ab43fd9274394128278c5372176a99a1c5dc42d8a16530f418334c2dd615eb057985fcc14960a8b0ef885f84110a0a189d21c5dc418d60a6b057987bcc2e16164b0ef885f84740128438b62878743ca63a83100187de476060c8f053487ac463060c1b0bbd87e9c1af20bb30ede8344a63070b5b0f9d85fec2ce21ee9069c87a92750709c30ae18210c7606348314128cc0a690716530bb582bcc119616eb18018323c13c61eb90f598cc22760716c50fbc8cc0e60060c8e9181c594c11a62d0384ab8d40e18ee25039c7e8d2a27207161d0efa87a4c1aca36309f01c800c138615c31b608ebf42ed60af304d585bac7ac12c03861285b126807161d06718310c46e21e929801c29a44ff920038b358eaf42be60ce31f7449ff6517a2169048d85aec10f60807052c8e2f43d4925fd8b0e8594c4e9a3b3d066982c8c43821e93137ec2cf41b393afd8b0e8594c2f261f93045982cf44f521f5d175e4e3f64d8a0c6a947ec5b142c3a16530fff8270c2b8623bd04a98310c3d6608b30bc985dac3ed60ceb057987bcc3be6098b05a58232c13561e0b0fa582cac2d5617cb0434836741aca1f5d066e8320c2f8a1795065682fd43dea0831044685f6417721ed891dec58742ca63e29057985dac2f261f930b7182c8c3e462ebd86698f8441b3926bd8bee82d72757b16530635859ac15e615f30b75823ac4c620cd29c5ec2a143fd128bd8b58859a43f22164904ac828ec16360c7a9d9ec5bac13d60af30af98772c13e62d4c9a9ec31ac2cd60af30af9833cc17962d4c9f1ec30043ca61e730fb982494164a08a5055285dcc3dda354d1f988d3742e7e1e5f0f9f8265c3e6e1e1f0fc7822fc2cbe084f0ee98359c16ce1767060d8586c12361f3b041d8786c188216b10b2487e442c421e2f0bda88b642cfa1de89a6ec20041802161d0f2982ed462ba09a506d282e942f1e15df0fef8774c11fa0b670bb38d3142c36091b1166828ba62bb08fd0400830042c3a1e5312ce87b242b921dc905c782b3c2b9e1dd305b385d9c2c36091b041d8786c188216b10b2487c443f220b0f12b88350c18d63d7106cc4967610021e53140e828042c020da1138e88a743b9e083f0bff8b4743ba5229d924e8bab42d9e1ddf168e492762d8a1e530ee987ff41afe3aad1f1687de46559271d8b628770c17fe177f1f1687de45e592d1d860082d9c2ece161b048d820ec3c360c410b58859243f223c1d063f82abc16ca22489e0ec594c5d5a08d3120ec8b64115d381d850a8d312503b0801060085dc43ca60c751676833842dc20c17054b8355c11ae08570ee982d9c2ece161b048d820ec3c360c410b58859243f221617050a895c41a863ac89676c20041802161d0b298794c5ada206d0ee182f0c2f861dcf041f85ffc3d261dd31ad685daa5adb0c010f298275c1a6e0c77053b835dc136e16b70ee982d9c2ece161b048d820ec3c360c410b58859243e221f91100c82f5a40db080106008794c5d5a1ffd0b678777c17fe34a90ee9831ac6b5b176705798246c19e61e1b0b408770418812ead8b628b734184a3e2c9d56c367c5c0a0cae9956c78743ca608c3068185c0c2f3a085d05f7829a414b2212d0bdd4bcb63c3a1e5304618288c3c461f9d062e87fbc78c21eb10b57879e414d2177b1096c306c5a313e2d86008794c719a0a7f0baf821fc3c9e171f0ee98835416ce1767141285e4c2c36091b0b7787d8c10761f7b0f0d87ac41af20c410b10859225b9b0c010f2985dfc1afe08df044f8353c3ba62e0505b385d9c165e161b048d88b3610761e1b06208d3362d621f910b244e3362c3a3fc50bc987e4c2dc61f2306ce89d36135617ab057985fcc3b960bf316a6cd38463b1354d860085b143c3a1e530f40826041b020a411b4687ff41a06170306ab829dc159e0d9f0aef85ffc1afe087f0b9f823f418ea1f591fe28a0945c0a0bef065787ac47d1a096f0f18859c416b60c1b0bdd8863614d20a589f46c5b1411f225549b46c794c7b2a16991186859f411fa1e7d045f8774c60520d670bb38306c12360b5b0f9d8369c2cf61de91852829a44a29230d9a868d034663223f49a86c20042c3a1e5306d282e943fbe165f0ee98c0a418ea0d670bb3883141836091b1dfa82eba681b1e53040b8573c64ca1dd318148359c2ece0c1b048d8efd616b60da70b3d8c29247eb08010b0e8594c71ea0bc30be187d5c12ee1f3f05bf87a4c18ea176b067582bcc3be60cf30be585a0469c20d15042a4e3d63ca62e550ee98c0a41ace0b670bb38306c2c36091b05ad8369c3f761f7b0433859ec614a09d910ea8a9d46952097f0ef7859ac6a622824953ac5b142c3a38b51dea8245c10ae09970fcb8345c11f20ca3063a8278c504a176b0fb5823ac15e61ef30af98232c13561f4b0b358270c2b8615c50be28210c456a167105e8828e419ba2fb8915ac7dc43e62178905dc87aa412b138b5840085dc42d8a161d066882b442da209f1068087f5c136e1f370b5b820dc11f20ca3063a8278c504a176b0fb5823ac19d60af30f79857cc3be6098b0465826ac2dd61f4b0b3585f2c1b72083904e18af6419d21f3d04344ef565baa1e1f0f1f833bc6d8a282496eac31d475aa086f063787abc7f8a282490eac78743d621e79053c821f41a253ad58b62823e44aaa171f05df88354504a17930b7787d8c3d621e78906ac5dac11d60ceb0579857cc3be60cf304d585bac2cd617cb1a708af624aab0ca30fc985dac7f8a0af3044f8eb125cab16c50f0e8794c14461e23046b835dc17fe177f045f829fc18ea3fc5141287fbc3d621e790bbd8306c16b616710f188909416dd3d959f9889a543b8608d706bb8573c10be1fdf05ff822fc416216ae934ac30043c3a1e530ee98c0a41ace1767060d8246c16b61f3b06d3859ec3c4e30a5140a859f417d2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23db0f878f44c58760d7105ad85d6c3eb60c1b0b0d8246c15b60a7b0bbd87e9c15f608070fe38782413b20d890fa28c9943d4a3d3b04a785db43fda16ad060c85e127a7716530b868f8ec191e1e7910ea87d8c3e662c089f1dc5b142ca609e3141285dac15e608cb0b7589fe43d712c3b860087dc43e6235ab10e18782415b61edb060d8246c16b61e1b05b88964c188123db860087dc455b61f311ad58870c3c120adb0f6d8306c12360b5b0f0d8ac0416e12adb8fb88794c1ae20b5b0fad8306c12360adb06b38201c3c120d890fa287a943d0a1dd30f998a70c46b733430ae14f56e3ee216c5047c87de43e1e0c8f053488e041a8a3301048d87b6c2d76087b0403878243d4a1eb11c5887e446b51385b8fb885b14139a0c2d0be6877b42dda09ed04a78593c6fd6229b047c87de43e1e0c8f0534835144d363183060d82b6c50861e08934dc7dc46b561eb113e8885a24537200304e18210c53d6289b1b4587c3a51371f710f298bfac3c120adb0b6d87b6c13b615db060d8586c12360b1b0f8d85fec12b61fbb04f387aec11ce1ea5120d82a143d0a2e730ff48774c3f620a59063c859ca48370c010f5282a143fd21e590b10829625fd71f4514214dfae6ad626eb1775859c43eb6091b04038fbac3e1e16850f528a7ae3f0a0d4513a18323a7dd73d1318c94bbae3e6235ab117549bae2d8a08f90f8785a1466e522eb86008800c2b86368b0f8785a145ed61ea50bfd8edac66c12f6b8fc28351466260c8e9db5c7fec2c360bdb04c18262412220c4e9ab5c5b1417a20a310f87823e451c5216b99558e6ac6b46366b9d3589ecc50d53a6b8fb882fc44f7226ab1e35c30041ae20b711ad5830c41881286b860085b1442a2091b0f0d87d6c1ae20b711ad5831043c621f0f047c8c9ca6b5716c506d88d4ca7357164d10d589ecc46a521ab8fb882fc44f72332b1355c7d6c12362aa312484caae3ee21e531f3982fc46256164d13dc8ccac16b61f5b060d8246c1ace080712488c8046495332b8600835c416e2163106188593c1882094d15b94c4ae180216c512e58c8041ace1767060d8246c16b61e1b13e58ff2c16e20c310518831043e1e08f91f994ff2e139a0c2d0be68f72a4f97167106b8858c4139a0c2d1ee5c593c129e38130fc74972e3ee216c50f298d22c3e1e08f91e898a32c7e663f4b06b882d6c3eb60c1b048d8359c100e324b12484a32e78962b8b1ea58fd2e2f9a31930b278201c1946091b187187d6c5c813d4b860087dc43ca627b906b88310416b61f5b06188306c12362a4506b38201c64971e8905d68a14278970c010f29827345b0a0c41061882dc4548a0b5b149082eb418360b6d194c4ae2e18021f711b4589ee418820c3105b88a91416b61e89060d881143cb61fb09b45c5b142f9a164f065187e4c3ed61ef30fa58e32269170a310b428cdcc4de63ff30f988d02c3d4a17fb0ffd8201c1836161b048d8206c157617bb0b4382f6c170e1f5b05b8827342f9a094f0b278800c2b861f0304c18313c1b5a2b629a05c7e141a8a0c8f124285ae4139a25129ff9c794c5ce61671048d82d6c2eb617db040385d9c1836161b0f52829ec118a0d450ee985764175a3f6904c449bce3ca63f330b3882d6c3eb60c1b048d87b1c1ace08070fe387a94118a1dd305d682074143a09cd06764adce1762094e99b9c5b143ef20c8f06a287a94100e091b0fad88204185a2e629f39c9ecc4d652e7386008786c3eb60c410f18859c264e70c0110a88246c3c361f5b06b882dc417a230e306518593c12623f33062049ece18021f7119008359c2ece08e7060d8246c3e360b5b0f0d8576c3c120d891e11859346e4526b38b628d48446a63233179987c3c64ca08f90be68854412361f5b06b88fcce176229329799ceccc2f9a31330b274ecce2d8a2151048d87d6c41020d711a99c323c17621f791499ce8cc129d313384e68253c62262e3384e18570c3c8633429d19c7cc41b6236c29919c300461a609cd061685f34129e164f19328874c18821e3112e98246c1ab61f5b0b388f74c42d21fb09ee9c7dc43e8a084914214974e3ee21e530f6d8201c45a521d38fb88794c10361e1b060d8246c2ff61edb1169c5d9c3c121f45142187db471a71ea50f428774a61a70c0110a88246c3c361f5b062082dc43c620931193248d4e18021e1d0b268854412361e1b0fad8321c3c4e0d7105b88914c188209310f608593c2e9a1f8f0baa8e3144e512453860087dc42d620d2105d887824129e0adb04a6835341836164f0fc782f1c12aa0a0d050e4964e17a2093114718593a6327165304e685f34129e164f06518800c3f2609c30bb587dac15e61ef3046585bac3e960cd30bec87acc11660b050f5c87a941a8a0c8e9989ca094586216b89e89c5c8c67463f630fc94944e129e08cb1e188a092622716c510018771474852e138b29828542f2a1dcb05e582bcc2be616eb0b358d04e19a61e4304e14e04e3ee2092505928c8042bda0d6705b385d9c3ece08e7060d8586c12360b1b0f8d82d6c3bb60d870fdd8786c3d7609870aed831d445c61e0906c48af0a45c72e6310018570c3e062b6304c18313a51c70ca31871c7e4c10723f638fb587bcc3e9537638600824841442095895b1c300442c609890b38824441a220c410ff48248414420c5890b1c7dc43e123dc49731c5b1411f21f790f878323c1462216906d8859c258c70c010fb885d443ea20b910bc88c3a240c70b0f0bda8d48a5f470c010ba887d44144208c106204ce8e2d8a08f90b9187c142fb135a3861682ed43f1d39a3947085b12534716530f8582a2c3de617f306a5857ac754722a306694aa8e1b5a0875062748a8e2d8a094314f04b28e2ca60c910f4c8252c1a960af30f79831ac3dd62dc89b91c35c416e216b104d883104129e093104a68593a6a4716c50b298350c13860c6b053582bcc3de6094b0b758592c68921ec50f228cbe278470c0119008359c2ece0c1b048d82d6c3c362bc306b882dc47b8616b11ce14af0e139a0c2d0be68f8f27b87) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb71050e88a443eb528af97d1835c2615f0a1517978b84a7e5f16830ae14bcbe4cb217949b97c20042d8a161d05b98570c18d60a6b0b3582bcc3de615f3067987e2c1356168b0b2582f2c11d6214f0fc985e4c2dba242f1617c3694174a17949217c20042c3a0d9d045e85b8c7e5209b7042b89a143c8228090b91824a2479f161d04c1888a42b8616dd1098831aa539f32cf04af876fc137e274f1d5e87a0c15062acf92478270a659f166504c18e33c4e9e15c31774825fa719f16c50b0e8594c178617c305c982dcc7711274f8b6282dcc757a15c299a7c20042d8a161d04e487724189e0bb505b9823f4596d214f840085dc41a321619047085fa2749f1fe90bdd85a9c6f6d224f8b0d8286a789f0a1d150283072689f176304294913e123608bb10ac4a13e2c3a176b047582bcc2be609ab0b358ee3e2b8609c306418bee2471f0bf70ee687fda5b1f161d18c787e4c2f2608a31b184c63e2c3a0b7d0f3e836725d1f0ca306c94da3e2fd209189347c586c15cd3a8f857282ab41269328f85e382872451f0ce3057187bba591f0b85197b4d23e3c860cd29247c58742ca6330f066985bac13d60af30af985dac175626fd0bc94cc3e2c3a16530621822cc1b3a2c0f0bc94e43e2e5a16329487c5b142ca6094b0b758334c12861e4505cc4e83e16520b5c9507c7e4c7ec61fd89107c5b1411f217929607cf0c41355340f8b0e826ac2c520d9c9407c20dc2df21fd69007c2a0c3c313ff78b6c826e25fef161d0b29826ac2dd62af695fbc57e43fad33f78afc8245a47ef2211056d4f7de3ca60d670f738835a4bef2d850bb68cb2253ef085b182882c6c2d5a37d0977bc23ac2be6166b0fac8d2a255ef3eb106ce4cbde175a1732917bcaedc536e0b0e967bc594c18d6176b0fc985e4c124608b30b9987c0c158537778f298201c2ece2e570f524cdde3ba60cc50f524f5de3ee217fb05038306c3e360adb06138cca242ef2c711f3bc594c2e160a8b057985fcc18d6176b0af5887c413852c7797f38594a68ef16530519820cc4f1128778b2982acc3d66179317188270a6f6f1e59062c85ef42e852bb78fc28351470f60c8e9edbc7dc45da21e090fa28a3444b8929b7995b8594a636f16c50b298b2dc13060c850ae1831ac15e632b784a585bac75453cb78b758334a596f098311144d2de2dd624b790248270a716f1ebd05ae4a2de3ee21e1d0f2982a141a5222370fa2823141a8a1e09056d87b6c2bb60c1b048d87c6c3e76097b0b3d8789c11ce27310aec8774c16ba0a630f9c488de3c3a1ea5181485fec100e0c1b048d829ec144e08bb0f7489cc417d20a6905ae857643bba1f389eebc787415b616db0f6d8306c2c36091b0f9d87eec3ef6167b0f1387ba413b20b29058c859e416ba1dbd052c4935e3c3a08bb0f138bca261af272905f44835e2ce61dd29fabc338c19a52f5795738de5c4f6633190bda8d95a66af1e5305ad87d6c1836091b0fed8359c100e16490f5287db45caf0d850ee94d95e64ae08d9162b8f19c161d325790318f9cc70b63dba962bc5dc42d8a08d905878a05c3be208851d218dc5c2b8537978fb88fcc447ce0d610bb08dd9c10360a1b0f0d8346c1836161b048d82c6c2ff6178705e387dec10ce1edb0bb3879ec3c12320106c48c70c4e2e09cd0be68253c2c9e200317194dc5e6d823342938bc794c11862be710a88905c3e8a1ea505ba8e85c3fda176d0fb68253c3ba60bd30f42827647a753a178f2982ccc155a1dd30b2787ccc757a235a920bc2c3c734228178b2985c2c53460af317f3c31ac2ed615c30be987e4a57cf16c50ba48c59a47cf0c010fb8826d4518e3dc706208786c12361edb0bb387824640235a319e88e59a55cf1f7105f8824246ace0aa519008359c2ece0c1b048d82d6c3c362b671bb3c30042cc2086106204ad9e2d8a3c6b0ef685d6442d620629ab3cd19c1ab229669cb3c36d4189d29678bda8c59e2ee208d905878f19c3be2170b14d18a99e15e61e831133c31ac2b853c678b6285914594534678b628fe9c161e0b5910314c19e2ece20679ab4892427f4f16c51ae38f29c674e35870bac8b7ea674f16c504e685f34129e164f14f58d5ac2ce21f5b048d8201c3d4a16850f878f44c2eb2319304da885aa794f3f311a9382734185a094f0fc78a7ac176a0c010b30821841882081b060d85fec7dd61ea50b4287c3a6a4f0c011fe38598410c20c41040d8286c3c360d1b060d8586c12360b1b05ad85fec178e0ce70fbd85d9c3cf61e7105188e3ea7f8f0c0104da8a31c7b8e0c4116c28b71c53d6094e9ee3c3184618d2dc7996387dc26b8f0c010fb887cc46b562f8705388fcc4768e09b510638a31c188232c7840d8786c1836091b0bfd89244718f1e890f524a31e3cc230c7863a87e3a418f0c0114f58253c5b0a166106204ed1e18021e530b308310410360a1b0f0d8306c2c36091b0bfd82f1c12b61fbb0b5d85d9c448e08c518088c41a448f1f710f2987a943d120b8504c28dc1a508f15c30fc985e4c7f0f08b316d84be1e7b0e2b87198c8ee1e70b6216a95c3c5b14136a175910b54f61e7a0e25871ac3c26d46cd525878b6285d643ee21e531c0387c3c7a2631070f52822243d120b8504c282dc416b61f5b060d8246c3cb60abb0bdd8359c3f8e37078ff48774c4f761fed0439886343f613d078bfd8201c1836091b040d87d6c78d531078b2987e141a8a0c8f1c3d85ae415e60ccb063585dac3de609c30bc987bac7de138078f29828c42d0a0b7105ad85d6c3eb60c1b0b0d8246c1ace0ae704038b3ea5bf71e5306b882d6c2eb61f5b060d8586c12360a7b0bbd8359c15ce08070fe38e3ec2d0a2cfb8f528e5ec118a30109c7dc7dc43ca61f0f04ec8f44c72f61e250f4482e144f761fed0ee98253c2f663e3b0f3c8323a72f71e530f5287e14118a0d450ee98323c175a387b0579831ac2ed615c30fc987c0c124617329c3dc594c119616eb0f5c8feee15c60cd297ddc592c6c8215c293ddc7dc43ca61e8905c288eee62321fec9eddc7dc47ab6) (ReplayFast.packedGroup 6 0x8eb067587bcc2be61df30f6582cac2cd617cb0afa8270c19ca173d0bca5f5862c3a1e5304618570c4e9e0a6b0b3585adc3de615f30f6582f2c11d617930fc9822f43dc616e30b9185e547e52083704db87f5c19ca0acd066a879442f420ad70bd88820412361f870bb38774c16da0b751f545918664fe161ca230c58742b86274f0b35857cc11d61793045e908047e517fa1840085dc42d8a161d2b108238419c20ae10b708255c14020b73355082474ed4215c30535859ac3de615f30b2587b2c18560bcb0475926843b8a0918a4d0c58742ca6217f0bc987e4c3fa608bd059182f54761176a18b62830942ca6217f0be996a86653e1f92b550c5b14b14215c30635859ac15e615f30f15823ac184a74a18b2996c842f2608b3065985ad2b14316c50b0e9bc841b3a09ab0579831ac13860c2523905bc862c3a1f5d0b628ca7c184a1f92a390cb1dc491d7b218b418334ab6432b3f125f5ac8613d60cd2a590de4843c866d210b0e8fca410aa4701181f5b486142a5a810b628ff7c96821f79125f5e4861002161d2f009ba0413860c55042a831ac3c2a0af30b40826ac2eca0d9cab10c20042c3a165328108300c14061e030b61831ac14d6166b057987bcc2be60cf30b2582f2c69c20c55042a878542d020b410fa087862a04316c50b0e8594c16e644412360997042dd609eb0579857cc18d6176b05d58270cf3820d9d159f8237411061f5d0fbc87a4c11662e1312ef59706f3824ec0a2e0c310c661179c184008585414865e0104e185e5418d6094105798e37c3f9638e0a760c5874fd0209c31a7c831aa8d83161d238092d049a8244c106ce826ac15e61dcb0635825ac2ed6085504e194c04142a6c40a260c58742ca67f412f008270c10aa0a6b0b35822f492017f418b0e8594c2e7a0b3d06218215419a617cb0be9877cc19d61e92a5a0c5bac13d60af30af98772c18d60bab36a0cde7c13854d418b0e8594c828208550ee585f2cbc020af30ef9826ac19d66f8106ce505061002161d232082c542e7a5e0137408cb6418a946418400858741b3a09ab0bd582bcc2fe61dcb05f98315416ca2318b620c5b142ca60953163b87de47fbd4441a6c096a02f083161d0b2999e042f2a166505b2835943eaa0d9d1c6f9be0618860b3d066982c8c3d2567818400858741b2a17c10b4087904f50253818f9182772c7030cf304f99f60615e615f30635916029b0334e104f98e3f42be645819e7c8570af3031dcb05e59780415e615f304d585bac2cd6326ebf40c594c3d06348eb740c33ccea0209f2bb40c5a0c2cca17951e1f97802f503161506ce56a06100216c50b0e82dcc2b863f291d24831ac14d6166b057987bcc2be60cf304d58592c11d6508106ce9c2062eca2318a840c20042d8a161d058a822f42d02179305a087d043b8a0d18a380c5874110608dd0fae8315443be5e00a980c5b142ca60cd31247822cc11f209a30f495d40615e615f30635827ac8c01790185d5964062be609eb1a47524063de615f306b5823ac3d26220f166f578063b960bcb0579857cc2dd6166b2300cdc6413857a019b408aba4123616310f0d87d6c53ee28aea100c20042d8a161d05b98f9fc123a23091342885fc68ee2c77057985c2c3f16094b10ff85cf4167a17930fb5823ac19d61ef30af9877cc3d96166b0be58570c2f2a168304a08339243ff08010bb885b142c3a165304e1829ac2cd61ef30af985a2c2c961ecb05e5823ac2f261f93045e832f42fa617230bca8250419ca1681049482f0462fe3e0110a7830444791317f8bcc8853a42ff280915674f9fe2c3a1653159f892fc12a62c7f193fc3674491e24b704d54b1fe7f120a83040085b142c3a16530ae18cfc418d60a6b0b3589a1415e61ef30af98262c3f16094b0b2582f2c11d617950bc987e4c2f8208b30b6e85a042c823a291a5f8b524110a3e489a5fc5fa4401d24bf8b0e8594c19a62c770579826ac5fee0d9d0fc98b8c443812b3f8b0e85bac13d60af30af9831ac2ed60bab19b88570a627f1f710b5687a143fda2a450f5282d147dde1e08991fcda04447f2bd106b84f0fe2c3a16530b9e8310c2f2a3a5906694c0fe1b3a3e310ee54ff7e2c3a165312ef836741b560bab0f79857cc16d609eb05f18f37a4bbf161d044187d747e921e9290efc594c3b9617cb0579877cc2dd60ceb0669822cc3d253cdf96d887a4a59bf17d304d14d37e14861e4317cf4e37e100209c3063582bcc19e61e2b0b4082f0415693b5f8b0e8594c1b3a0ce5055e82a4c11c60cd30b41858cc15aa0ab490afc30043c3a0b7105ad85d6c3eb60c1b0b0d8246c10360a27044d82bec100e0c4105ae87a945e6215c097cfcfc7c19a5379f8b0e8315475b2085495cfc2dcc2d89339f86ce8310c19a53d9f8542834a4446d359f8b0e8594c6d8a38fd0fc98570c138617d30fae8923a4d3f16c5057c87de42ded329f8bb5823ac793f0af30af9826ac2dd6166b15374a27e148609c2984fc21a41771209f9c7e8570a7e3f161d0b75827ac15e615f3063582eac72a1231f8600878743ca608c306208dd8c12420a210681831643fd20d850ee9821cc403d2a1f860085b142e1e0b7314c0831043f9e0bb1180f4a07e1186201e980fc8fbc165d201f9ef787fb27fdf1f710f0e8230c3eda0c491bbb87fa46f6d23ef906a8a0927bdf0aad05ba4b7be3cb20a590b108214273df1e1d0f298308c2c46090c9f77c794c1186276f067a82db44f763d990ee98262416ea0d11041a82c3418c6166310ac8fdbe3c3a2f6f85ae8ddbe2d52273093b7c30043c3a090d0f06828f472de09890560820d41029396f8f29824cc2d0a0d6290b7c3674188609c29737c300418b61f3b1c2085cc254df09c31937c58742ca61e4305218334c43820d9c9c37c2ec419d9286f86008786c3eb60d7105b885ac4498127af84298314c3bba176299d7cfcbc19a523af9d1082fa27b5f0c01046085cc4155a0b109cd7c7dc4137615bb060d8586c15b6175b0ffd87824438a0d709957ca10416e122af8fb887c242d12)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x168105e09e10476bd7ac98b0e8594cb1924ac986ce826ac15e60c6b0ae191e4413855cc9848d8201c2ece2368ba64dfe8419dd54c98f2982b4c68b144c98b6287de4eae158c98b0e834f4167a09c30635829ac15e61ef305a587d2c3dc65748bba4c22a4188157498f6c9fe84b69147498600925243ee15b498f0e8594c2dc608e3066982f4cfb12684926a49c1241ae14d49860087dc4ac9261490f77836c43d620c4124a4c5b04186227d1126b585261802680905d887b6c1882091b3b24c5b0449ad56498fb88794c10361e1b060d8246c2ff60bc70f6d85d9c3ba654490f7782db4136239b90ff6551263ee21eb10ba28782411121ea4b424c787416e2704985ad8236c18360b1b040d8289c1976678905ae5de2616da0895052659e2618021dfd05f4877a4185208a90f948ce8c188209690f575f62618021e530677878fc2f620d7105ad8306c2ef60d0706a38359c3ba60b6d0ba2829341af20b210b4a5ba2612361e1b17d15da26fe1246893484835c28d130c010fb8824842d621e090644822249912091b045d8789c74421de8a644c794c100e1fc70bb387a9463221fecac44c20042c3a0b3d045e978042f2a0941042a5fc2618021e1d3fb88314c10a61ddd0b7e8e884e4120a2706208306c1b4e5d08a984c367454ce09aaa184c2dc4fa13680906b85742612621e310bb15342618021f710f0487ec41862095b112783102d2130b5b066d8306c3e360a2704b39f82674420c52af04c7ffc2cae0d3f1a7082152ac131e1d05ad8336c18361f1b05138259ce46172098f0e8206c2e360c1b0f8d8319c124e7230a604c587417e66e810bf982cf4447178098f58903c2b013296904d55a02618021f7105d8943c2a0130a730676580264b221feca004cc04419a57ff1866d977c43e360afd04b38314aafe31f710f2982dc41ae209310618878243f1208490f5287fb4fbe30b330636577c63c3a0b5b066d8306c3e360a2704b382d7413fa0c52b4f8c58742dd609eb0579857cc18d60bab137e8270adde31e1d040d85c6c18361f1b06338249c62720c52b578ca9642c394af18b33968c415fa0c52b178c5b14108a1798be78c30043ee20d670bb38239c1836091b0f8d82d6c3c3615db05b8835c4a1e30c4104d8903c618621e08bfb8c300418ce1e6704b38306c16361f1b040d8289c19760cdb062088ebc2d820b70b1b8c5b1419620c45195c575c63ee20adb11948d842eae31ee33e58555c63ee2081b0f0d8306c12360b5b0f6d82dc41ae2163104d887822fce308010bb887ffc19a20ad10b6887b443de209d705db87edc14ee0d770b008340415e27ed10f9b9aec4d3620b790b0e9eec4f9620b3d065e8270c18d6166b0579857cc119608eb3c6885ae4106e16f90feb885fc2e461f92bdd8dae4477121792b5d8c5b143d9a1dcd0616826dc2d6e0ad7057c9f2c442fe5cb1100185e4c2b861f6b1c1897b42d3634cb119008359c2ece0c1b048d82d6c8c620d7123589f2c4e56266b1994f85e4a8d6316c50fbc823e4106e20810feb5cac63dc616e3041b85ec4136d7cb1a9c88594ab96316e3067196c829963161d3e188270c18d6166b0579857cc3c561eab04d585bac11d60d9d2b989bcc2be6352d10b625bcc62d8a0c250bc95dcc617620c40ab98c58742ca608bd23188238c19a60bd30b7187ffc136e0d6d0f5a87c442d220bd734988246c3eb60d710bd887b8c106d69318fb88794c3db60c3b040387f1c2ece1dd3046282db479c21ea513dd878228c6316c53d18c7d2415ad5a318f0e8789c2cce723185ae948c618a61ddd0429508c618360a26be18c58742ca663d1059e822cc1b3a09ab05d582bcc2be60d2b0635827ac2b860cd30f8185a0cbda20cb70b5b829d4afa30aad057282874178e17c7060d8586c2d0e0b87194458f46e3a215c33ae8858745f7279010b295d7462c3a16530be98290c1b3a09ab057985dac3d2571d18b0e831ac15e609ab17dc5fb46132a58d0af68c594c186617d30afa5db463c867b20ab68c787411761e270b339334474420b5d05098314aa5a317b904e2836e285a30a4d06b8973461a8e6cd1860d82d6a99a31e1d11d78e8842c7a0a52a268c8a443fd978d18ae285b12b1a3161d0b299e644d0a240d13070885fa81a316c50b2987de419f208f939a885dac11d60af30af985bac2cd645c104e15cd462ca666510be99394419a60c4304e1831ac14d60af30f798262c3f961e2b0f55826ac10d60b2b06b58268c2c2a76810faa9bc429ca316eb3b28c2bcc18d6289eb328c58742ca61e93059e822f411c65e0104e185e5418d60a6b057987bcc2dd61ecb05958334c2d060c330afa83392d0a3161d0b298367413560bab0579857cc18d6176b04f58270cf7221e9323c8c22cc66117b918b2985f4c691d6b918b2982de487225391ad908254cc8c143918b29885fc68ee17d30fc987dac3de61f4b0fec8afdaf323161d0ae1831ac14d6166b057987bcc2be6098b0fe5878ac3d5609ab043585bac2d16164b0f6582cac179608eb06ce9524416f217930fc9885fc3dc617231407552462d8a44e10ee287de419f208f90494982442c2a1794b048db4442cca1f550b0a9bc462ca64b11059182a4c19a60c43055e87ea42d220ab4a588c58743ffe1e931c8182cf411c60d6d065a5b44619ca1fe1068c5d4462c3a16530fff824742eba1e5105418570c18d60a6b057987bcc2dd60b2b0b5587eac17d66211056e835943cca16b70f96900442c661f330669588463c3a30a90b5b85f341a62401105b887ccc16b608db17fb8306c163609dd0513832ec185220a8a008c794c2f9a0d3110409bb8416e177e18b0e8594c89c25b210f998254cc8c23f89194f85e4c3f260ce3057187d743e4608a304db820dc749216b70feb82b343ca61e510bd082b5c2f620d311040835c4ddc3091b05ad85d6c11b61edb0bed8201c3f0e1fc70bb38306c2c360b1b0ee98311c144e1e3b0f038251c174e0cbb189f513862c3a1653048e885fc12a60bd33eb0983862d0617d3061987e4c3ed6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6b047587bcc2be61f4b059585aac2cd61fd90efa857d4178a0cad0f6a827542b8566058b6287efc19462ef70fc95a8161ade1e6f05d79b012a40b08010b0e827241792356b0b275b0162f6a16c5160190014d00a33193c02df9c4b97266b0b402c7d64a00a08a32d505401610de1f232d50500162ee216530602858142e3e09af06518a83acff31f9b0edd8201c16a208990fcc87a92e7f317710b299dbe413860c6b057985c2c2dd617eb0ef89aee419a545f98b298201c3f8e4c890f5287fb417a61f8505369dbe4bdf309c3255c93be641920c6abb7ccd37c2ca556f98fb882224130a0b710ff482d6c18360abab97cd1d242e6152f984c18ee22c5f31dfd159450be62d8a1f79047c9d324410217aeba7cc794c3f8e17671a4887fb2f1f3217f3e58563e63f620d70b47cc30041b6209210b2c82b12c1f31e5305ad87d6c52420c1b048d829cc1ace2066b3bcc7dc4100e0a07048d87c6c3eb60c27195754de63ee208890f448a912faf31f7128bc8246c99120c890f5682dc42eb60cdb0b0d87c6c174e09671a27545e63eb617a70b3382dc49c720852b73cc260c413d4e798fb89c9e412361f5b06b887e2410921ea514e287fb2e4f31f71040387f1c3d4a0a490ff6571e63ee221912fdc8246c3eb6286f06b887e243d4a1ffb05038586c3e3608c70613831b43fd95fb98f298201c2ece3376bbdcc7dc4b4625609048d82dc419124c88b5dcc5b14128a7eb8b9dcc794c3ba663b986b39ace416cd7db98fb88319c2cce0967060d8246c3e36081b056d87b1c3f8e0cdb05b8835c4191241b9b4048a162fd73096d04d957ae62d46390eb75cc300416e20d71340493424b5720a210b2c56ae6180209210fd852ae6138609b3158c831aac573081b056d8f70c3c115cb98f0e8794c3ffe1f6305fc9a7c4e8b20a5d0f2e8274c1aae09ff26049d8e489920beebf9cc7dc41ae20b5b060d82b6c188e0d470f04823d42eda084cb59cc306c2c360bc704e38a162c6730c010fb885fec3ff60807060d8586c1236081b056d82e9c3eb6166705b8835c410a65d09062085ac43c120a31271cc58c42ec57639a12c9a8e2ac730d7105ad8306c14f6177b15645a8e62c3a1653256c98f643c4a4ac90fb8858743ffe0b3d045e85b8c11c609c306bf831ac2f620af306b8878ac3d560b5b060d82b6c3fb60a7b0bbd879e413b216850f04836242eda0d6d0b2487c443d6963d98fb885874f2d20b3d065e85b8c13860d7f063585ec415e60d710b858252c16b61f5b060d8246c15b608070f5287e14168a0d450f04832bc1212179906488bc8295b30801060085dc42d8a161d0b2982494164a7969059e832f42dc608e304e1835fc19a60c6b0535859ac2f620af30f79857cc1ae2170b04a585a2c2c960beb047582d6c2eb60c1b0b0d8206c14f6177b06bd835e43cf209d90eec832143d06665904e282a4c19f20a6904b4832bc18821799052085a0412521e91068c8ec443be16659860089d3c3f26087f0491834c4157209690b948310284b316530616827342e7e47e906bf5d16687d20925059296064d0b1785985b892a641ae168598fb88794c98125b990496834b4fcd244c904f79e5a42dc6167f0bd8835c4b9a2084cadccc30043c3a1fff32cc87f24105208cf190082d9c8992161b054787dec2cf16599bc8c9ca6464020d670bb38239c1836091b0f8d82d6c3c3615db05b8835c4d0124a993d4c59a667b860a310f045ea66899279690b7187bba953345190fb85ca662c3a16530fff913242bde4ac90600878742ca61e530fff834f42dc608e30f3f8334c2f620bd306b882d6c2eb60c1b0b0d8206c14f6177b06238351c144e0d6706bd879e41af20b5d0ee9827641b66084d0526823d416421e6306988c6628a33780914c05e4662c3a16533cb482cf4117a16e304718270cbc020cd30635829ac2cd60af30f79857cc3f9609ab0fd5823acd8320c2d04e6878fc10ae1e8322205b0663ffe16570f3f857342d9a0d3f32b485efab0331e1d0b298794c3ffe1e23046b877fc89921fef2df4830b4139a08bf0bbf91fa688820ce3198456fa6f2d216e30bbf85ec41ae23da90f3c50fa62c3a1e1d0b298794c3ffe68e90f1187b4c11ae1dff3c7492b242ee21f710b0e82cf4197a09c3063582bcc2e16094b226485b8c3fde177f0bd8835c416b60c1b056d85dec3cf21f8505a2835143c1216af048485e6413221df0bc74c30b4ff4208beb474d69a43ffe4c0934b48595c2c3a1fff3cb482cf4117a16e304e1978043cfe0c6b0535859ac2b9a16cd057987bcc2be60d3f0bdf87f2c13561fab0475995a610aa79c13c205e5a62c3a4ac90b295a5a62c3a1653061682734ff4266690f1f5f9a62c3a16530fff87dfc139a167f3334c338c2dc653090669569a63ee21e530fff981a43c5a092d0ba787dfc3fda1fc7048d87d6c1ae244c904f785ec44102167f053785b1411f25cb0b034c30043c3a6da90fe4820a4cf5244c9054755ea671fa09c2b3d4df6a42f620d4f0b62972c411f2088f10ac8cc042d0a2298bed4c35c47b520978b6d4c58743c3a16530fff9eb242cae4c092264857bc96520d7105ad87d6c11b60c1b048d82c6c10360adb0bbd8289c1ace0807065d96ca4d1520d3d059e8238c16ba09c30669831ac14d60af30f7982d2c3e961ed933c4562a63e863df6b454c7dc42d8a1e1d0fff9f2c4b45208f90f04859bc168a1e7906bc87a942c720d69186b56ca63ffe4929069f52ca63ee216c50fff87ac42f621e7f0b71972c411f2166f10408246c3db608070bb3968a43c1149298fb8835c416b61f5b060d8246c15b60a7b0bbd8359c100e60290f049a0a4b45316c50b0e8594c3ca61fff06ce9f2c4135608f90579859bc18d6168504e187a941166174520045a0a62c3a0b3d045e97804bc1160298400858742ca61e5305a2879e41af21ea504ec87aa4160a1e850ee987ccc19a61e830ae1831ac14d6166b057987bcc2be61fcb0f15826ac10d61ecb0fd582fac179608eb06ce82cf4117a44612c4485e5410aa) (ReplayFast.packedGroup 6 0xb71066d87c6c12ce76b4a75ac2c6caea976b5861882dc416b608db060d82c6c144e0cbb28d25cad6180266350f40830c416e20b5b0bad87d6c19b60c1b0b0d8246c3e36099b0f638289c1ace0bdb057387e6c100e1f870fe38259c3d4a60f92c9a87dc43ca60ad33a2a85f8c118a4c893ff885a241b5a4d350b2882d429a6b08c305ba5d4d610021771047085b84fe4a0b96ac9ac78743ca61dd305d68262469d25e35271a82d72bc6b0da31af085cca9c6b54c906099ffc47b3166358f2994554c46a0ad33a2a85f8cfaf20a3126d2588d6d6aa4c35356a5f0d61746086326ea5b0d64d8a1dcaa61ac794c906a29810bd88246c2b8e1fc70bb38b162906b59d526ea82eb49fa960358b3692ae2806b37110f0e5ff5618821fed11088206a9fab4bd505d88f0442dfa57550ff682c6c3b8e0ceca5eac3004188253d5840d85c6c18361f1b0f9d8319c93294dd58f29931943ba6163106b39b34416e159d58f29828c416e20b5b0bad8306c2c360a7b06b3835ec2bb21dd30bd1822e2cdab0c0106208ce243f615ad58579834aad5ab0c010f29835c416b61f5b066d8306c12361f1b040d8311c1a8e1ec706b387f1c12ce0c410ee982eb43fda0ced060993d5410a60ba3047a53d5618260a95062655d5618020d1b065d8310416d21de8b5aac787416ba4fa505138589c3c4e092705d68306c2c36091b0f8d82d6c178e09c70f6d85c6c16e241b906b8545563c3a0b9d3a2a93e941b460bad2b2a9f6e410a55655adb28d7842e663059067382b9c2dce0c1b0b0d8246c15b61fa70bad9e1648eca0b70ba2ac7dc43ca60ad33bdc87ecc2f661ea504038281c12361f1b0fad8309c16e20c890ff653e5611761e27357255e563ffe1eff0aff8595c3f6e1f4f0b4f85b7c663255950f529f6562ff60807060d8246c144e5ae4aacac7e14e3296595840d85c6c18361f1b0f9d92656124e51a4b8cac30043ee216c50fff9369418620a310644858c42cde17bf230a8289c2c4e1e2704938306c2c36091b0f8d82d6c1b4e0c670afd8219c3db6171b06b8831043e6268090ee0836c43cfe15ef0bbc85ed43c3a1e53358a82e748e2a1fb3291851c5698ca1f1306d195592d62b1e533a8a87d8c3f661f13263282b141a7a0bd30b4c90792ea2b16530f2987ffc10a60c530bb182b4c17a60ac50b4c823a417fa0d3f2bd48ecf419a615e306219985644b266e4a30ac794c2f6a5265056982f4ca9ca0d3d27f29f052842b7da905625f05674420c0106298319c3cce0967060d82c6c3e36081b0f2d82b6c19760cdb0620835c41b6268092d5c877a29fcb0c010b6287ffc3ec60a130609857bc2ef24de506208206c14360c1b0b0d82d6c12b658f8a6f2c7704b5ca091b0efd82b142d3241e506b88236c19b60b1b0f8d9269283cb1f310b2992b94cdca15f30b35827ac682566e586c582b2c613d7ae5b1728594ab5cb08bb3572c599ca3494ae58b299f3946c0a62e584f996404dd017ce584008e3e42d020a2910fc8e682a9cb1e1d05ae8368caaca5b651af085ccc60b20ce7057385b9c1836161b048d82b6c3f4e175b14c091d961ae268090f8956d9618020c6704b38306c3e36081b0fd38336c18820d7105d8836c43e2555658600878743ffe5a312b049c82410a6091b06b8831043cce16e705d883484163632b10b99879fc150e1f030aee835542b86353d069f54996a0ca4c64b132c2bf418a60a7d06338306c164d4c658f0e8794c3ba64fa506b385d9c173a0c1b048d8369c5b8950658fff8231460c21f2ebfd2c336c9d4a1f1b04b353e9618021e530ee98359c16ce1767060d8586c12360b5b04338786c53025a3106b89dcc43e254da585b89d69616b608db066d8306c16361f1b0513926961976096728d2c787474424cd10629877a410fa0b5ca752d6a943ca576a58579857cc135616eb0b358f582b54b1fb33f045aa96910a0b7105ad85d6c3eb60c1b0b0d8246c144e0d6705ed835ec128e0ae7040387f1c3d4a1f8516019cc92a14b09830ae18c8a412317f2584c18570ce08a0bd4a792c7c5418997725840085874139215c90ee485a3c199e26eb10315cc961002161d0fff9a494139215c90ee482f24102e1ed70b4787d3c199e09cf17ab5a4963ffe4c250f7f857fc2cae1fb70b4f85b7c663217b50f2994614d44a1dd305e98f9dc73416a258fff87ccc2e8a08c52d90857bc3e5e1ee305d48aa12984b16c5307c826d42eb208010b0e9ff141b4a0ba50bd28207c13be17df29225ff162c3a165323e282f0c3ea61f5704bb8bb128f8b5bc528625ef16da8215c2ade2c5dc42ca60c050f0282c5c186e099f36628262499120be125628347c14ea16350f0f85ccc12461f930bb587dac11d60ceb057987bcc2be61df30679826ac2c96166b0be58d384da820918a562ca13c3f2609233dc2826bc15720c29165b5b3163ca60bad06d68774c1a3e1745142785dbc3f2617930f7188f3aa18b2d030b0e8794cce8a0bad0ee987cccb642091d3c0259d162c3a09890ff69322417c20a6d05e98f9dcf1f2091d1fc496c8459ee0af30fe5878acdc8a694505cb87d54a28969458b1a85ccc12465aa0a8a2c5dc4196e1df10f2182a442d696e458fff8320c2b860a6b0f798ca7c185616ab0fc985f543e4608aca922c794ca08a095f222282eb43d5a1dd305af87ccc1306274ea222c262417c2584584c18570c3baa70459924829aaa08b0a7506d68597c13124c890bca858d417a62c8f2f008248c43bd7b858b0e8787412460ca3045185ccc2e3e1f0305868570c65620c6b05ae82bcc1a7a3930a2c2c58742ca609ab0b7585fac6c120d9ca8c2c5b143ffe1eff0aff87edc2d3e16df0bac912142ed608eb0579857cc1356166b0ae18270c15061e530fff9e3e454c20bd31ac887cbaa90b172304519e3e2890b1f930bc98228cb97168858f7283102910b0bd10518858c4100216c50b0e94814d40a08f9330294c14d80a0da50fd282d7cd60b0ca32582c7e4c44621df4a982c5b142c3a16530fff82f0c3f86082306a9831fc3f26))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce705738306c2c36081b0bad89e02d6bb0bad332e9f5741ae2175b134793572fabb0c0105d882e34ffa94d5d86008787416b6175b046d983e41836161b058d829d410361e07054383104112a62ad05ae83054acbb1ebd06aa599763c3a163105b885d6c11b6161b058d8251c15ce0cbb3e2ed2bb4b8bb0b5d0f5e821f43bd1745d86008794c3ffe716d06b882d6c2eb61f5b046d8306c2c36091b058d8206c1936099b055d85eec14f609fb0b438351c3d8e16a706b382f6c3c760d7b0f0382e1c128e0ae70fcd87e1c3f8e0cbb0543831043ba60bd33c4e94a74175a5fed0ff682654112a0a6d314682bd4199a08ab065582bcc2be61e2b0b759f272a53b1fff0aff85b7cb6397c9d8b29983e4136a56ad2d8e87d4c3eae09771e2c5e2762c3a16530fff8300c14061eff307c97fb4136a0995044a8330cc51a166b057a857cc19560cccad8ec20042d8a161d0fff944742b921dc905e485a3c3e9e5fed04ca82254c51a0af50fac83334ee4a08ab057988bdaa23b16c50b0e878743ffe741d0b4f82eb4c1f25fed04da82654112a62ad053a98a3416ba0d1f057a834f43eb20ccd04558f5441955741d8f0e87ffcf9da5fed069f85d342f7e16310fd692bb416ba0a95047682932bfdb0c010f0e8230c175a60f93ef6826242c62628d054a8788416ba0b511958980b416e97ded860087dc43c3a08c30f8494bb43fd256ed314682a543c420b2105ae85d0c2cb20ac53ed48276414c61733061e82ae2addb4aed1fb78598c161a17330f1a8205295db32b1063182c32a5db08c306888584416e97ced8fff82654112a628d052682bd42c621fad053683334131208ab065582bcc2be616eb0b358594c19a6656d0b6287ffc1a8a6b6d0f9782d64bad96b6d8f0e88abcc55a097505ae829442ed21720aeb6c7ffc3e5e0943056182a0c8b09656dbcb682b128adb09e505ae5e5b63c3a08ed31569aeb416b9716d860087dc43c3a1e530fff82ec42f620c413e788206c14361e1b2ab88774c1836161b048d82f4c2f360b5b0b1d87cec2c0e1f0706c382f1c114e0da70673857ec3d0e0b710562828c419121f0934d685efc2e9a0d3f35d682d743bfa0be9061e858f42e656bad8f348c102975b165322d68264c2ed608eb0579857cc2dd6442d0b358334c2d6609c2a2d6c594c15c669f106695a6b63fda2491053683634136a68ad053a932b2bd5b161d0b2982f0c2f860992ab56c20042c3a165305d285e94103e09df0bef8d23c196962ad8f0e8cac41aaa1ddd0aee8b23a995b64ad1958952b63bfa0d54b256c787416ba0c150f7e83552d15b522d239695cb4fe5a60ad85af85d342cbd7f2d8b6293cb42eb25b2ca796c593c2e9a1f8eab96c31fc2e9a1f3ea396c5c7c2e9a1e1ead96c78742ca6462d05ae82d8c591e1f030ae1831ac14d60af30f7985bac885a1fab0669924b45062376ea496c230cb76a1f8333fc830a4ec5a174d29c087d94147d762d865f85bbc15c645f8a316c5d746562602d211696ed410b20b50a916c2cfc2e9a1fbea116c7874885a0af306358570c3e062c8f0b1e87ba2885b161d0b29826ac2dd60d9d06698310c8b09602d86c18c562805b1e1d0f299d5343f660b5d0bae9ef32af9b0c010bfd88104100d7bcd86008794c959a0d7105ad87d6c1836091b040d8311c1a8e08070fe3831043d4a08c5053982134149a08f5044a907343d5a1feca0e6c5b143ffe1eff0aff8595c3f6e1f4f0b4f85b7c3e5e0d3f3566c2d644a614acd860087dc42d8a161d0fff82ec42f620c41040d955c418367a4d05ad85fec178e0d8d05b887a9414620c89046287fb43e5e1eff0aff87d3c2d3e16df0bdf859bc2bde0b59047c8328c1a8617b5194f8270c13260c6b0f71884c2ea9b0c010fb887ffc2c264c4d3d2682a543e2a0c41040d8306c16b60bc705b8835c419120d8d0ff6999362f7e174d069f5e93618021e5331468306c16b617fb06b887a9417620a7330c683102989b0c010f29858c4aae20b71062082d6c3eb60bb1054a8306c12360d4704038964414996f8d8600878743ca61fff395a8595c3f6e1f4f0b4f986d49f6a6f0d2c4691a34ad1a0ad30ff18314c10a61ddd05ae98ce4137a1ea505399863418820bb121685863614360d1b2ab88586c16360b470b2388e62ad1b65b52a469f8228d1b0c0106338259c18361f1b040d8336c4f01628d86008206c188e0d470620823d417620c4caa46c787418265b6525fa82d72b11b0a270f138249c1836091b0f8d82d6c3db6171b21845bc363ffe1e7f2d7a996d4d81a0d3d3a868799c12ce0b1b0f8d8336c16e216310bdf879341a7e0afd2baa5d4362d8a1fff201a9f0d42f4617bf0b37879341a7e0afd062987d8c142615ef0bbc958349d6a08daab06c35c43e6266d50ee0823a4aeaa0b1b05fd8301c3d4a1f85056285a64cc296c0d8600878743ffe53f525fa82d74144e162704938306c2c361f1b05ad8219c2e360b7106b8831042c620db10bdf87c4c3c9a0c5305fe834fa97eb0da32b2a8214aa7eb0c010f0e87ffc18ce0a670f3396d941836161b058d95824e4120a27057382a1c16e20d71062082d746562163106908368c2f7e17330f26857741aaa0d3ead7ac30043c3a1e530fff82b4c96ea0c670b338799c12ce0c1b048d82c6c3e36081b05138201c19760cdb062087a9416e20d710490834843f660c730b1885efc3c9a0d3f313282d7413fa1de8a5badd1d418021e1d0f2987ffc84ea0b7106b8828c42c6217bf0f26834fcacea09fd06298294c3f660813051e87a94cdaa080706908246c190e0d54ab3ac78743ca60b5d05138306c2ff60da70f5285d8c3f660852a13ac794c3eb65609048d87ecc70a174758f0e87ffc173a17e3319c8314c3d4a0afd069f879342f7e163105b882d6c84627fa4a7dac7dc419124da4abdac95e42c3967b5860083104fee26594addac300411860b750bc38211c18360b1b040d87b1c104e0c411c3787fb2ab6b24310ae1596d63ca61dd326ea85d9cb3aa091b14c05c6d6d54a72b52bca586d61862) (ReplayFast.packedGroup 6 0x55138f2982b4c17a60bad31dc9844ccef271138f529444e3f0a6212b089c594c14ea0cbf31de85b8c19c62f9ebb09c58c43d5a0b7105ad87d6c1836091b0f6387f1ca9924c88b109c30043ee27d6305b8835c418620a310644858c49cc65e632db199b543b820d212ff19804e3f2e094d042b5ff8e97c61e1caff1c794cacc608c50ee982f4cdbc6094d0b778278cfec663bca5f1c924412360907064390f8e16aa095505ee83052dbc716c50b0e87874177e1eef06378328c3ef24bad048e85d74c9c60abf053a89ee449222ed1050e8246c178e17c706ad8321c3c4e17a7060d8586c16aa0b5d05b182aec2f760ae70b5e8a0c43fd26eb8b271c20043eca0c832bda8570c2d020a6b0f1487bcc3f565380bfb1c787414ea2491048d8321c3c4e0b5504aa82f7456515b638f298a6042e8a091b0ee98571c3f8e54c8beb1c794c16b61f5b307c8306c12360a750f6387f1ca9921dd3264482314165a1ead3a9a9f98e9cc65662af31c25fc129a1fbea731c5adc129a09b6ab31de98c129a22d905975e98e45b20d2ead31c30042ee21f710b62878743ca61fff0f7f857fc2cae1fb70fa785a7c2dbe1e7f06a6825341a7e17bf0b1882dc416b6175b0fad8306c2c36091b040d829ec188e0a2706b38226c128e0ba705738201c19ea1ea50fc29708c3d7e0db5215183104148215e5198c878341a1a16890fd68248c2b821dd30b1e823142e8a0d630f97857bc3bb227e112e487de413c61df106d498dc478620992a151c5b143b8217590bb8878742ca61e530fff98c8c2e8a0db106a28774c3e5e0bd30fd692bb44fc2090d05ae877c42cc60d3d0bb4827647e3e7da9066987d8c12861e6d25de58c8e2ee216c50b2987ffc2bde1f7904f19888c3e6608c50f9789f844b921df105588260c102215c30635829ac15e61ef305a58232c2dd6164b05dc826e419a63e0105d48d03c2db162238f298774c17a673f8ae11c2b942f5a1e0ca611c30042d8a1fff0b8696234b7ba79fd05d885ec4dd065c430f5287e14ed861eff0aff8595c3f6e1f4f0b4f85b7c2bde1f7931e183104a3065571332658f0e3c3a1fff061882dc42eb608db0b0d82c6c11360a87198c95d0c136a0db5063a87afc1a7e1ee504888e3142eaa26bd0ae05db0e3ca67f43061882dc42eb61f5b0b0d8246c17b609470fe39c30ca9860bad0f568774c3f666a82aa61c300413121fed056082e343d1a1e0d35415c30e3ca6560332fe87ecc3ba57f438f29900b4e8ba1dd305d69f572ae871e530fff830c416e20b5b0bad8236c1836161b058d827ec3f4e0bdb04a382b9c19760a87372187cbc158a1f330fd99580c132a7e43066682bd4c8857e4384559da9419556e438f2987ffc118a1dd3292197ff41a7e603d0ba6826243f5a17bea921c7ffcf88664430bdf5f10e9fba7abcae21c201caf9a091b061887d6c16e164438f2987ffc3f0a5183061882dc416b6175b060d8586c13f60c4706a382f6c11ea53830f97823143ba66e790f5f821b412220988a9c1c78743ca61699056287ccc3f660a730bc687c5416ba175d194f9780cd5e20b230f718264aa3071e53201693d743ba663dd3a2e5ba0e2f0e1f87060d8246c10360adb0fad9a02416e16a839e25829d4e6061e5304618774ce8ba0bad061882dc416b6175b0fad8236c1836161b048d82c6c14f60bdb065382e9c15ce1fc705438576413121fed0f088fda41b1a62ad0fc182d8c2e6573038f2982b4c118a402d061882dc416b61f5b046d8306c12360b1b069d8311c1a8e4c89065d8ae643e2a0a550fb4877a2bc071653066989124696d760394e4828baac0716c50f2997ff415a608c52016830c416e21f5b048d90734c1f24c8904da82cb43d5a0dad2396948b4ae5a73bd05ac9d4d49e5a60ad1ae287cdc69b17ffd8b91858cabffb1e530fff8774ce8ba0c3105b885d6c3eb608db0b0d8246c16360bdb04a382b9c3f0e0cbb32fe834fcf57a174d0bdf597f6c1f20bad122c5e7f63ca608c306b882d6c2eb61f5b046d8306c2c36091b058d8266c157617bb053d827ec188e0d470f6387e9c17b61e0704a382e9c15ce08070fc387f1c19760a870f5287e14fb7a60f904da999f4aefa1dd33a2e82eb41862098904888284496fa0b74abbec794c15a60a732644821343d5a08f4a5bec30043c3a1e530ee99d174175a1e8106188214413120ac10f08833043fd2567d062698ab41aaa08f505ae82c342b7a16bd0b318596413b24214ab3ec295417d1667d8600878743ca608c30fb187ecc3ba60bd305d687fb414da168d04c69c1f41862098904888284415820b7506aa98ab4716d707db5ae87874877a472d291695cb4b8ba16c50f0e82e7416260d4539de82d64d77b0d4325ded7be42ca573bd869785d343c5d63bdb9fc832fa877b163113b75f6f63c3a1e530fff87bfc2bfe16570fdb87d3c2d3e16df2e5e834fc2e9a17bf0b1893af43f661dd30fd69f1729d7b16c50fff9eaf4118a6acd0f975eaf618021e1d0f298774ce8ba1fad04c492bb4198220a8ae5ec26548c7a54bd20169d172a97b1e530520830c4917a0a4d0539823b2917b08010b62878742ca61e530fff87c5416ba175d2f1e87ccc118a1745053987cbc2bde084d05ac87de411ea0af50666822ac15560af30bf9833cc2e1616eb165c82bac2d022721066987b8c175209930b9198dc2bc7b1e530ee9823b4109a08f50fd692bb28c7b16c50f2987ffc3ec61fb30ee982f4cc7ba0c3127ee823d4c07a0989043687afca07a1f150589836d4e7f20d4505ac87cbaa07b08ed0fc6580f618020cc1139887ba410f20b12a7eec78743f5a4aed0af282d743e2a565cadeec359cf9e20c1b05d894f7616b60d70b1eec30043c3a08c3326e835c416b6175b0fad8236c1836161b048d82c6c10360c9b04fd8311c1a8e1ec704a387e1c150e0c41044a823b43f1a08f50b1887eb495da0b5d048987af410fa0ac506aa82d542e420b91057285dd2c9bb0c0105d885ec41882081b050d8306c2c361f3b0afd8219c158a6bad058953d761802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63ab8b62858742ca6160304df82dcceb571fe13f92556ae2c3a16530f129b4ac3fda74f9053687db43d0a09d910ea967cc2d8a6f2b047c87de43d5d56aba45598aacd5560b052aa59caaad5575c790b56939e2e5570b050f129f2aac55716c505b99d80af957241d0b629bcac144a1e5334e59972c3ba674f90f9982cb4d45548ab8f2987d147fde34cd0f5287fb41666672ab795dd92c160a1e252aa596caace570c010620824c482555b2b8b6282dcc9a566d2b0ff69d3e47fde0bd30f4297e2ada577df10f29534ae18021e5334e59972c3ba674f90f9987db4165a582b1a6683104825715e50686998ac1ac60a85059c85c442b81662b8f0e82e743bba5a2b8f4a83552d45759cb2515c7874db9616830ae1831ac14d60af30f7982fac2c66092317fb834341a7a456cac15c5dc42d8a16532ce59bf2c19a615eb0bf982a2c40c16fcb8bb885a0c2b860c6b053582bcc3de6170b061582fac3be216330491834241a1a0a650bea5b72e2ca64dcb866985baceca23f1eb2e5c794c12660b3304865672e45b2092eb4e5c30043c3a1e530698824c413b20c410b5899d2c2f0a0ad305e9824cc166621d50ff68583414da3fef04f282d741a7a4ccb2fa59432c157d4ccb8b628594cd1963f1f0669829143c8a1fceb465c5b1415de084504975432ebe960aef04978278cd7795f4b8b298fc7c19a6228f3b7c92ae2ce970c010461836146eee33573a7c87db43f221e210b10828341aaa0a7918e885c4cb151554b8bb885b142ca6794b8f028347cd2970b7324a5c7f84a149714b8f0e857942caa09e53f25d5d5416b95e4b8bc987e4c2dc623cebb25c7dc42d8a1e532e3c87a949cf20bd305a28292465861f450f1985764f096171f044f8347c2ede0b7304a69fe2af09716c533c59598c11720b733c7c940146d8a4484bfc5ca13c50495f8bab319e3e47f12500505418a322cf1716c50f0e9598c16e678f90bae82d7444823040b1c5c7dc42d8a0bf1048485894dd154d8b8fb8822243d120a8934c55162e3c3a15dd061e82fa2d3170b710bad87d6c2c36091b05ed87f1c4f760988b745c7dc42d8a1e53372982c143c4a08890f4485a14170a0a892b7c82dc416b6175b0fad8236c19b60c1b0b0d8246c16361f1b040d8266c15b617bb053d85dec2d0e0c4706a38289c1ace089b05ed8781c170e094705d387e6c3f0e1fc7065d82a1c12ce09d90ee987cccd36609950bac85ed43ca61fff360595fcc2d3e410b0ff685eccffe1410b8b6287ffc2d1e081f0b4f8267c135e537913dd829d411f20cf5044f8347c94e6284f0b8f8328c129a1f92b605c5b143ca61fff0aff835bca6f227bb0ff6829d419ea0b7f0bd9876fcffe209832539831fc11f2094d1c6755fce2c3a16530f299f3cca6f227bb0ff6829d412ea0cf5053685ecc10e674b33ff89d80cc3e64a733ea99c7ccb3e70c030b018e304115d71f3bf31947ceede64af2b0f9c20042ee216e10b0b82e5c130638c0bb79c5b14136e0bd70feb8ca7c787208f916c752bcea5e622d90be754bce2d8a08f92179cca7c89097cf38fff87bfc2cae1fb70fa785b7c2cde0c010b62878743ca61fff046a8ca7cf76608f92242989cc3e5e66730b869d9cc199a0af50651823d413261f6334b987afcb2e674b305a1821cc16ba178d0b72822542e6a0c41061e85702b2e716750fa85a5ce2ca609830ae1831ac14d60af30f7985bac17d65eb906695d9ce11563c9f0655599ce3ffe0cf50f3f825342f7e4a738f068243413ca0d62b139c20042ee216c50b0e8594c63c227e106a1877c41386164504c8831ac15e6094b0f1585bac2f320cd30b9182e2413261eb5065e87c3410421714bdd9c30043c3a08c33ff885f8c16ba35e104fe8294c147a163d0b9a857041aaa1755062085dd43c420b50b4d9c5b143ffe6f3313dd87bfc2bfe16570fdb87d3c2d3e16df0b37834fc2eb20c75269987ffc1126174d0bdf82354839a54b316319d2cc108657a8ba59cb7bc180154b386008787411861f7506ba82d4417220c410bf282c342e6a15c1061e8358ade6716c50fff833d4d2661eff0aff8595c3f6e1f4f0b4f85b7c3cfe166f069f85d6418ea0d4d2699c5b142c3a08f92d908247488c21e833c7c5a4ce2d8a1e5329bc87fb4136a17b304399c54c92a664530bac820042ee26233281982c042e0215f10fab9fe84132d6233840085b142c3a0da504ce8207c13be17df0faf8597c175e381d1857823e43d06372ea819d954cf7a616c5061b85a3c133e1f9f0b8f826bc3c3e08f91c665ef4e100216c52f69879d4d3a67dd32ee9858049ba57dd399a787e3abba716c52ce99374eac420b3f051f85ebc509e08f922425674e18ee64d2b4e9c5b142c3a1e9d063f87cfc1ade08f914e757b4e18022def0b0e91b4c3d3a097715b251b4e180216c53ea988c0cc1a61e7906d883104148264d32b10878bc2c7e17af047c8f80ac9a708010bb885b1419a21ed10f9b87f5c11f277e0b069c20042ee216c52da9833443da216010f9b820dc3fae17793bf056d4e2d8a56213a64878bc2c7e17af0bbc8f80afaa708010b0e827242b921dc906678818acaa7094f0f1f8227c16fe09b73fd05254e4f5e1e1cb8a9d46948779515384cf88d64105e1e1f0b4888462dca771b537c69308cb4c668533229858c43d5a0b71152282d6c2eb60c1b0b0d8311c17b61e0704a382e9c19ea276eb229d614c3c7e174d05df5614e1a9a2d44b429dd84c9cc65e6330099ca4c129e1f5f044f82dfc663217b50fb890e4c19120b7105ad87d6c1836091b06b38201ce22543938f2999a4ca2261ea50bfd8201c140e0c1b048d87c6c3cb60adb0bdd87b1c3eb60c273c2c835c43fda1fb10676821cc6ec65662b349c794c1ace63b9060d85fec178e6008b949c25342c9e171f05af831fc663217b50fb89544c81260c8905b882d6c3eb60c1b048d8359c100e7d630f525024e180216c526448246c3c361f5b05b8835c418620a3106208a60410de0d210b7785de413c67513308985c8c653e0992ba89dfd8cffc5) (ReplayFast.packedGroup 6 0x2081048d87b6c100e0cc710a88782414ea0b450f5287a14b73544c7af56823ac2be6166b04e18570c1a864d4705575031e1802215112fb8246c1ab61f5b0b838321c16e20d712da3d8e1cee616b47853487ba44702091b0b5d821ec100e0a59185887a929a8f09830edf829d442a23db7048d8786c2cb60d5b0fad85c1c190e24d705b8835c4c70e0d390b985d91ef30e2151048d8786c2cb60d5b0fad8241c2e0e0c8705b8835c4e88e4046ae23c253440056c478f7185ea415797447860087dc41262286f0620878241a420adb04aa8306c141a328ea023c30043ee25b8731c3831042e6216b10f048bb441a7224d6adc3d8e1c18021e1d06208348487c56387860087a043d8238c504aa87a54136217b1340488fdc44897987860087dc4136a0a7504ba9b06c16e20d710f9892a1c13620bb10f0487b6c12361e1b23a483102b50f1e53063688eea950f61bb3bbd99fec9a0e39af23838a2dc990d6c87b15c87dc2990f0c010fb88794cd40e1f890b58971e49cf21ea5069985fec3ff60c1b0b0d8206c15360a5b06208f6bc2d820a98a383c7dc43d620d4510c45ac1e1002161d06d287e943ebe0b5f05d78328c129a4b04a683c7894150a0c010fb89981cd40e08490b589501c1836081b056d831042d8224d7048d8201c198e1fc72bf85981e3ee21eb105348f75c3c116a07860087dc43c120adb0b6d8306c2c360c5b04ad85cc43d021fb0aa03c7d1c178e67aaa203c20042c3a0ba50fd287d7c11de094d04f18a09476520c8caffdc5b14113e171f05b982534800967fb8600824c493f616b13b9d83104141a081b050d85c6c1836161b0f8d87cec3e0e0b07049387874d75a0b5d0f4a952b293f70c010fb88782415b616db0f6d8276c2bb60c1b0b0d8246c16361f1b0f9d85fec178e095b0fdd8271c3c3629810f5d8239c18825ab9051093dec71621ea4a27dc5dc42d8a1653050285814113e176f05b98278c138609b91a18831aa9ef7557b0f295ddee3ee21e5322bd932ecd5561e09056d85b6c2bb60c1b0b0d87c6c2ff60bc704e38239c3d4a557b84629f86c5e85457b8fb8878743ca608c3243d821243f121789363d90aec3fda0bc70be38306c2c36081b055d85eec2d4e0afb1ee187fa418b217850f2c85ef415a61742b63dc78743ca608c30f52971e42ff60ad3060d82aec749d487b860087dc411861e09056d85b6c13b60c1b0b0d82c6c3e7617fb0fa382f1c1b36095b0fdd857ec138e1ea70f5d87fa4b3761ea506a2823143f620a21347c9aeb42e8559bb8f2987894da5674b31e8c87fb2c37716c50b0e8594c7e6262ab33759e66c160a1e25239d9c46c9976661b05b99c56c3c06494b04df50aeedb366d2b1ee18e2043e8d4cbb8f29834c49176286f3b9d8246c166616fb0bc2522ee3ee21e09056d85b6c1836161b067d82f1c138e6c5abb9dc7dc4109244d1143751cee3ee20a8506c29476c1262663b2e9d8782450de091b3a7c574ee18021e1d056d87b6c13b60c1b048d82c6c3e0e1e4706d38786c148e1e270620833d41a42714b06aa858343bba0d62b31dc30043ee21e530576828349fb61e09056d85b6c3db615db060d8586c12361f1b0f8387a9c10ce09e70f0d8a60411ce0c410ee983484f3b60d550b398c7442e254fdb8600878743d6216b11437831041236081b050d8269c2bce3777060d8586c3e0e08673ced859cc2e261fbd18e883552f3b71e1d046187d0c63a20bbd06aa5476e18021f710f0e8230cd1b66d2b0fa38231c198e0ac7060d8586c12360b1b056d82aec1a0e08870b2d87a6c17760aa70f04820642e623daf0b5885b043d824d5ab46dc30043ee21e1d04619156c109216b13a7c87fb412360bc70be38786c2e0e0c87060d8586c18820abb0add8329c118216c10f60820649ab70c990bc182e742bba5a2aa2adc7dc43c120adb060d8316ce5f1715b8fb885b1488b61e09056d85b6c1836161b067d87d1c178e09c7362d9e98cacc66d2b0ff6833b43e660c252d908eaf4513d6c5b8f29834c42f0a0ad30b568a16288b71f71042485ac4bf36286f06988246c2df61fc71ba185e12bf376b9b1ee187a1410361e1b060d8246c3e8e5b9bb6959d3e2d7370c0136cd87fb4178e1fc7060d8246c1036769ab6cdc794c16666d2b0bc285b1c3e361efabccdc30043ee2569b0f5285fec100e0c1b048d8206c15b61e090b589da6eec920c40ab4dc7dc42d8a1e530fc287e243c120adb0b6d87b6c2bb60c1b0b0d8246c3e360c5b0fa382f1c2bf609c704739f86c3fda0b2d31d59c46cbc3616ad06988774c7a521f332b7585b1416e651f3398d8b3c4db9617050fd75cc6eb3966dcb0b418570c18d60a6b057987bcc169608cb05f5858cc2d26172306498ffdc3d5d711b8bb885b142ca60c053ca55f86ea0121e52af0dc794c18da0ad3056288204e5f1661b8bb885b142be209570fcb8585c10ae601305b98350cf8372c0310018270ad8371f710b6282d6c2eb61f5b046d8306c2c36091b058d8206c13360adb0fed82aec2f760a7b0bbd8341c188e0d47051385a9c3f4e0d670f738226c153615bb06bd82bec128e08c7069382e9c100e1fc7065d82a1c3c120d892075833d4663246eb0f52939e43e8a0b2d3375901acadd70b733a9a59baee9d616c4a375c5b14160a1e252e759b4ac3fda0a6d1ff7987cce9d6406aae75c5b14915664eb3a75c5a3c16e67d52b275c20042ee216c5203582b84d2960b96b875dd3e43e660b2d2515503ae18021e1d0f29826c42eda1fed2a359aaac2d5a32c30ee9975c4fcd634cd0620824c42bca796b05ae8857c5e62171134b58777417d1456b8f09958e2f2d731d10f8a83552d2d71e1d05ae8857c19521f190efe824f2fcd70c010f0e8206418a21e813bc482254162216130f0987e3416ba15d90ffa820342fea0d550bee8577419720c990bc2551ae3ca608f53f9c9b4ac18da1f8d0f5282b4c3e2a606b85a282c4a80d70cf5198c95aac8f564fab8fa28ffbc3d4a67abb69587fb28f5716c53155956ac9cf20b2d31d583094de55))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x568f8b6285d642c3a7fa12d9082474fce14a8f998c9f23ae51f286f273c8246c1b0a74f8be47c2004ff4216012ce95323e2d8a1e1f059f8597c3e6e488f0bd785d6485e5488f8fb885b141a620b7105ad87d6c1836091b056d8359c3f0e21510f049cc3c155a17593187934d2e61f74f90f42939e2c61f161d0f29997dcd5560a3f0f428a13c3ba617930f99972e4123a5b20b487c58742ca60bc30be187d4c3eae7e0f84bb9a83abc1f161d0b299fa5c941e0bc30be187d4c3eae572d3507cdb143d254a0f840085874efae440f04e4857243b920bc9040b85a3c199e4f2d17ab5103e2d8a175934075603e19c63048b407c20042c3a16532b1b927dcc8a64df706d282e9413be165f05af87d7c2f2a20030ee585f2c2b860af30ef985bac19d61f930bc985f4c7ead4df7b2a988c0cabef5cb13358597de3cea2151191f8aba460626e88a4fbc30043c3a1e532c4696f748aee21511ebb897dc12361f5b045d82dc41ae217b105d89a02418820adb0520878c42d820c1b05e382874183a0b2d05b68774c17a60b3304d687a94c7561f853a9a935dcf6ee17af0677858fc1946293125d685d7416b97b778400958842e9a0cbf3d728260c3fc216811a708f56411220950a6bbc20042c3a17a53ad58257a8aef0801060087dc42c3a7637060d82d6c3e7617fb06c387d1c178e0b7106b882f443e6209b10bd882ec43c1216db0f6d8276c2c36091b058d82cec160e0b470f0d8291c130e0c41047a829043c6208c10f6085b04af6e0da50fd28597c16be0baf0ba69ac12af6f08010b0e8594cbc6e522d379b85d343f2e16ef043793adc197e5a8705e98ca7cedf27ae504e185a0418d61e150579826ac10d616eb36238334c1b3a0ae304518264a9d6f329f269b87a9410021e1d0b298794c52621ee905ae85a543d52458b18ac82bb41666178d0ee987d8c3e6609930b919eb9419a616811a7087bac11221e150f7987fcc18416f378f0e85ebc19de163f06518ca7c13261f63057187b8ca26e293105ae85a548b163159057685e329a6f1e250f0e8a4c45cde1ee905ae87da42bba1ddd046288a22a26f16532d43828fc17a62f9eaf1bdfe842f5e0b3f21795d8deb86e1f70ab1bc7dc4162e081f04cf8787c8e5a171f27eb9d0dc1ae20b5b060d970de15b61fdb2fcb87822e86f0c010fb8826c417621e09056d87b6c1836091b05ad8786c16e20c4105e8878c480094fd79c669954aefaf0c010fb885b143ca60825047c87de4e1ae50d7058b8207c133e1e1f2396826bc2ede2081048d87b6c187616bb043d8201c198e176710a887824bf2e1eb105a29954c1ae21ea505ad85d6c3d0a0c1b0b0d8774ce9f2081b0bbd8226c3eda6d2b302b8592419aa0a350fea87c445712211928a9831041086241ab86bcf56ccdd550d7840087dc42c3a755706d282e9413be165f05af82ebc11de174d10408cc042f2a091b2f0087b6c10861e0905a29ad1c698a0a2ebaabc30043ee21e533acb8246c3db60c3b04038331c2ece21510f0497e5cc8a674c93fd087ac4168a17af04cb835c43d4a0b5b0bad87a141836161b0ee99d3e41036177b044d87db4da561649051a87f54c0ae2b89062087e44a0af22d90f175815e180222190f1889802bf2f0c010f0e826c42eda0d713f9c82d6c18360d0706238351c3f4e08f50fc687ef4db2e1e210b4a5b65e2c923ce130355d65e18021e1b0fad82dc41ae24197322982ec42f620c410f1887aba832f7fa1217c5fa5e100217710b628220419020cd10f6887bc413e20c7704bb858041a0208f1057887cdc2d6e174d2c4b820943b8a1f79326996344ea220836ac4bc5b142eb277e0a44bc20042ee216c504ca9249c11020c81056885b4413e20c7704bb82dcc580617b52c7385adc2d8a1e510fac8ca7c8a2e40c7053a832dcb02e083719809a45a8a2f09b72731972c42f2569178fb896234b7ba17b106b882d6c2eb61f5b046d8306c2c36091b058d8206c13360adb0fed82aec14f60c4706a387e9c3dce0a9b0add835ec15f608c706938201c3f8e69e6ac0bc7dc489ce588d2dee9c79c1ae20b5b0bad87d6c11b60c1b0b0d8246c1636081b04cd82b6c3fb60abb053d8311c1a8e1fa70f7382a6c2b760d7b057d8231c1a4e08070fe3832ecd3cf0a87207587822e3cf0c010fb88594c13620bb10f0482b6c3db60c1b048d82d6c3e8e0bc70f0d82dc4b50e0c4105e9878c4edf21fd704e18328c18d60993057982b8c796d44e784db9398c504958e7860087dc42d8a16530f2982bd4dd8e49c7053a87d64196e284f3b399719c12361e1b0fad8a1bc16e20d710f04834c412620adb0b6d8576c3fae298106208306c2c361f1b041b82ec412420a210bfd82f1c3f7609c704739f29c136e0bd704f193deceef6095904c987a941b0a08430b918774c13861f33277c5719e3ee216530f2985a6c17361edb061d85aec3b76087b0b7d8201c198e1fc704d385d9c2bce1e09355582c143c4a5f27041b9f29c17ae3fef1a6687fb416661dd30f999a69c16e20d710698826c43fae09b704f18264c2e464dcab4d3c2d6c2eb608db060d8586c1636081b053d8341c188e0d47051387e9c11360d7b04a38349c174e0cbb0543903ac19ea672abe53c5b142c3a1fff06a185a44108a09c3063582bcc129608cb3178826e4197a09e3057183334b6415f278f298cc043d620d7105ad85d6c11b60c1b0b0d82c6c10360a7b0bbd8311c1a8e0a270fd3835ec128e0d270543903ac19ea69cb32e59c3ac3ba549278fb885b14ec8e0b730bda93b1cdd8e1f5924e3829d43b7e69c7047c87de41ade17ef06988cc0441020b71048d82d6c2eb608db0b4d82e6c3db60c3b0b5d876ec2df60807066387f1c2ece15e7060d8586c16361e09040d829ec2ef60d0706238351c144e1fa7044d835ec128e0d2705d382a1c3d626aab05a2903ac3d0a0cf53395825a472321ee8b4e3d4be4bd5949c790a88246c3c361f5b064382dc4e88e0d70b763c25d4f4014ec7b36385b143eb244c6b363c7dc42d8a08f90fbc835bc2fde) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010b6287c84dcfe1f370bb08258414c20ad706208786c123641bf05b982be47f124f3f0b5b5b9fef8fe37670f0d8cb2412361edb0bb3906fc492216b7303f83594196e2b9f1b245f1fe15ae4c7f1990951fa98ff16c50612831c2a8ff090b068582c2c15e615f30ef9826ac2cd617cb3de2581fe3ee24d3f0f295fefe138615c310e08320c196e0a750f9b92d04f77f1e431ce056efe3eba0cd30efa96b542dd553bf860087dc4ffe24af137788246c1ae20b710f6d858c4126279bf8f0485ac4188169bf864a83102937f7f3f05b8835c42c627446a0dfc7dc43ca61edb0fe385d9c49220c1d0b5687ab4aa7d7abfbf9f92afab57f16e3048a83232957f1f7119028efe4ae7e0b7106b88246c3db61fc7124883074191208490f045e2fe2ca609530f418eaf4158570bf8f8a8225416ba1de506205fcfe18020c610f30831029e7f1f23329f87e4aae7f1e270b33964fa8e7f0b5d3d9fc7dc43ca60a270f138306c12360bc70f6d85d9c49220c1d269fc36b4135a553f9a4887822ca7f22311854514fe3d060918bc9fc778c1b39593f8f0e978fc95e20a5305aa85d543f7a0a3d05ae578fe62721e1cb71fc58742f261f930b718b5a2cc7f1e1d0f298284c10260b5d06d18774ae47f16c5291fc7d242c1d623fae1f87fdc169a0bbeae1fc25343e9a080ea61fc7e5c10ae0917068b8328c13c60d92ac1fca8c45d1e0af6a41fc30043c3a0d6904b4900feee920b5cbfefc78742e521f293f2553f7e912e17b52befc5b1416e65e0f057a99b7cc7be168f0f0f95b7c113d63df840085b142c3a41df04e4857243b920bc9040b87b5c199e09cf0fc78253c1a9a2f5704128c95a83bf16c5289793b7c2eb27f5ea76fc597c1a9a1f5eab6fc3534a25d66df860087dc43ca6588d2dee955c4e25e0b5b0fad8306c12360adb0fed8351c3dce1f870fe3885443c1209b10bb68cb0c3fda16490b569dc7c3ba57f5f860087dc4ccde469f0f0482b6c2db61edb04ed8576c1836161b048d82c6c3e36179b05ad87cec2ff6178705e38256c3f7615fb04e38786c3d7608e705b8835c4e25e0d31049894ebc975e2981062096ae41442545f32fb82ab43fda0a1d3f0d87a94463e4c5f06a68215c136e639ea62fc7cdc132e5056aa2fd9e7c147e1e3f0bd7833bc13c6719f0f528594c3ca648bb194f8361413261dd30b9187ccc9b95679f86a68215c136e0c6f055f9c67c873e4cbb0f5258e7e5c0a0b2ea1cfc794c1186719f0f5295a7c1b0a0b510ee982dd4183a2e05043982564165d719f8b6293dec158a7e1b0f9987fb4db960b2d0f829f87aad3f1ea50b8c87ba28d3f0c010f298362450de091b061d85bec3f0e1fc70bb38579c42a25b6f355582c143c4a5d1f2c46955c41362176d3897859243fda0b5b0b568306c3ba60d473b8fdac7c503e0d9106a8831041262631eb58fc78742c26167305de82932c63f1e1d05ae87f9442bd5d1fa9d792ebca43e37770542836143e6674f905969447c147e7e1f0bd75447e1a9a0abf06379f87eec3e5e1f8ae18270c2d0676f8bb0fc594c18d60a6b057987bcc2dd60beb066985a0cfff9521f8bb885b142ca661ef06a68215c136e0abf04c18570c18d60a6b0b3582bcc3de615f30b8587e2c2dd6168b0b25830ac3be20c11048c834642fd20d4326f785e1418de0bd30b56858a419a61fed0f22829b48b094def8400858743bb2730f355782cb42dba17d50fa082e5466620928b0f7c20042ee2161d0f9b8265c147e1e3f04c18570c18d60a6b057987bcc2e161f8b0b758592c3d960c2b0ef88304412320d190bf49c3bce61e0b2d0bea87d043dba08e4b877c5b142ca617850bd782f4c2d5a1629066987fb448921e450671829b495715b6f8600878743ca60aad39879dcec9cf274f90ff6835c41b0a09330bb682d6c2eb608db060d8586c16360c470513878ec128e0cbb067a85834cb961ec105f28bdbaccdf1f710b628771411f21f790b4990ebc3c12286f048d830ec2df61f870fe385d9c2bce2151303782ab4e61e1fed0bd785db41a9a0c6eb037daaac3c4a7baf1bbb82a142f5e1eaf06a687ac48ad60c6ebdd7d12bca75e79af25d7c7cfc1a9a0b7ea9d7c2cfc1a9a097ea1d7c2b6c3db60c1b048d82d6c16e20d3104988a6043d5d79af8b298794c50de6aab048d87894187616fb0fc387f1c2ece15e710a8912bcd55e0d4d0bd798abc147d6aaf8b298794c18de0abf3157dcc3c3d0a098305968774c2b861f3306358f0a414d544af8f29955c41362176d389787fb42c920b5b0bad85ab41836161b0ee985e1414f6177b06838351c11360d7b06988a07c18021e1d06c8835441882792f0f09835e4149a16730bde85a52f25f15d915c485ca4181a0cb8b897cf3041801512fb4878b00cd85d412f8400858742ca60da505d28207c13be165f0bca978043b960bcb0be582bcc2be61df30b75859ac19d62846b617c20042c3a165326479af3c1b4a0ba5040f8277c2f2a1dcb05e585f2c15e615f30ef985bac2cd60ceb0fc985e4c66325e011fc38570ad79f17710b628594cbb1e0c05050287814162e099f0bac9393ce99e0cd505569ca3c18021f710f0482b6c2db61edb060d8586c12360b5b05e387eec138e1e1b05b8835c43fda09310f988310453020bb1044f913ecfc36515304218dd8ae99f0c010fb88347c8e9e1e09056d87b6c1836091b05ad8786c16e20d7104988310453020bb10bb79fe2c113d474f84618a1bcd556091b0f1282a1418761f870af3885446eee284f0fb685e4cbc961f6332a9859cc13623ce10421915ac3e22176f05ba87b8c2f2238f104175393ee2360cd505569313c50de4e79048d878942d76087b0fe38269c3fda176d1ff79454c113d4c4f860087dc43c120adb0b6d87b6c13b60c1b0b0d8246c16360b5b05e387eec138e1e1b0f5d82dc41ae21fed0ff4824c418820bb1051082484113e7e1b062c9454afb1f7e1b0f525763e3ee216c50f2992a3c1a620b7105ad87d6c1836091b056d8359c3c12730f0b568774c3e66568f063b85d64ff41) (ReplayFast.packedGroup 6 0x9ab0b75859ac2b860c830b418ce7bab431dcb05e585f2c15e615f30ef9826ac2dd6166b067585e4d2342161d0b2982cf411c67b2106616468776820d9cf0d0c78558341a1a1b1c593f7b83431615132060686100217710b6287ffc160217010f8087d8411c20ce10570857c43bce0c170b8b82a5c18ae165706ab8235c14020901067885d65e5418aa1b1c595f7be54316c5047487925704216250b62a5c852942164d3fd08265c185a1ecd0bf38215c15f255f6fa50c24643c3217050494652876c4209955c5082fe42fce08cd62106e2862d8a3a310bf3adc8464020d670bb38239cb7ba0c1b048d87c6c10ae0d4d05ad8576c16e2785976608345c3f2e1f791f018800c51f9b721b1c5a6c84afbd9721846c8585dbf82290f466082bccbc060c6b156066c8618021f710b628794ca7aad1c13ecab7704eb4a638b048d82dc41ae21e09526085aec3b76087b0b7d8331c3f8e176710a8a73043f1216b104248345c122e1ea5062087fb42ef20b330bc295fc42d8208c10ee99da24186a0c9905d987d8c1032de210ae288ad3bc4308cb066582bcc3de60c6b06d587bac54ddb62184cba6085944208f30bfc8e8c42fce1fa173608302c172eea218af9859acbc3dca21d6108e8c42fce1fa105fc8202c1816bfc10579857cc11b209ab0b75859ac55c21616d610c5b14653e0c250fa4b3f042fcdd4218f0e93dfc3bfa1e3d0baa7108616f233f77c10d5214b541b8218f90a4085304323117410c282c2c160af30bf9826ac2dd61e6b1537640866e3216eb05798282c462180218521858541569bfc1d9e085f9bbf8316c50642914fc3d062fbae7e0c229464020d670bb38239cb7ba0c1b048d87c6c16b61e1b0aed82dc53982785976609804c987d8bc1f66082dc3e7831ff9255f6cf06c7164896e9e0d81fc183993c18ae18270c15062a60e1e0ee7043c1183c18629bb70414a5bdc18b189e6fbbb831e1b1bb393e53db831e1d0f2987e8c17460b5d0bf18774bab832cf910a765706130a1ea4f2e0d20fc3bd1a5c1845db73038b8309830f61617062cd21e69201f6e70660ce1e52ece0d6f74640199c1efa087d146eeda9c18b85a130415e60c8311336c7063c866034e8e0c2b6c3db60c1b048dbf303838308010bb885874174a17a5049b8790c13860c6b057985c2c3c561df104b6832d3cd830a75255f69b066d8220495a6061b0739820b70fd60c7f84b089bac199008359c2ece08e72dee8306c12361f1b05ad8786c2bb60b714e60bb30417a26b06fe60c7cec18cedcc18f1394693398366990fb87b3063ee2286f0b1887823198336c110248a43b698308010b0e857243b9229b6d260dd6952e820d70c260c58742e16088b0579857cc18d60bab10b77230618860d9cc460c246c3c363766d860c7dc42d5a1fed0bb6878242c624d8b25767fd063eb60c8724df77d063ee21e530f6d87f1c2ece1e091ab487fb36e83161d7da082f632e831f710f5889f44ada1c7418b6285d65e681fb418b6e87f637683161d0b2985e4c3f261f5d17fb822cc1985f341a318823a5ba821e73190085d9cb7ba091b04db91ac4abeddd418b62a9104184a9e410b628594c16e67cb13c7c9f9c412a62c771a3b8236415e60bd70b758590c3d0631613c5f829ac2cd61ef30af985a2c3d9608eb067287e4c3fc2548504948e8a33c8316c50b0e8594c16e67cb13c7c9f9c412a62c771a3b8236415e60bd70b758590c3d0631612f009e2fc14d6166b0b5b87bcc2be6168b047587e4c2f265485045e87b8c3fae09290bca820dc6c521f37104087f8412360cb7053a906fb4883161d048e85d7411d217b570008cc85e40285810f9b829d4196e2a7906418570c18d60a6b0b3582bcc3de615f304c58232c16560c0b52c0918c410e21fa11601a1e04c7164fdf05fea6e030f0308d905eb85a443fc20950cdc0c5b14c71675a505b8835c59b021fd756c085adca77e09310fb199ed41b6208372f98826e4108a0868d6c0c7a8c3be9cd8186009b21c7c720c1b33da87cec12421de8d2c0c5b14184a3f88c2c0c5b142c3a1e530fff8265561021dc54940829941aca1edd046e82b743cca16b70ae1832dc18d60a6b055682bcc3de616eb0fa585aac17d60c390f96858cc74621fd71ce082b5c1a621f3305b882d6c2eb60c1b0b0d8359c128e1dd30b3182c33250316c5644082be43ef208f9056b820dc3fae7511235882b6412360a830ae1829ac2cd61ef30af982cac179630a90bca85add51020cb70556b040351030cd5598072207e102087148407c207f6020ad6d840f820415ae90818bd09f1fbc103161d04388fe25f6025b21159f8a1dcefc2329f046c87e4c2f260bd70fae8944418d60af304c58252c2d2234f0fd80e0c0419aa0c830ae1859ac3ca215f305e585e55660308c3050a82dd4136e1f873741888fb06030cb7628085addea020a6b0f7982cac6d120aa30efa7d4062c3a165310e08270c2b861e432ddf714063c3a0aad60808246c3c361f5b0f138599c6122286f389782d7474420ba3062985f8ce771c1018fb887b6c3f8e1fed0536bd804438225711857aa80417adf6018fb8831ac2cd60af30af987f2c3c560bcb0faa8cb042f2a0bd7050aaa80611b209b731c588ca3e4031f710f909fefc2cd615f3068582f2c98fe0ad70bb08dd9c3e6e081b0f0d8315410aa0c1b048d829941aca1e6505ad8791c178e1edb0b5b832dc155a1fed050a826dc2eda1e090b18b40063c1a1e8d0f38780062d8a5d7f3a7f8246c3c361f5b045d8789c2cce4f7f0f9b82dccf3fe5cff3e7f8236417ae0a830ae1831ac2cd60af30af987f2c3c5608eb0faa85a44e94179ff864187994749215c30535859ac3de615f3061582f2c2f2a17a1056b87f8416e20d710bea82cb4143a0a1505e3826dc18360adb34045f3fea34a77e0ae7fc5b148d620af9056b5d3fe3db61fc70bb3906fc49220c1d0b5b82cb4c0fe0cb7064187d9413ea0d2b1f4c82caa9eff0c010f0e8786c11760c870f1382d74718a1efd05aa8325418fa0c4104e0857a2baff))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf150e768e9c4473418ed1859183214721db6d18600878742eaa70bf05aa69b4761a20805556861b46155a0a1d05e38306c144e9090f568d6d1c1801aad1998cbb344194a0aa50b928236554a2da5106578355c14ee0acf06cf8577c2ffe22d8f668ebd441b3e17ff4c6883294154a1725046caa945b4a20caf06ab829dc159e15df116c663475ea21ffd06ab829dc159e15df44286c3476aa239a0e868c30043c3608bb0643877a416aa175505909a213bea31f93059187c8cf1f1af518fb88794d76a21e2d0496b1d4554a217ed0452b45438ea316a50f92b454417d9bb51f5a887c95f4a22320f5a8c7875b4a2fe51045287bf43bfa473ee9a8c2b2417f20d70f1a8c363c2e9e1ecf05e78293c11ee170f40a882fe411b2244ee6a8d711c129ad9510ae16d5462e16088b054582bcc2be617f3063582eac2bd6a850eca8d72c42f26176b0579826ac2dd6c850f8a8eca456781b151853aa4543a2a3fe110fe36454751228151048d8321d9f2181518bb3a1943fca38c9154488c8041ace1767060d8246c3e0e1e275f886d94612aa1f0706438306c12360d674328cc805b221fa51856da8a443db5da51d448ab14334a3088b4c2889f8354a31f710f29878b4125a174f067f85bfc2d7e1fed053aa0946178e1fc7060d8246c10360a275a286b1476522d9113d9f8246d68a30c876048751462d8ac45105b9a914671fa2fd8e228c5b142e9239a11a6c8222d30a315f305d58c63b50a315c36428ebe442ca588518b628594c2c4a39a10b858222c15160af30af985fcc18d60bab0af58570d5f23ab91198473e463c4ec090c7c8c30043ee21f810420827442ba21ff10f3b85ddc156e16d7053a87fe4640a1e70d5c8c5874138615c306218e8e36723177105d5857cc1116b890d1c8fa2451921c3918400a92442c39fd918600878743eb6173b045d8789c2ccea5c12d18835c416ba0a53046c858f42bd20921063c87da373231fff7f4887b243d1e1f4f05678573c189e1f77047e87e3c14ea0c2d0bb082fe50d21fe91fd488c63dbd231fff0bc78287c2dbe15df0fef8257c2bee08fd05fc8597c14ea17614348eca451921fa918fff8c63d952216decd48c786c2e8e37670b1672a462bee08fd71087ca46114ab29185528c8041ace17675148c306c12361f076f087f246155a0ae5050e85d5452321fc6d648c2db42edac3c0c648c29d4f67ed91154488246c190ebf10d248c3694174a17a50f00a5c43712325210ef876246155a0ae50b067a247ae22a8918f0d8cb2412361edb0bb3981fc4921909185728ab14afa1a0918efca1b0381231e1d6b8898be57e230c010f0e85d5416aa16e50f72a3c46d37e0b5cfb88c2d7c11624406eb88e884418019711ea888e8c5f621a7118b858f9dc15e62c76fd88c5b142bee0b73458866c46fe7e0a750f0d8246db2218b118b6285d247342170b054582bcc2fe61dcb0635857ac3f2a165f3f9f8786c1236821104af829d5b221b511cf088257baa239e1104afb244418020a756c888246c3c36a210ec88c7b6c3f8e176769e089243922308fd0b2f6244611faf111d9e0a2a83622316c5057c823f4825de1118f2987f1c2ece2f42c088cae05fc23091b5f08c321dbc23d421126b678462d8a08e97508820ac1456162b0579857cc2fe61f8b0f1587a2c3c9694110bf48260c3fc2f4a0f508c260c3fc21dd4e508c5cb41646d21112b487bd3a42316830b9685753c4230c2d0b2f6884614c209610620608462ca615c360e09ec83b823b9c110a867046159234793d5f6b046178e1fc7060d8246c15b6d4118fadb05832823169106a182ad348231fff0b478207dd9c2169edc08c20042d8a161d7ff083694174a081f062a8772c15e616eb1b8c85d642ca68ae11f947ff861002161d0fffbcb843d9209c90ae48772417920a170f6b8575c2d1e1e8f05c782d3c3e9e0acf0ae7a2f841ab2332165f0c236555c18be18b6287d65d5c2a6e104798cc84184a16531d1887ddc15920a2d6ee08246c3db60807066387f1c2ecee461040d85c6d44c20c1b0f8d8593c18ce09270b328e88418aa3a4906298294c3b965e010b4187d8ccc7e0af306478232c2dd61eb90f598334bddc30adb0f6d8576c1836091b0f8d8319c3c4e08e749d069b862d8a0b730f2485b1458062f574d70c7d243eedeae185fcb2b8355c331b7058772b8674621f76c570ddb44bc01f2e18fffbb3843f6e169f0b6285d6598c1c2e19084831ab05c30b5b0aedb058379c316c50fe288ba46e31ece18bb885b142ca690e10602878143eb2162524a5793862c3a1dcb05e585f2c15e615f30ef9826ac2cd60ceb06ce8f0241385f0e1c55088205a1c32a99190064386100217715e308234419a20ad10b6887b4417ce09d7051b834dc176e0a7706bb858041a0208f15db0821c50ec316c50faca420376c316c5056b82b2417f21e510facbd5843e423767040d8786c1836091b0bc385d9c64020b730461a8e8418aa16650b5b85f35f8c1f5618b62858758e8217cd04e685adc136e166505b9ac5842f2a091544b083674d0a25808c4b0c320cab6a30a8d8b0c5b15474208254a3078586180285c10f0e705862f9a8bc0c0b0c30043ee20d7105b895fc57b81ee61eee094f55a3828c60c730c7dc43db616bb043d8201c198e15c70fe38269d14c2ea610f04a69863e8a3feef530c7dc417e209853ec7629863ca699c10ff682b4c118a95c10636689863c362a994c30609863f0efc6185ba906fb78c316c50faca6e8469c2ac619990ac18398c3798153d063186fb2a091b066387f1dc8c19461ead085873c8c30c010fb88dd9d2f42638b06b895fc4f37d9861840d85c6c18361f1b06338249d2741b0619cd085c2c11160af30af98772c18d60bab3de26fe862c3a16f305f987bcc2fe6092b0bd5b9e83ef430801062a9c20410a997a185169d693cf43802106ce69e861002161d062a821543cca096570d066e86c70216830b29827ccaf6a6e810af98310cd64193a185e68e8850781a3a18b0e8594c3b960bcb2f0082bcc2be6) (ReplayFast.packedGroup 6 0x376705b896f754122c1616a7882f44bff5a489853ab0243891316c55fd8821c570e217b56b84a0c2413ae098f0b6787d657e121f216884a8223c113244f7e9868227fe12b0b16a28b8d43fe13b7311a706fc270a12af0958588cc859e11af09d630a3c239e13d8b178f863c26109ed4510bb0b8d43ae130c010b628787410ca0c65069b8307c3bbe1f593cc0adcc5a6121e5f4284bcc261abe1761618474c262d8a34e17158835256721c309853aad943061316c50b0e8594d63e2b50906018280c11a60c770faca94c36a1316c50baca38255c12e1096284ccc85016185098b62858942ca639a10b8582a2d53820af30bf9831ac2bd633aee884c5895221338fd51e8784262ee216530602878143c3e0a75068f8cc849295ee0986a1836635c131f370bb0b00231c1309950400affc43e420aa106d0b00242d020cf30b79827cc17e60af30f79857cc2fe6174b06358352c199609eb0bd582fe42ee21f710b62858742ca6a0090602828142c0a1e0560d882365434253d531c59d695a382a4c10f04a824416e20d710bb7826bc17a21f3104d885de56e8209b93c9f8227b401337195428700262ee209f105fca35c37fe308010bb88587567a2ddf1066882b442da21ed104f8858041a0208f105fca9104f3020c55042a858541b3a09ab05d582bcc2be616cb0695831ac13d60ce51b8c8570c13865ed13ddf777c62ee216c50b29ab184180a160505a9858942c3ad8b14cf882bcc1356e2b105e5857cc2cd6a9f0ccf8c5b14184adfd0d4f8c570c13860a431d1c7c7c75de239a0d8f8cfcc535e2c6f10b6283095dde237670bb0aa2443e6eece1065b7bbc72de2ec70d778c5c2c11160af30af98772c1756e2b0cb78cdd9c2ec2a8914d9871bc62c3a165306018280c11a68e70cd78c2fe542e2e8f1061b8267da5e20cd5388d74bc62d8a0d1f40a88246c3eb60b7106b882f4519e2d4f105b9a13c54da21e1ec678c2ab5d98223f7050e753c62d8a1f79047c85dbc410209aec278c5c7c800a38cd05189d0dc113de8f18b62858742ca6b57159b88300c140616030f01831dc1a3a1f1d059f85b0de782e23159e0831ac14d6166b0fdf82bcc3de615f305b98592c185608eb6db8aab44137ddb71866a82364115e63ab6e18ba8442dea1f92d9b8e35c42d8a2c030b12b3b4346e30cf304f982fccc7020af30af985fcc18d609eb0bd5b21431ae308014b3885dc36ae308010bb8a79c5ece296714338a86844a62bc6154b88246d02a29a70d4b8c5b143eb60b7106b882364543e08f90f1885f3b42e31f71040d8951465920c1b042494f733ce3161d0b298300c14068e71863ba94c3ece308010bb8bb1c52ce30cd1056885b443da2b5b0c338ef18460c2ea717730a69c611b2092ef538decfd02a2091b0fad824ec1176166705b8b31c541220adb0aed8306c3e360bc704738f13bd8e316c505b98d67b98e30c010f0ea970419b23a217ec88314c173a087d0af485b042d51b8718b62858742ca60bc30be187d4c12ee0c2548386c1c62cd639210557641c66d8a0b92f038c26d410ea0c750edfb44c43e7dbfb18b29acec416f2f7b10fa985b1416e6f9d0fbd8c5b143eb217b563d865ec6131e1e1f60488347b8f6316c5291f85b153762dbb18fa487bdb376316c51d1882dcc2bf2f821057b7cec614eaeb50d9d8c20042ee2cb3104dab4ac43e42e5b1066882b442da21ed104f88275c1a6e0c7704bbad6c62c020d010478b1d03cb6316c55d58afac43f3e1ef70fac8f2c42f420cf305f98787c15e617f3053a831ac2f560d1f05b9beac38363082f11ac85a441731beb18b6287d65aa6216c55958adcc469c216251cd082fdc2e160a75057985fdc18d65e1efd58cee3c2c39bab18b62858742ca60c0305018583c3eb28bd11e586cac76e623cb0e958c5b142eb2c2b0f158e60c42c39a2b19c4085feb856308010bb8b12c419a20ad104f8831dc12ee0ad719909f1fc3e6e4c7f053a8342dd4420cb6e258c5b14e47e90b15c58c7d24121dd8b1867982fcc15e617f30ee5831ac2f567bc4d858c213c14ea0a4ec858c5b1474621ef70b12a02c67342170b044582a2c15e615f30bf9831ac175615eb15376dcc619e609f305f99ba0415e615f30bf9831ac13d617ab193766cc63c3ea411068f6acc618361e46e598eb8c56662f3319d1887bdb66634631499874cc618ea8760c998c5b14184ab530d198ff4c58663091b0f0db14c3fa6308070fe389244183a1f710f29b704442a20a731c636d4c72a62d5319d188243b2a6316c5291fa14c34a6338fd0b61714c7ae22be10c298c5b1474621df70fac8cc85626217f7689882fdc18ea359ed898c21d59da1d131bd9fa48c54721e13186008786c11760c870f13b50841882923171e8857a35c633a31047b738c62f6a329ec718c7be42dedf6318b6285a0c3e0a5eb8cb18c5d5416aafa3104e0878f51e21fa318600ba8c413d20b2106207a8c63c3a92310baa82d5413d21de56918c31f416b99231b17c87873c46341bf048d8786dfe81823184ba82b6416c28110ee18c5b14138a1dc556e88b2e398631e1b4618c22ec3c4eb4318ef4b858417d19431867c85b13c8630a7706bb8c8038863163104c4610c618020d713c2cb60c612421f68cc18c2155ef427a80d418e174580624b20c418c2b5c2f9af3d0d818c594c3f261793371f82c8cb01dc0318b0e824742c2ae4e1042a77f461002174b0ee5831ac12d6176b062a821553ba209c30fc98fe245b121f35045aafe842d01dbd186a18366442320d4b13788dc6317a3c2e10b617cf474ba216b6d9e8c3355bba1d3d18534835142cf1e3d1859082d5347a30db52f0f70f46751e0b877ee8ced841439bdd18643a1b43bba31fb55c0867746176a1e15042a6b7461002091906a085863eba33dc9059187c8c491e2e091d78697470ba20bb56fa861746176a329efce8c7d5c12ee5ead1f048243bd3a31df959e08c8041ace08e7060d87c6c16b615db5048687462ec21fe6e0e8c7dc43ca61edb0fe388c843c5a092d05f66bb4617f2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x805051b87a3c173e0c5f4ed47c3a727528a696fc4823f596d20bf9040085b142c3aac1150d083495b6d2ab695ed4beda50ed209c90ae4877242d1e0c4f05b9b2f830ed38fa962c47eda62c3a1e9d73d476da62c3a0a9d53d4aada615b2ed68e5b4c7fe55822a2617770b504412360807066385d9d74d2712f5ed4a058415b28668f6b4c2364b7ba588d6764955c416b6175b0fad8306c2c36091b064d8266c15b60bdb0f038251c174e0ae70fc3906fdd7520c010fb8878743ca60aad0ff685db416da1e0905288774c2c6243bd1eccac3043d1a0a8d062082d7416d21720e334c350d8b818669f770a6ea5a821ba6985ad8336c18361f1b05138259d27418a698f90b41a524d2d269c0d48c80324d30bf97e348dd9c1ac29ba90f0d7f1a6155a3767040d8786c1836091b05e387fb42eda0b6d0fb88794c3db617db0bb3b64443c121dd30b18b0724106a3767040d8306c16b61e476800741a7ef520ccf04e78253c2d8a0b73047e8353567a20c4f5ed485dcc3ee6eda8c7d4fa7255751f7a9ebd4ba7251751d7a9d3d4b1ea5cf534baf45d469ea6a75e8ba8e3d4f6ea43ce617730fb9b56a3b753bda955d466ea61236eba98461a09835753f3a948d482afb175308fd62c47cea611faece14ce4bf6a327531ffd053b82b3c1b3e17ff4ed47f6a659b28508ded4c3354155afea8ced4cb3658a11eda98f29bd6a5ab521e8f50d47d6a63ca60a1f50d4756a77352df890402828dc173e0c5f7cd4c23f58a11b9a98f90b46a4100a0a3705cf8317c193e08fd06a6ac183a353c1a90f29646a611fa0d4d62c4686a7bf12c1a98ee9a06a711821766ff54f42a42cfaeea9047eb34a3dd530c010fb8aeaa43ec21ee10ef082f9c142e1f170b4b82d5c19ae2cd95b946eaa7a5521ffd06ab829dc159e0d9f0aef85ffc59b29628e954c30043c3ae4a904d28219418ca0a97069b82e3c183e161f056f8777c107ed4a9166c8797ba9530a751ccc87953c95308fd6454be2a554a2093efc54e6ca4132e1f370f9f82cfc3c3eb0a8e454c213d616217617e486c2a664b2b990e854ea725be520bb705a782a7c19be08ff057fb1423be53e72905f38285c3e2e169705ab8335d8a11b72986cb82b9414ea3990f394e8ca4100a0a370f478287c173e0c5f628466ca614ea0a1d05e387f1c1836091b040d8289c190e7f3f484868ca618021e1d5d14a58a59a52a529043283195e6121e5ee694c78743ca60c230b11822fdb1220a754764694a75252b9290b678773d1251b929f494a24a53c520b3ef494e78a43e7da9298f64b04a43f1d8929f0948275c131e178f5858a3c23c253de290b2fb04a614ea9b1112488246d7ba1de29f714a38a33c539b1179d87b8a63c3e0a754d88bfd231c530bf96b1487cdd8a11d629853ab88c32c531e1d0f298240c1606173f053ab0f4374530995591487ff414ee0acf06cf8577c2ffec508d914c20042c3ad829054087b24139215c90ee482f243dae168f05c78333c139e15cf04a782fe5c8520d4d4214790a78852e5c90587710a62d22dbd0c214c5b1416e60c2517ab760a6100216c50b0eb6f24134a0ba50bd2824dc2f1e081f04ef85f7c3fbe171d0fafabf2416f20b7306a6904bb5f93bbc944e482364145e0d434a08878ac12560af30f79831ac3dd64600dde4c7c858721dbc9cae4878743ca61dc305118788c1aee085f05ff85dfc2d8a0b7306a68c18447deec710b5787fbc16f208f905b7834c5a7a239ef559885deb2b9385c962c47972611b2a2611bb3a27230b93e9c925d794ebd8a1299c986a6826dbd3930d4d044f6a72612ae1f5740d0627263ee2638b50d0a5e85ddc20d713b9d8782383931f710f2982b4c2d5ae1110bb687824170ac430e764d55c4e25d8ec9fee88251bed930bf905076db265f52238eeb64efe25bf126452f364c34c416e1a6c99e1ca4f038d931f710f6d85aec10f60807066387f1c134e4fab0f0462b26183a09ad188c6cb26132ad2c98b628224c2eb208e973a485ed541920cd5388d9a71d19920bf94c24bd52319931f715c648246c3db61fc70bb38c804837e0c1d5648988fb71930c010f0e8786c190e1e274918adb4416aa1755311f827942bca8f10d064ffd257e92aad10edf7fd2755a20d1edfa4eab44137e0cb77ba48e8c531a2aed10bfb7dd262e4ada51046cb1144125de74984da829d57c92bd49388daad24137e0cb70edfb14235693080141a49a71d221216010680ba125d04287811d1887e830693165304698d40b7a9316535aa4a35254a9208d3063bbd5231a9309bf40a47d5264a069108daa4c594c3ea6954984bb8db14bd59a549c0a4b842547a20c6b057985c2dc29239a11d18acf0415ad8949f2e082fa3e29308bb0f138935d2462e5c0f0a4c5b1417f27a31628460526196e0d1f62846f926114a0aa519008359c2ece0c1b048d87cec3c361e2756249c46d74928a49065bb1423f493d45104976e926bd5a08eb4918857cd6862b070e524f3a2416e18a49840085dc52212de21056885b4449ae92315a18877a417ae1ea9241f8e68c106dac498b0e8594c3c0634a90635a48c415e6b4310ef48252c115e1ea95c24c5a45dc11d849c76885b133093d78973c47a1262c3a080b060582bcc2be609ab0b75859ac138615c30b418320d918239c0dfc4c2295b381df8984528c8041ace176704738306c12361f1b417075e263c36d0e150b879e263ee2c38979c482d6c3eb62921060d8246c1ace32017118ab2449cc5f38985b8835c4d0124e637118b438582c1c389856d85b6c2bb60c1b0b0d87c6c16b61f0704ad82c1c11ce0b7106b88c805c462ead127317162789121e7304528c8041ace176704738306c12361f1b05ad8786c2bb617b50b0e8594d1d120bc30be187d4cfc1dde89c91882dc568621de96744c890508618e89840085dc5e5120cd1056885b443da209f104eb834dc18ee16010680823c58e823a311bb382b5be51316c50b29a8a2411a61f594f3868a262d8a17595e4460a262d8a0af954186f2262d8ac50904c78307db762) (ReplayFast.packedGroup 6 0x8cd6e1c66ce7fa72165f18fcb70e4119a164d0afba0ce417f2bbc94550823651bd18339f70cb5b23fa73d9390b26b94e42beecd390452a48e39a73b5390bdab44c52a71b53984da829d52a73fac104af794e610e20b4d0fafab8e44beed7114664764e7dc720aa51cec830b5627289398bdabcec56a21b1398f90a6c44598ac390f09cfe8647462fe3959ecb7763fc7308010b0e87b25a7b19e39e718ac0c3dc733a316b1c6b8e6136a0a755a88638e7cdb21f8efb1cc794cb992a5d8eb1ce68e43d920c170eeb85e3c11eeb3d962c4830b4109d9a39fd0cbb0e5387209a5059b857ddb8720c2d411c648e7758232010bb38bc24fe7d823985fc85d8575829f98ee1ccc7e4825d9c39ca1ca20e3d87308010b0e827242b921dc905e48575d87b19439d9ecb20e58b12b6c95c1cbe0e66d8ab030dc1cfa0e4185a09cd0f1f7a0e617ee1ecd0407720e617f216d6c41cc30043ee21e1d7eec8210413a215d10ee88575c2daeb3d9045b830b43ce20b5b0bad8306c2c360d4705138251c2f6ace316fa885e4c3f261eb70fb1972c412460d0d04f2836dc9e4a0b5cd9ecc31d5d8e1d3d984e4857243b920bc961ecc2e3d69b21f76feecf9b65f3b2ddd9e2c4bd76417ee09cd17d4b97643c7df5d9861687b34471e080f72ecc5ed59aa1a5d98f0db5c45e29185d9fb88823bbf3b308010b0e87ffc3d9209c90ae487724179208170f6b82e3c169e1f4f056787e3d95c216c50438830b569b20b79047c87c3c2ec29f9974e8824942ee6e8d8f36cc20042c3a16530fff8265566b21f3304a9b83643d9209c90ae487724179208170f6b82e3c169e1f4f056785b1418eaa6c10587a33643eee0af910bb6336610e2d4d95a6cc2fe45eadd4d98b6282de43ef208f9064787c3c1a8ae8d91bb38ee1de1c1e8d98f298206c3c360c1b048d85fec2ece32011c6978367feb20bb5602c8790cbc01ff598fffbbd642cae1fb779ac7bd6796b28f5967acc31d553918f598b62831d537d239a105db8e8c58b120ad70be6827342d6e09b766a88338c138ab1c0e5acc355c14eef359863ab6fa366b31e1d4eac859741aae0a7705678577de4b20c7551b8a21633ab3cd5905daab567ff32c058e6acc594d7cb20cd30b75827ac2bd60af30af985fcc18d609f30545aa564102e1ed71cd06a5662ee291590f78834dc18ea88590ae16456618eaf25954e48d384968181598b6282be5eba1be598b6287a0c190a8e595b2c82edde4b18e598fff87edde4b1b6598400858750cb209c90ee482ed4445186598bb8bc9643de20d3762c48e8c415ae09cd492c826dbe4b30c7554e48827ba4b39a915bcc649662ca60c7554e4bfe6580b2c58951b885f3510b2e1190ae1831ac14d6166b057987bcc2be616eb0595823ac19a638fd040085dc419a21ed10b5b82c8c720588598b2987a0c15060cd325a087c84fce234e0e02cc2004585e161cffccc594c3b962c1905e567e662ec20c2d50d06be663e6e09970b2fa0e63ef3317b562286de663c3a1e1b0fad822ec11f61e2710b4a2e6512920db104b487af44e623d890b3862e663c3a1e1b045d8789c42d2894905ae825a4610183998bdab1423fb33167d047e82df573320c2d654887cdc132ec998faccf61255fd1b5998b628594c1a861ec30f418334c19c61e456ff46e667633217610f9b8265c2cbec9998f9f82cfc3c3ebfe8d8ccf7264136ac199040f87e7d0931c1998b628594d553217530fab825dc3e7e8c910bac876fc3fc209834d4ca5a662f8a39a10b858322c15e61df305258312c6d1d9a9986a18e3f43d85aa99840085b142c3a849906d282e942f4a0c9704ef878042cbe8c910bacad443b9330c017e98b5e2412361f5b0b9d822ec3c4ecc3169a882dc43bd2894951f4612674e3216c50facadc64631e09ab05d582bcc2be6080b05058292c18d6088b5f8cb7c643c3e8c917c8c6fc67da320800ef8cfbc643e6e39a0f78ce32451e320cb77d2463c678cd20bd71cd06dc662ca608d34b8cc255c18eea450d38cc5b142ca61699648ca3245163208d304ab831dc3eb2a450c58cc20042d8a318f04d582eac15e615f304058282c1496084b0faca3465da330a01048087e8446218d198b6287d65f23217e9548c85b1413061fe10be282463f23317710b29830143c0a2ff9068f6a466196e3c58e48cc5b143e6e0997059f8787c2eb2dbe8f08cc26acfb020baae08cce8c42fcd81198f9b831d5f1d2174d0b5b6786618eaf8e8f70cc58742d2e0b37040f8277c2e3a31f96934aef23cc331f1705ab8365d0c330c7562847e8662f6aa9c8dd0cc5ed5a8a1da19e964b162334338a1905b8a05859fd28e60c50cc2d6da83208dad90cc5b250461d219d964b16232433173f053a856fb443316c50bac85b1416e617b56df47706618021e1d04328319415be0bdf06afb0c243cbdd419860d82c6c144e0cbb63f4710663ee21e530f04b1b243e8a9a6135558d3343fda0b3334d3b9b242f09d019840d85c6c18361f1b0f9d8249d8fd1ffe9d948a8cc37fd3325918c777fa62cda09b2cff4c5b1416e6dbe8d7f4c91243d85cfe9ac46b1fa43e760cbb060d82c6c103608db3e8471fa7f7d21e1cc3f4c5d35d8e1fbe9b5d68e83c17d1dbe99cd0a6fa62e16088b054582bcc2be617f3063582eac2bd6318f542868fa64482d830e1f4c5b1416e608fd11816f7a71bd21dc306bb87f7c17fe3cd90b57637a61002161d7f7482e942f4a09377274828bb8bd3c9e9276fb5b242e9a8aa105af834955822ab68e4f4c594c2f2a1dcb05e59780415e615f304a185bac2cd63fd8ff74f2ba56dd2a6e905db831dc12eef8e9047e8d7158b11b6e98b97a73a411fa73bd62c469ba62c3a32596d748227411fa22d8ed74cffe525d20aff2b96a2ea395d31fff0f7f857fc3f6e3cd90f9764ba63ffe82e91ffcad3a5b9d182e98fffb33a460c2dce9fc74857fb39d31fff0f9785cbdf1d1cce9847f82bfc60c2172eda74c23fc64b20aff17ac793a72822092b6274c7bcc3e1639a0fc74f63a571d308fd54e4763a7e1d2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c50b0e8794c150209c90ae48772417921f59412287e3d1922cc3106278246c17361edb0b5d821ec100e0cc70fe385d9d1c8ace4505f889bac3fd2814504c187f843ba61e1905e982e1414961ea505798aedb428b96990b6270517448a16c4c0a2c7dc43ca608c50f529d2cc3d120873600273917a0329a18c722f30c41236169b05cd87b6c18761dbb043d85bec100e0cc70fe38269c2ece15e76364b1065a0328a1940b0749162d8a08e9512278917048a1f8ed122c2dcdfb31c2458fefa8863048b099566227f1162d8a1f594ed477117588a16c4ce22c5b142c4aa450d622c7d659af1cc45840085b142c3a1fff044982dcc11facb850f64827242b921dc905e48205c142e1ed70aeb85a3c3d1e0b8f05a787d3c199e0acf04e78573dbf0a0ac9657077e162d8af7850fbb82be4119a1759709c7de162d8a08710fac831d50ff2b4d90ee2a9fe411b20b0f111487a0d4d823c6719a172e162c3a16530fffb96143b860bc30be187d4c3eae0cd704bb82ddc3b9e083f057f857fc7462090f056485b143eb20c7561fc796170b0a16c50facb27e30b0b3a3170c2ac6142d8aa985062bb3a13530b1fff40c28595d9d0a16c4d8c2c7ffc153e81850b4f786163ffe0bb70fdba06162d8ab4054b4282b242fce0ad70f7bb3a163eb28618c742c5b1411f2269f720282bdb2d0b1f710b628794d410a08050482834142e2e0897051b878dc1b1e161f052f827ddb90a164d0be6827343e3e0c9f0fac831d56e09dc85f64283565e6b1ec858b62a42143e3e1f59063a894c50fd257a9061782de43ef208f9042187dbc1b5e0a69052c87eec10f6161b048d8286c6ece2080c842c5b143eb29e18d042ccc65be0a17e7056b87bdd0c31df05c782b5c1411a21de70b1ba18631e0b1f6105f3b98636e0b3fc5760275c17780acf594382834dc183e8618c382f2414186e098f06cf831d5160ac5897c7491cb3160b16c50b2685f34139a171f044f8d4f44e9a3fc51c668270c504a0b79047c8210c2ede09af5482b941411b293c1041779417a4b2091b0b5d821ed2782082f06a2829a543f23130d482c2a95f809c905840085dc42d8a8619066882b443da209d7053b831d553f2c5890be6827342d6e09b77102a20c43ef208f9041b87f5d8c0afc055dfc718162c3a08d905eb8ca954d923c390635829ac15e61ef30f9582cacb57e2d691c817881616f209f90efc8f80c7169fc05e870b4963780b08d706bb8217d0c31ec059a9e89d34af5225fd1a018570b680b16c50f0f87d655f31e4058fb88794dfff21e2d04968315c176e0b4f066f823fc15feb0057cd4824fb600ba5d9048d87f1d800aa0059d188303b800b0ac9061687fb3fff3bef91990b87e43c92080164fcaefe4150209cf0fc7823f54ff208cd471c69fe63eeee6d943fcc5935b1d24f2cddfcf2fe43e6e1f3f0b2faffa55f31cbf98b0e8594c11fa83f90b4e82f0c2f86097761fce27e4d41d83f9e6fc824dd23f215f7736c85935dc32a1a0e6fcc5b15b3f20871057c823358bf281592100a0a238bf308010bb88334415a2d330ecfcf142415aee6d954fcc59350231c9f9e1f482cfb13f3164d046695cb5f1d2090ec8fcc23356221e1f9dc748265b43f30a851ecf87a9545623766df7cc5b154bb2091b0f6d85aec10f608070bb388c858df20ccf04e782dcd95f1c6f98b628cc852e32caf90fa4aabe335f30a7551bc876fb55f3e379048772be63ee21e53607c87894150a16850f4287fa43c121dd306c487ccdc9f2e77904008587413921dc9040b87b5c668629c3167c793e61002161d587c827243b9208170f6b82c3c14d20a5904218cd0c53861ec2d87cce8c5c6f20ad70afb85f9db7d1c0f98fb885b143d4af63906a282d1417a61e090484a5de4161e1f4971bc833db2ef3877973bce2de47462e3790afb61de6100217710b0e857243b9208170f6b8a68c63418b799d18b0de55392fd990bf364de615aee379fecca7e6346f309834d4c70de734a239a1056bba6e4185afd9978887b5e76cf215bed6bcc29d562f1cd79863aa76a31af3087542847d5e77fd28398dabcc23656861d5798fa48283b2af31e1d491885d5416aa1de90b72b48c372f31fff1d18bdb2332f3f179773c85c5c146e0a1f58bc7c5e63d1eee78d8bcfb9e43ee21609040282e7c18be16c505b9affa59771de798b6282dcdd0f1ee79e73c832955ea1ce79fb3caa945d6a1f6798552abd436cf316c50f0e8794c3ffe1ffd048182c0c13a615d306ab829dc159e0d9f0aef85ffc13fe33194a3c85a943e4a0ca5056488c8583a21e0f056d8246c18360d871d47821fc15f2c4790b3eb434328f3f8791d188783b48f332f118c7711e62d8a0b73695c7e1e610e298790bdaaab4330f3167d58547a1e63ee21e53403c878b4125a17b70ba782b7d04a2a0798bf685a9417d980798b62858750f7209a504ce82cdc2f1e081f050f8277c2fbeabb97d5c857dc3eb20af95a5c61ee797721ec90aeb87a3c171e9ab955dcecae5d6a1cbb9dadc82014162e163704c78307ddb72e8910b52b074412361e1b06438789d2f61edb9c6dc87bdc1592eb50c6dcc5b1415f2f2b8dadcc30043c3ad9b90432831942e6e161f12cc82b25e611d9b98b62830959371e9b98bb082b5b5373176104fb726e7e3721f574aa47c6e7fd721717051b82e7c6632bcb8d0dcc5b142ec21f4904fb7fae66632aeb9060b8275c2d9e8398d75cf5ae56d7208d10b3ba0ae36d73fa19795c75ae7cd7216774d5c79ae7b57208d11d1882b5df5730ac954489fcfbb57382b94d5cfa2442d4ac1d1655cc246c3c36d710f95cf686565730ca55da874ae63e9af5d0c95cc794c3f8e176745648924305731de70aebaf2e6734217b55aa8672e62c9a0c2d608c8e8c4471ef839741c6d2e61002161d0fff826941b4a0ba50bd28325c2d2e0937059b85e3c143e0cdf0b6f8577c3fbe1e010b8ea6ce43e4a0ca5056488c842bee0adb0f6d8306c12361f070f0d8789d767287390ee687b343ebea5d942ec61ce62f6aa4894a9c6ece62cbe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f905bc822942bee0baf4664821d5ce2a091b20dfa9c5416bde7158f0db88534e2b1653065185f4594221df5069582cac15e61ef30f1585bac3ed656ad0669832cc1b25e315d532832dde52292a505bc8e8c548c9dd15851b87a3c143ec364d68ac7ffc3bce17170b2ba1e95e52292a505fcb04634a2b0d59065282a942e4a08010fff823a411b2fe156d0a8234417ce0a370fdb858041a02f3b1065b821d5f349fe15840087ffc2e021f010fb08779c2e2e16570b0bbcec4172e3a31043a8260c2fcea9c97118a31943f2dda158fffb0854142e15d70f4787d3c161ef3b10627821d546f1e21586438789daac9c2158400858743ffef57906d282e942f4a1697059b8287c2dbe1e010b8ea24e3282b0c010fb885b143ffe09b55df28234413a215d10ef38575c2c6e0b37043b859dc16ee0a75055b87d65ffcac6a50beb7ff9611b209830ff08e8c42dae0bf904b882d6c11b60c1b058d8289c1976923105f4830a579c2dbe8ddf2c5b14112617590bb88594c3ffef5e50402828143c0a1f170b4f829d54b4af3310564adb937bcb1edb04eda779612360b1b0f138935d24627fdefaf2c5b143ffef1e50fab8335c12ee0c5f0aff829d416e61dbf4cf2f54c41592b6e5046ca8de4155df1e58400858743ffed6e50ae487724102e0a170f6b87a3c3e9eba25058785b1411b2dba54d70adb9617f292e4eb72c2005b6ca8ae50f808255d53923a31067e8c63c13560af304058282d7e318ae58fffa53942dbe0a7551b264b970a4a320106b382d9c2ece08e7060d8586c12361f1b05ad87cec16761e1b0f138576dbd1194e5fe52820042d8a1fff4ff4828dc3f6e16010680829d416e60cb77db2be6948c620871056482fe50a4ae43106b382d9c2ece1f6704738306c2c36091b058d87c6c16b61f3b059d8786c3c4e46b10aedb7993f6cbe5a50564b2b13b6cb1fff0fb082f9c2d2e1e5705ab829d58e8a1796e9b2c260c3fc2a37950a268d977d4a095ee1b2fa594127e99657cb2ace94178e1fc7060d8246c10360a270643b55972462fda50baa85c95c2621de527bf7e596136a0a7563a285afb32cb176150027a59702ca091f48b2826d41b6a0b1f50dcac5e322cb3a3154dcb1d155af20b1ec0b2ccc8554ca09b56df4779972462d7115abc877a417d27fdf690c830a4631e09ab05d582bcc2be60a4b06358212d94920af7515285fdb54cb3a31693287c941592fba505fb749974e8aa2650449b319344cbfc650bb0ac5442fedfc65d8bc85fdc17f2ffe9046cae864125dcc65dff4a061318cb318f05be826ac15e60c6b0ef5bd66348cbb865690caca942cfac3a4dc32c594c16f20bf94718857e5a4321ff7466482bdc631e0ca304d582eac15e615f30bb5877ac13d60d937b188feeb5f4b1fff0b0f87b7c3cbe3a310efb82b242ec2dc19043ab8a930f4b1f257dd2c32958662a3a4edd2c7c9446421edb048db2e963c361e274918a30c3674b1f710f29878b4125aa078d1d2c5a9583a1c3a5848d8786dfb4b0c010f0e822ec190e1e274b186b69618360b1b0513832ec150e9578ead2c23657bd195a585abbf113cb4b463143a26969611b2c1b118b4be463f34b16c5046c82f5c1a86169104c187f842c4a1ec31d18859ac3cd615f30bf98302c2c161fa104a86fa961002161d06d282e942f4a09df0f0085c753c21b6a5860087dc413a215d104b885b5b8d4b16c50b12a8de3f54b3a310ff36ea964642cab90f6d66a962ec20a0ef552c5b143ffe17616abc62a963ffe8245069f6ca9783a241bee952c7fe5382192a58449af293c54bbfe9628468a962d8a09830b82b5703f94b0c774e226f2970a4a1f214a92a5294103e82450f0f85b143e9217610f7b65296100298a50540a09143f1ef8a58b6287d242ec21f76cc52c5875a14a169d412287cfde14b16c50bb0ae2c3a14b16c50b0eb3c94193a0957063b8777d048a0b3f0faca8cc4136a9c44e792c5b15164aec257592aec950e4a165f0fac831d56a498725c122affa56809bb25840087c05048a0996f592c2004190282450f9b62c962d8a175971928e8c42ec21df6f192e0c94746217610bf360c977a4afd259d18ba6e37a4b8d250b6285d8546620a750fa485fdb1a4b087563a2ad4962c3a171d61c8654962f1e8245042785d855c6185258b62b44943d920c1704eb8263c2f1e16cf0ee7a09143eb2c0c4e892c20042d8a161d651282a042b921dc9040b87b5c2d1e0b8f06678273d048a1f8f4d12859f564321f591d1887ddd568a0b0f5d12ee12589d20d4acd12c5b143e92a1a10fbb72897984aec250b6282dcc3e92822518fc857dd1222165ec112e0914167e1f3f05fbb49150309ec2584d2a09143cbdcc258b6282655138a3a31541282694152e0d37060f8777c107e162f6e0c82d6410eac450d412c5dc42d8a16530fac82dcd9f8a0a050f028207c133e1f9f0f7ba8684631e0dab0f798352d8361cfc58b0e8594d0f8a0c0304ab831dc115effe904daa6a630f8b080161e287c043eaebfc118c7859f419fa09ab464882bcc172e080b0505821d57e31c3c58400858752b8a0da505d285e943c02171d0afba86842cfade91043aa78432b8b85c504bb82abdc0e2c9c4c2e2c23a5ffd209b549bcb114419eec14550d07271735f2ffe8c4e2f8714183e3a310f7bb49154341e1c5ff62834dc18eeb2c523187fb17dd8a083f1d18b73143bedeec58b0eadb14113a3a316e628583b6d8bb2c56a98b04642d8a3a310afb82dcc3eb2cac57ff4826d51d0abfe96d0c72b1728620cfd6d0c7cb1619aa9978d962c5b142c3a087150d0be3142cfa0b1d05b9833f56331dcc58b6285875f18a0c9d054e85b3c3bbe0bff0449a868416e68245067eb8de4167df8c58f28aa31411ae0d770ae7b0913518b16c56fa287b24182e09d70bc787d657e8a09956062f8224136ac74558586fd17b88a084eefa2c5b15768a09a5054b834dc171e1f594ba2b71143cbd974584cab70654e8b087563a2effa50a118745c6bc8c9645471bb458449a86842cfad24555a2c20043ee2) (ReplayFast.packedGroup 6 0x165706abb1dd611ae87758facb4dd3f6eb1f59523ca01d3b6eb1f5955ba66dd62eb216cf7abc6add63ffe0a570bdb87dfc2dfed375ceba8315c176e0b4f066f82b7c11fe0aff6e22a7ad33aeb080146ba82a04171ec3b4c6bac587572ea169d041fa95d5048a1f3ed2bac2655f2ea0c2d6a987e5d7e14ad854dcbac200562ea1f01054ba0914132e3a31506a85f9b62ebbe75063b8777c7462160f7f3a82ed53889fe75d06a82cfb7cebb675050f8587c746209f741228247c185af454db3ae19d4132aeb2566bc8269411fae274c33aee9d41a6ee9b4dd3af29d5d4ea165f5ff47a9d674620cfd625a729d700ea165f0b6282dcdc36abeb5675a789d62d8a165f643a82dcdc36abeb50fbc823e416f215f7047782ebc1592d875049282a942ee63201746c85d9c6ece091b5bcc761d618ea83f9046ca2b54145dc8758479ac1d4145a39d8d83ac31d4746215f7056487fe5ab4a92a4c03ac7dc43ffec1b579da8234410121de70aeb821dc3cee177773daa5ed7b88a08b6f3dac265544aa0ab7053aaaed5bcf208f31d18ad5558969abb58b62830b59b6a16d6f9dac7ffd3b6a0b8f05a787d3c159ec3b5c12287e3dbb6a0c2d6570776d7f14ad854cedae36d41aae0a7741cc736d616e6beb4c6dac7ffd2b6a16570fdba0e632b6bb9b505db82b7c2dfe895504caa7ad3736b89b5069ba0915d36beb25712a830b48c6189b5fd0cb71146642a555775aa3ad3c36b16c505b9a3ad3836b1f7105048285dd2a9beb58b6282be51d699eb59d18ac2d3dd6b16c51d18b3ad619f2c4b4c75afa7543c3a1e530fffa0915196a08e9765a8297412060b030f3b827fc2e7eb2b55fea8783c185aaad4d95aff2d5ae22081b512ab11e4183692194a5a7f2d744aac47954ea8773410fdecb5da02a0ae5996b3a31425a632d63ffe1edf0f2f8e8c53c6994b58adf821fc1b0e3a8ee25aeff55426984b58fff823a57faaa135050782fe5216a08d90f97affa593a9b0b58b7faf4d4127d90b58fffb02d55e6a9734e05ac794c3ffe16d3046b835dc10bea1350eff6bcd61aae0a7706cf827fc185aa25554ea65cd62d8a1fff5e9ab61542c9a0c2d0fe6857342cae1fb70b4f87a7c2f7e1e7f05b9b44d43ef215ef52ec8246c2d76087b769a6f4d618ae0bb7054fa6353da6b16c50fffb61542c9a0c2d0fe6857342cae1fb70b4f85efc3cfe0b73060c87fa57fd2913505348351414b208430bda9f06ba26bbfe94f1c644d63ffec9d50f97684d7dc6a0c2d4f1ab5755b0aa0cdf6cea678d6134a85d4f71ac5b141a1e0c0f04fb877dc2bee1fe70b6ba3555b0aa0b730b26adb243d9ab8390b62a70d43bb208f97a1a87c94194a23214e5c87b6c631e091b04d5a976415e6176b2c1f670d615ee15f96eaaae355686af435dff4b84e3686b16c50fbcbe0d419eec9d5781a8f844631df835846cb2e957bcaa955048d85aec10f6080776ea7c0d619eec9d518c7826ac1b560af30f79831ac3fd699d4dfeac5b155372a1d17aaab17556baaf5d5646aa17551aaac3654c6a830b5754a0b736b888206c14361e1b060d8586c123617fb0fdd87b6c2d7617671900ab75416f21f79047c82bdddbaaf799067b7b75611b2cdd4d6eaeffa53971cdd58b7b85ed595f1f5d58bb0857db6bab17610f07757563ee20a090ff3830b5b0a9c5d58bb08343b0bab1e970b9b830fd09a9d9d58b7fa635333ab17b55acc7a7561126b4b8d4eae4865daf1c9d58f0e8794c3ffe3a31576a825741aba16d30f698573c3fbe1dff0687bf5544a62a0d4d76ac78743ffe8ad50b2e879742eae1e7705678577c13fe1e0f129885cfc185a33210bb0aab57f0aae45576bc62b5701aa0995446abb55545aa178f7abc68b562c3a1fff41cc82694166e0a1f066f85b7c2e3a15f70564830b5b0aa7f3f0f0d8246c2ece3201589c613575f4a0c2d0efb6e356154aa9551900663563ffe17b7412a87dfb91ab1fff4d52623563ffe1ec905c782d3c3e9e1f77506ac30b42ec2d854c06ac2005beaa0a81712277d561002161d0fffbb555eaf209a506d282e94166e178f050f8337c2dbe15f70b2f8c7e41592cb550f909b0d43f29cb558b628224c16e6b4b905bcb17a42c9a17952f008250d5ab1fd558fef894c4117ddd558652af7944641ed558fb8828259aab16977b2a63557caaac254faaac5d842dadb5558b6b82b250e8a8f90f2aac20b55f49a5558fff834fc3cbe173f049f822dc117e8154f4aac5d5deca9a9558bb3a77943ecd89558b62bf9543cbe173f049f8213c132e175940aafb955d2c9fe558b6287d6418eaa9c962847b956746216c51c4c82dcd0309f655860087ffc170217810fb082f9c3e2e1e57066baa955048a0d970616bea9354ab17b50b62a56941b2ed8550bb087d243fcde255fe92b615344ab3321722a70956105ac364c12ac303c185ac364de2af0d95b0aa08bece2ac7ffc13fe1dff0fbfa41541a7df4558fff87a7c2f3e0a5f6e8a7915610ead364d22ac23642f6ad45106577e156136ad365490c7615720aa1dc3046b835dc2b9e085f0fef82ffd4431d0559d188343b20ab17710b628594c3ffe941563ca82014140a1e050f8b858dc2d3ef2c50baca1e941126a5a51d18adb943dedc7958fffb76543eae0cd704bb82ddc18be15ff7962876fc6632e715048d85d9c64020db57ecab4a95aa61fd958b6282dcd33c9dd958b6287ffd8b2a095705ab831dc2cee1eff7962826fc3eb208754e22716566642a515198c830043ee21fff454a87d8413c215e1060482f9c142e16970f2b85fc5fd2a0bf97d527fa5674621fe70564aba554e8a1796d74ac794d892a091b043d8571c3f8e176712488c804135a92b9060e8774c2f6ad4513f0d821cc3cb21e16c54ac7ffd5a2aa2950fdb87d3c2dbef578d14aee25411a215d7059ba9d14156ed4956cdc8c63c17560bf90af98f3c42dadd4959d18ada9416b6ada5046d7125611760c870f13a55e3712bf2c56e8aa1e95e12a88950452bffa3112beae149527c2561002161d718a836942f4a1fa504afbffa417f2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc8d54b9a757d6132a8aa4cafac5b155eea16c563bab67d46632d05569ba767d62d8a0c2d412282cfc2eb2ba74c4fac7ffc3ffa0d570aef85ffc13fe16c50faca01d5bdeaa4790f0777bd6185a08fd0b9f7bbd62d8a1e1d47baacbd42cba1e5d0ffe85d5c3cee15df0bff8e8c43c1e1f59403a833f417f2dc450b9fad75548aa90b4d97ac5b15c5ea174f6dba78bd62d8afcf5617ac5e3c3b9e9b74fe7ac3005a9ea0841059b859dc16ee3a316e22822ddeaaad854ea7ac7ffd11ea1eff0aff85b7c3dbe16c50faca01d43ffe2cd94e2abaa941a7d88f58b62b35555eea16c50f0eb3dd412ba1dc305ff87d65b88a08bf5e2a8e8c58ba9af758fefa1dd39eeb331969ba63dd62d8a1fff0fb08779c182e) (ReplayFast.packedGroup 2 0x995506abccc3601b16c5777aa8034182ec2f4d006c7dc57fea0a090b4bba5537feb1fff73fa8779c166e08770b3b82ddd2f6a0c2d0b6bbedd42d89e7f58b6287ffdb7ea1edf05ef830fd0ee9dbf58b6287ffd13eaf3f50ee1a1dd42bfdf3f58fffa57d43dfe1dff0b2b85b7c3ffed5f5069fae5e5dbea0d59665a7b7d62d8a17590fff8e8c4141e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15d70b4787d3c159e15cf43ba770362ee216c50fffa903411a209f105f38275c3f6e0a7706bba1dd3481b1fff58068263c103e0c1f054f85a7c1b3e880d41228787b101b) (ReplayFast.packedGroup 0 0x2d8a1fff6e0687b24142e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = true) (b22 : f 22 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 33, 45, 79, 90, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 33 ||| 2 ^ 45 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h33 : (2 ^ 33 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h33, h45, h79, h90, h113, h121, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 33/2=16 by decide, show 33%2=1 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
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
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b39 b45 b56 b60 b84 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x15b05ff40ffa1bfc0bfd01fec3bf81bfa05fd0cfe04fee01fc1efd077e81bf06bf60afc02fd0e7e833f013f7863f023f401fa1f7c0f7d03bec36f832da096d05be00b6e1e6c0e6d033680df069b60a6c026d0e36831b075f7c08d830da086d00360fd6835f61bac03ad0ed6815f065f702d60cd6826b403583d5b04be0d5682ab40558395bc1958095a00ad00be0f3ec3e581e5a072d0d960596e032c1d2d0696814b064b6092c012d0716868b028b7e022c1c2d0616839f019f4085b0c160416800b43f981f9b81f306f34179a03cc1dcd817302734039a1ecc0ecde06cc1acd056680b30733434fb066602668633401981e9b82d30353414fa194c1e4d80930113404fa084c004df0fc607c681e343718171a038d8763036340b1a198c098dc031838fa0c7d03460d46c1518051a1c8d06460246f0c460446802343e181e1b03860d8682c3406183a1b834301434321a090c010d8783038340c1a1a0c0a0dfc0418181a040d0c06023e82036000c1ff507fa85fd01fd701fa0efa837d40be833eb04fa077a81bd435e830fbc10f815ea02f50e7a067a813d618f408f5007a87dd03dd703ba0dba80dd43ae81aeb02ba0cba825d402e83cebe0e7406750d3a829d009d438eb063a023a861d410e800eb87ed03ed40f6a1bb40bb580ed001f43f7a0fbc1db5e0db405b50cda826d006d61eb40eb5035a86ad02ad7015a0e5a832d40968316b045a005a87cd41e680e6bf0d9a059a80cd43a681a6a0535864d024d40f7a01341e35c1c680c6a1a35051a011ac3868086a1835041a001af0fea03ea86f5417a807aa1dd583750175433aa09d401d5c3da81daa06d50d6a056ac05a819aa04d50dde046af803507d541eaa07541b5505aac06a83aaa0d5502aa0caae095401550f2a8395019560a5402550e2a82ef01157861500ef410aa00541f9583e501e54372a0b940395c3b281b2a05950cca04cac3b78032a1e95074a034aff0d4a054a80a543928192a0495862502254012a1f140f15c0e28362a0b15018a0e8ac1a280a2a1915048a008af0f0a030a868541428042a1c15810506054102a1fe40fe5c0fc837ca0be501f206dec3bc81bca05bd02f20cf2f8279007943dca0ee406e50572c39c819ca04e504720072e1f640f6503b286d902d9603641d6506b28159065978259005943cca0e64066586990299404ca1c640c65c30c810ca19bd00320fd2c1f480f4a1ba505d201d2fc3b481b4a05a50cd204d2806961ea40ea5035286a9026f705520152872943e48037b0792039286c941648064bc3a483d7a0ebd035e06928149619241abd04928049078970712055e818940578144b01120e5e832f43848097be042418250c5e822f002f4104b00120fe283f140f88378b87cf03cf40e7a0bc403c5877106cf41b8a09c401c5e0b3c1ec5076281b100cf61d3c1ac50562834f014f70e620662813143188118b006207a286d141688327bf80d1075141a8a0544194504a2c02883c8a0e4503220d22e0244093d0e228311011161844013d0422801107e1783e101e14370a0b8403850ec2c1b080b0a1e3d0cc2071ee01841e85034286a102a1602841c850642812102217c0c78010a0f0503820d8282c1603041d050d1e8341014170c820482878140c08340b05020102870141808147bc0808300a023d0e1e061ec0878100a00050ffc07fce17f807f90dfc82fe00fe61df80df902fc860f067e7e083c04f9047c803e03de40ef3001e0dbc82de406f03af3835e07f741fba07dc1979825e06f7417ba02781c79e0c780479043c801e07ee41f7303dc01ee86ee417700773876e077741bba05b819b98177026e405720cb804b9f0c5c045c802e43e701e72073986ce02ce406721d380539c33b8327209dd049c009cc1c700c721a39051c011cf0e1c061c810e430701073001c0fec83f640fb037b382f600f643bb20dd805d986760276403b21ed80ed9ff036c056c80b6439b019b204d986360236401b21f5801ddc3db836b20b590eac06acc32b012b201590f2c072cf032c0d2c8296404b038b20c598116061641dba08580059c1f300f3206dd0d6e056ec3730173203990ecc06ccf816606664133201981e99074cc0d3035320a99014c0e4ce0c9804990c4c80b7073760cdc0899004c813707c6783c601c6436320b1818dd82370746401ba1f5c0519c323012321e19070c030cc343014321c190c0c040cfc00303fd20fe90df405f480fa601e81ee907ae81ba06ba705740174873a431d011d307b403b486da416d006d3c3ad01ad2056904b403ae805a61e680e690334869a06d7701340e34831a416b830d3043401ae83ea43ab81abbe03a8055d0cae87aa03aa40d530d54055480aa4395012bb832a012a4315208a800a987ca03ca402ba1e5c0e5de065c0b290194874a034a6052819290d2e8297024a70f140714818a4345004bb05140114870a418503053f820a000a438ba0fc807c905e4c07901b9205c90ce404e4e01c81ec9076481b206b260ac802c90e64863202327803207d241e920b480349062ec1a900a921949022e0c2ee085c0e490d248292009261c480c490224861202127c3f101f1207890dc4002e82e261f9c0f9d03ce8362016270cc404c4806243d101d130dce0d4482a2405103913c191009120b9d0c440444c01103e120f0903840d84e03081d09068481420242601081e090704818206827e0a08020901ce87020302408130c040404800243fe01fe385fc01fc437e20bf003f1877c017c43b3a09f001f1e1ef00ef10d7882bc073c41b3b06780278863c411e001e387dc03dc40ee21b700b7180dc075c41ae205701971f00b80f38839c40ce034e20a71809c071c418e204701871c10e000e21fb103d802cec3760176203b10ed806d8f02d80cd8826c40360333b07580258802c43e601e6381cc06cc406621d300d31814c064c412620130099dfe1e300e310318868c028c4033b0f4e0118870c418601d3b820c000c43fa20fd01bd182f400f443ba20dd005d1e19d009d100e887b401a741da303680d6886a7415a005a387340334409a218d008d1803407d441ea207501b51f054e014e82d4406a0393a1d518327035440aa21950049dc12a002a21e5107280328c34a0313a089d05280128f0e2806288114430a010a30028004e87e441f203e3b82e400e441b22059019918264006443d2206900291f8724012443122089000910f88c1e2036220b1101880e88e0d100f1d0288864402446071c01110f0883840184786840284404221c100c110208c363830220b1d04080008e1fe00fe103f086f802f8603e01de106f0817806787c03c03dc20ee103700d7082b8602e01ce10470803807d8707b003b082d8406383a3b01b0068e814743ac01ac3c0ac032c209610f300c8ec0cc034c20a6101300e30e0c600461048e8018004761fa00fa10f0e838701877f03d00dd082e8407403b420da1868702684143a01a01ea1c0438383a0c1d03500d50c154005421ca10650020ef0450005083c840e4036420b2180c8074841a4205201921c3038103a0921000e0ff6c02403c420fed03f60df6f83880188434420a2002210e10c18403042082105f60fe0e07c01bc101f682f0077b603c01dc106f68370017078670027040bda01c01ec181b0067b4358209ec01edc0580198204c10c600460c01803e820f4103a00da0fc168006821d4106a00f7683bb60540194104a081bb06bb700a005768790405d80c830d200520873b438801883c08803082084100200fc083e0607801b8105c0833b00e070ec00276863b41b0011db02c000768660413000303e1e800e81034086a002a0405030fb60e408320409001edb8220002043e020f00070181db06c04160203001d01e1b6c0b6d01b6875b0340605000d6d0c808240004070f0003008680404003803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f77067a87a442d061eb504658332c669315b305d982dac10d635499f2487b0a4a93081b0bd34e5263b4e165294a4c7cb4165a177690a4c305419013e4986528784c2e6625a09324c56cc3dd53a4984dc832925493085506404c926128617389124c78cc2dd93c49840d8281a58931f6d0b294d12619120889053888222509316830f614c1262eea17951cc485b0a5f1309130b098284c3ea62b8985198594a671315b30fd982dac18d60a93054187b0a73131fab0ad98352c3d9638609f44c32244da223809b44c30042d1215eb05ad825041b220cc89e44c300417d617bb04a085704138215f89844c59b42ca520898af8833227e132d710f614bc266d62090a9b84c296c3bd61fba9d84c9f0411112b09840087fb43c26170b045585c7473420a031f38858e262130b7506374842610da0cc89f04c771c14b92e0992a887b0a6c130b991218857f414b92a09850d85b1a641316fd052e4882617da3c098476833225813264106854d0263d862bb104354e026177617bb0ef585fac16b61da7067d8888477613bf18f698594a57e31ec31d608f6c247e308011fb0832025be308010ff685b943dca1e43046885b0c4e8216749778c29e4190936f18af587fac3bd6081b046385e9c5b813cf19ad882a4a59e30bb306b54d3c62dfa16349278c2e3452e20d871d208888241e308f50f818bdc62faa39510f6149dc617660cca9db8c790c18712b718f098590c734221e105494b5c62b661faa9ab8c24843c71257185f585fac10b52971944882e34103617869f38c348418712e7192d887eaa6ce30cc904728b24416b52a718fff87f2c16560bad05064b1c61a6a17b49a38c244c16b60cdb0ef58786c10ce1fa716008594c18da1ed29dd8cb00411c92bb185d988ec2676326b10b8548ec61a1609589ed8c2a0c15252db18ad9826ca6b6315b305b5496c62b6616f311584a6c61766176a98d8c5c7443630aab0fd9827cc456136b18ad985c2a4d6315b30fd58aac63c8617750b6148ac615120ca50f9482ca4109124b18400829841ac20c809858c20742fba39309f98c20043f421661064049cc6133e0a570adf82d3c2bde1ebf0fdb8797c60620a2e9c98c20f43da52931854c82ce43eb21f989f18c267c14ae15bf05a7857bc54631ebf0fdb88684145d3c318edc8329258631de90af482f124863081d05cc876f415313031857a88682406308ab0b8e4ff4658820a9897e8c2dcc3ee615b30539822ac16d60a6b10b04f74619520ca496e8c56cc1b1535d185d987f2a4ba309830f694e74613363f91050d831b47da316c70bf64bb4610361f5b066449b4610361e5a9d68c2074137a1ebd059948b4612260b5b066d877ac3c3608fb046387e9c11ca17ed05f6831b45d2127518b44878a46d2208e5063687bec2fda1e1b0f634954617aa3951863587ecc3c9531518b8e87c0c3d853e518fd9831aa5ca33a4106644d9462d1209130fad82bec158e17a714488332417da1e290676823942da616529028c2bec11c93f918b448244c2d36099b0ef58286c16b61da70b63833242ca60ced05f64e6467e22081b14484c6461a6608e490c8c5fb447c21fb49748c34cc2ca536918b448244c19da1e290b29823943b4e2c918ef5823ea6923081b057d4924610360ac69c48c33b42ca52891856385e9c580217ec9f88c20743b8e1ea7052e8ec46102609bd0b094cc463d663d109188c206c2c753d118600820742fda08c7066382b1c3bd617eb040d8271c170e1ea70b098204c137a0a5d0af282f942d193411840087c842e420c049408c238413c209409008c2004151216110f08858c24fc30ca50f098eb044b421ec291f0ca1843e0d3de186528eb043d860cc30f998e684638221e1855587ecc3ed52ee18b448244c16b61edb0ed38f98265c31deb046348b862d4e3ce18bf582e1a59c30c0104638ad043bd60ae10ef08c18241c31e530b294fd863fda1e1304d98f5847d413b618ff68784c2de620a11eb0c56cc3ffa0803104049586103a1edd05ee8584a62c30a25061c48586758220609f30c33242ca636618ef887c9412513a6184008d0041511326186b487b0244c3080106308d90258c31735049a4d1863d860ba50bac4e186126a16749430c5fac198d30618af58250240c31fed0f098ae84100639a1176082a4a57430ca50ff68784c198616c30ffe896863e660a929cd0c7fb43c2608031f1048686414238a09f50c32943fda1e1304d985ecc18e615b30fd9829cc3f561f6b0f558948271430a891be08c2865f8208489050c32943fda1e130b79827cc3be615b30fd9829cc3f560aab06758948675820a930f998bb042d863e21862185c725c430a890fb7821224c430a890fff835bc10913221843283292444316890b54826a41991342185ad87d6c3bd6081b05538771c4b82161297e0c5ca4194937c18454832924f830a5b0f2d877ac10361da705638b70658020bec9ae0c2a8c14b925c1840e827f415fa0a5c98e0c2a243c26178905494bb06194a1f330b8187b0a75830ca50b998590c2d8522c1844187b0a79831e430468879d269830bb304e54930611120c890bf88c30612e209409060c790c11a20cc30f3a89d063f5615b30f654ad06103a08c70563877ac103615eb04e38796c2c760a5d064482bf458820d989b20c25841901264185d9821aa74831deb05ad4a9062e3a3241864087aac14e60c729620c3004103a0b190ede8250460830bc105cc48106139217ec9fc0c5bf41b312f818ef58206c2bd61e5b15c0c25042fe2088891c0c5e9c58023a8096c0c30043cb6163b10c08322417820a9890c0c30043fd61e5b04a082fc411113a818f4d87d6c158e0cb1045885a2417da17ed0b1487724199130818ef5857aa41031fab06614fc0618021feb0f2d8222419120bf11980c79c4128123018b44830ec3c761deb050d82d6c12b60cc90af8822227c030ca505128590c3c712601848c8250274031fed0f1c8310c2e3a3c01844185d625803300104894d006190208490bd987ecc13e53001865985acc2ca5) (ReplayFast.packedGroup 6 0x29f904444d7962f2a29e492f2c5a242d9235a494f2cd394500931e594028879619061ec29f72c5a247d1208890f648a7e41226099b1fc88286c2da63ed09a72cd0a413a924e58fcc82aec3c4e3fc49872c5fac17d520e58bf68c16417d92f65848985d0c18ca16d30bf68231c3bd60abb0f138c9226acb08630409495961036163b19144a59612261e250671890927ccb1ec30b6187c0c51d12665840082a243c2209110b1c48996187632289e32c5e6416b12c65858a85eb42f692465846385fb270cb1dc513124a19614860a929832c26b42ea5206586528784c2e160b6b05498590c144a163899d2c2004151216b104d8835e26b4b09c919bc832c2734b1fed040e85d0c115615ab0b8e8e6843c7a0c550b5e85fa415320d990eee8297417fa09c70ef58209a614b0a890f098591418f12f258441835626e4b0bed0bf6823b44ad12b25840082a242d6209b104bc4b49665c20b5a9a92c244c3b4e16671e424a49662b208ed1b784849613363f91050d87eb47da126258b3687b4a744b15b318124a89611f630811112ca04418013c25848982bec2f4e2425964282392704b16530f9282392604b090b104c480965ca208fa9fe2c22e416721fbd04a149f162d1222d1066482c944ea237d89ee2cbb143c252dc586528784c4d8a1683066287b0c3f5615b31762c5c2c16d634f89362c5a0c68113ac585b58ab165ae216c29962cdbe416d522c58b448207412260ac505748b914164a17250f128332416b61f5b066d877ac10361e1b061d82eec2b761dc70fd3890c42cf21653052e8568c3bf12e45840e82394701208fb057d877ac103609bb04e3858ec1532243105cc8286414ba167904ee877e26f0b081d05ad85d6c3eb61deb0bf58206c187616bb043d856ec3b8e0a99053c85ba43eb20885052e82ef42e712a85840e858ec3b8e36089e42c2ccc2ca52c858ae28594a690b0c010ef082b84128128858ad98c216150620858fd587b0a7e0b0ca506128a3e26e0b17a71382cc22451213b058ef585a6c3e61330585e482392460b0d0b132087b0a5a0b1689048982f243b8a29059624877b2620b0c5905e24841618e209409f02c300412260a2d18ac8250418e20c8913ac8296c4f82166d0ef587db4729128058f0985e5413aa0a4b0f25856cc3f660b6b06358cfe615260a430b614f7e6180209a10550832e24bf31df70fba8f5e253f30c010458832c4154209c104a04dbe62b660a8a937cc784c3de61df305d9829cc3e160ceb1a7cc2a4c194a164318b04a3e63c261f51041c85c2c3e1615b305d987eac2ed62bf099bcc266c541217ec9ebcc32943c261e430b6187eac10d615b305d985c2c16d60d0b1db882a94144a3098993cc300411120c8904f88cc0268f31e29123cc5a2412260c290f928222414b61e5b0ef58206c3b4e0ac719dcc594c3f5a1dec9edcc2a24194a1e13054182a4c16d60ceb0ad9829cc12161df3042482a44118a1e58995cc5e94194922b98ba2835e27973173d0b8e4b2e647b21faa9a5cc2dac3ed615b30fd98292c2f6621389f9cc7eac18d615b30fd9826cc3c962138999cc58641b31233984f88274412512d39845587aac2b660a730525831cc4273226119544f8e62d120cf10414824142fd20cb8951cc20742be20c850f82831f43bc5343984318fc42487316891b288206c3cb608890514830a46fb30bed04728ef663d8e1e1b0f7d4cf66185208e491ecc56cc2de638a096ecc7fa43de2090492ecc20743c6a2ad90f6e8297243b30cf50ff74fb662d120a5b046382c2414520bec956cc2074186a15bd0f1a4f3662fd6165a966cc5a242bd61feb0ef58206c14b608c70fad832245ed217ec93acc32244da2289095acc30042e5a0c89044482fb42f8216090ba6830d252b30af51f944c5662d1209130ff58dbc410361f6d0fad85e9c5122308906644f166100208610f308320248b31eb51c508e0a41195305992e08be2240b30a5b0f2d8356c3bd6081b0f0d8271c3b4e0ac70ad38c5a25b33252910d04d6663d22168305ac4e666100e0a070b03877ac10360a1b04e38769c158e09a718b44ca6615ea0bee914cc5bcc13e615b30fd98282c15563469064c4c266152620998541825627e331f6b1f244bc662e1e1dfd158c49c663c360bc712e04ac661802081d0534859a42e1e099905968e4661876163b0f1d877ac10360a1b0ed382b1c512209a71bb44c8663fda0b3d060c4f0663fda09b30bd9831cc2b661fb305398282c3f561f6b0f55832647c92171d0fae87b0a47d309b30bd9831cc2b661fb3053987eac3ed61eab1f248c5425dd31fed05b9884a42b661f0310184cba6103a161b13b48786c3dfa0cfd05e38297251d308430b8e4c3a617660b8a9074c26cc2b66097297b4c27241991376997c482fb24ed315eb0ff58dbc43bd6081b055385e9c5f12289092b4c33243eda308894b4c89a410013169840e82cb42fda0bed17c4899a619fa1efd052e4a9a63e5a1e710644489a613662b0906404b1a61106171c9a34c7fb41afa24c89c34c7aac2e3928698f09822ac155615b30fd987eac3ed63ac11ed889f8267531fed0f0987ff410060ac29ad4c32944b530ca906bb4e6a6177216ce94d4c20043ffe0c91066082304175a0d0c9354c2d743d853aa98f37859bc655308010bea82f5466521615052a8c9027153175d0f9e85c72615316150640482a676c238a09f94c2d9c3cae372990d089ca6505225289d94c2a2476c230a09994c7fb42faa0bd5050a831542e3925298ff682df412fa171c9894c790c3e9d212985b987dcc2b660a7305b5829ac6a912a29869a831d264530c01040e829a42cd20a989a14cf9246b620a4a9c14c56cc2de5282985558c0a63f66202984f98e2827f93165317e4c59b4739137c98be48364445913bc9840e8244c19c616e31ee4c594c14ba17a7040d8771a739316ed0ef64a726122615eb0ff5877ac103608670bd38efc27593086d0f768cb262fea0ccc9164c5d0c2f9208510afa4d326789228909264c5df42e3938c98f3b82bdc3dee)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20038b0285b5a7ffb1ea306b88204c19123bfd8ad38786c1ab533fd868285a943c093dfd8f7187fc46bfb09cd044487e1c53fb1deb052d4c7f6126a1f9504ea832943c261fff053a859d411a20d51046b8edf42dae277d0bb68344c2cc61fd31b9e858142d0a172293bec258c2c993b7d8f12828645b02081b059d87aec15f60b39047287e64138a230114984f9f654fa1e56973ec20745d2a25c1061e8584a54fb1f9505b08b82244fb24910ef64f1f63c263fdd0421899b42d861fab0435856cc17660d8b06a587b2c185615ab05b58312c3f960b2b0f3582a4c767a0b3706168aaf43cae1f9505b082f524d7b1e3b050d8269a557b0ca50ff68ccf42dae08250b31834142c0a0abd0b42827542e4616831b9ec7ffc175a21dc9d9ec315414c6164c999ec784c3f2a09d51c9e8774c58c20a749c9ec20742d7a164d0bf482cdc3dc61ff104448296c1ab61deb0f0d826ec3f7609c70ad382a1414ba08130b51829e27fbb1e13064182d4c12a60843133685b0c10d60bb3062587f2c2c1a0d15176e4a7762b661fab1d16487762c1a0d149f6ec574c7b612edd8fca827526dbb08d10b3a49b763f660d729d6ec7eb43da52add8ef78295c1b3e34dc9e6ec320c15252cdd8fb582a4a69bb08010ff68784c6cba1ffd04018280c19861fab0435831ac2b660bb30fd9826cc1a161e4b113085f5417aa08550640833042d820d589b2ecccb448b9265d85b587dac2b661fb3052587eac1556345d969685b0a48bb080106528277c4e3a0a15124e85f5413aa1e2104418aa7419020b410ba08c67416d615b3048587eac68c1319d9f2487b0c10d60bb30685832943b4a1758954ec26cc2f6615b30fd987eac7e321ec2924ec292c3c96266d0ad987ecc11560b6b06358ab524e3b1fed1af68b8742e3a08ab0555856cc3f661fab0fb58f924623b16c30f0982a0c50c92e1d8fca8e8726c3b09b31cb685eca743b221d05ea8210c4cd9221d960e8b2e474592c1d84008f9243e86176b0fb5823ac4cda0bb30fd9821cc13aa09cb0bd987d2c3fca1615049a896b26bdb1fed1d768f92416d61f6b0ad987ecc3f560aab14748330a75db1fed0f6187eac18d615b30fd9826cc1a9608ab0f2585c7466da1f9504ea87f942c2a093504218aeb266db080117048bdc42caa30a89ab6c7e542e39256d8f0a8a92272db15b30fd987eac3ed62c6c9f36c2aac5cdb1fb30fb58a1924cdb0a4b0f25856cc3f660b6b06358b1b67c9216c29a36cea047d12081b0b3887fac3cb6212516f24beb6750237ad9368822224f5b084305218acb2575b08010b6187eac2b6609b30f65896b619020a210b3a4a6b67d5a0d15067489b127d5b1fed0bae82b74681126ad86008207419120a5b0b2d8796c3bd617eb040d857ac138e091b0b3d82bec12820a5d04728b0c410412b2d93c682a4a665b1fd118188a8b462592d2d8ff685f5471520bd49c96c5c743f060a929896cf7442bed212d8ad987ecc11560b6b06358eb52745b08430b614a8b6125a3c750edf8cd34485a0a4f16aa490b6103a091315e68add46caa081b0f5d82b1c6ca2327505f64af361802168904898332459b20b5b0bad8336c3bd617eb0f0d8296c118e16bb0fd382224191217ed05f6825c43f5a09411398826841542374d0b2985c943c663df89ba6c207412261e03068187ce2669b0c010b4485d0c4dea09711ac68add419920b5b0bad87d6c3bd617eb040d8296c18760887046382d1c3fd60889139885c94645209410bf885bb44be92f8d860c824126f1b2cb90f6149e363fda0b6b0fb5856cc3f661fab05558c5426b1b0c010b4482074781a0cc905ad85d6c3eb608db066d877ac2fd6081b050d8786c14b608fb04438231c193616bb0ff585cec3f4e0889047289cc46a1a16690f3482e042ba20b389a86c3004103a09130ba1825047bf209a105508780c16721f990ae28594c3c6625f49e06cd0344e612c0d8ba1897d2681b081d048985d0c2e9e3655040d82cec3d760c8705638349c5bea1e0306818da544be92df58ba18e7d44beb39750ef64e7d62d12081d0ba1833b42c523c250fcc8ff124deb168906448296c2cb61e5b0ef585fac10360b5b055d85a1c3b4e0b87057d8321c158e0cc916ba8add62d121e29123c82c943f9d2d758ba18239452ea39758bd6857d252eb081d0489877b419da08ed0ffa8263411a61653193ac780c1a0636949e3ac30042d12081d048985d0c1892086d0b388322414b6165b0f2d8256c3bd617eb040d8286c2bd6089b055d85a1c138e1da7056d8776c2bf60b870b938321c158e1e3b0613877b42fda2535109a85e743c060d03044e85a743f9e0bfd119a8ecd6117217390b5085742466b0c01063288b2466720940929ac207412261fc3061182632426b09130ba18df543fea1f6d168288b242ca617c90afa831442b6a0b8d04d18768c64522035840e829745fab0be912184df561802081d04c687a34107a25d50be4877042b6a099492eac244c11a616c50bd14c7562e3a1f830b614fb5618020d9b061d8c10411e13ad58b618ab563fda1e1305218210c15262ec10b8e493562d123655066482d6c19b61deb0f0d8231c3f4e17ed05f68af94122523558bd685a543d192d5592b28d9426aab17f10b7649556103a3c5504894a5562d120aa71a2a8b9427cab0d19052e4b956146617e29b2ac30043fd61e5b04448322413e230c09e2ac7f0c104608129a2ac5a243d4e15a7040d8786c158e0d5b05f6828a41111279586008d9441036179b0f2d858ec3b8e0c89047882f045d29299584098284c13ba08629f4ac879415252e9592e082e626d2b168906b6823b42c520bdf045c85e543f9e2d990f2182344195634c104ba48256180209c1047885eb42ca127158b4487cec11761deb0bf582d6c2cb60cfb06648cf64111129158b4482714642a15d9045d85fac2cb60cc7150ac8104191132158b4485b243b920c890bf6892443cb538158bc282e142bed3015865287f946bca09d50f998792c7ca231e495f2c7eb4191a165305198204a5bcb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd25066487b2411c9349b8fb6835541399389b866a8ab725137212b0f098d4ac44d626f305498794c69d63b6b168d8afaa4637081b0ff58a7e25a3729eb1c8d8f9ac1111391b860085a24134209f10664827243d923c1b040d858ec3b8e221b92e08366278370913057d82b1c2f4e08e51748877b2603708010ff685cf4117a266d04ea87d0417a92beb8fff8e7ac3c7a09631e558baac4ed615de9cf5cfdac3fd929eb86008207478e60a1304098277415fa25c11e558271c12821deb059388daa69d70b5b0fad877ac10360aa71075cadac5cc53f6b8b8e8a2141155376b864489dae7b9608889db5cf9ac19112b6b857e8284a66d7081311b5c25c43ce2086296b5c30042d120cc90b04831c410b630e504a04f9ae14b60d5b0ef58786c138e15a71935c97041425226b860087fb441561e3d0b9e822f45cc616c313368206c3eb63cab175583224111225ab04a082fc43e5e15e71f55496ae2d120c710664857c42bce2cb89f55c898417a92eab840e8296c1ab61deb0f0d8271c2b4e3a629e55c20742bd6161b0ef58786c154e0bc71d31482ae3fda1e130b8e822ac195615b305d987eac1ad616c30ae982d8a6a571fed06398d87414e6173d1c34484ae3ffe3cf312f98206c3eb60afb0f2385d1c158e17a70f3388c2c191208891ce582a5c6595202b8af88d5ca7f971fed0f0989bcc12c60a930b8e8320c47973f0904554f72e180216890bf88f5ca4b97357304a04e72e1802168904898b7cc2dea390b04a0827c42fe2394b06644cb2e10020c010b448962c5c963b4b04a08350418e20c8106648d87418520a2917854ed2e2d1209130fff827c42fe20bf10664832bc729709c90f64877b411ca3e4b869985bb25c970801060085a243fda1e13048987ffc4de60a930f298594c5052171d0b9e8258c6c3a0c8106a08250413e217f106648577c13921ec91ac5cc6443bd9258b860085a24184209410638833242be21df10614828a43fda2f0b0b6187eac2b6608ab0b8e878f47e1626f30531822ba7e172af30f094bc2e3c2609130bc18574c166620e1054948c2e1ab63c0b0f0d833f42b4e0a129c85c5a2412260c890444825c418e20cc90614828a411ca1ded1105c5b4c12d93c0b840e8296c1ab61deb0f0d8271c2b4e0a5d0f7e8284a5fe71fed05b587dac2b661fb30fd582aac797216c296f9c5a2440b22e9292f9c20742bd6161b0ef58786c154e0bc713348284a4de71e630b318ceca55e70a930f29895ca45e709f511c04f3ce3d4e2e63067e8284a49e70c010b448769c2f4e1fa70ef58206c3c360a5b0ff58336c191208891eb9c25043be235738638833224ae7081d0489877f478e60a130609822cc2ca617a7040d8771c550a0c3d052e4f1ce18020aa704d38569c3bd60a1b0f0d857ac138e1e3b06ad825045d2a0bc106444cece3fda1e130b8e8eacc115615d315624e6ce10020ca50fe28d5c418093eb38b4482d6c78122ee09359c5d442ce93ab38ff685c741ac62cf106554f2ce2d1215eb0ff5877ac10360a5b0fad83224111216710ef8833224e670801054487ffc2d621eb104d8856c417120b570b9b822dc2d6e1db70b0087a241b122f23061b8f0cc586617850fdb4f0ce165a1fb69619c90cc68671eb30fdb490ce3fda2fa30b6187eac10d615b305d98582c1b161ecb061587cac115615ab05b587bac1a1616eb0b8e878f4752637630ff68784c3ffe2e53059b8f94c1526176d0f2987edc7aa616d711a985fa4157a081904ba8235c1aa21dfd157188c441b31235399fe832927aa709130f718e4f45cc60b95040d8f7f42f4e2c489f29cd94c3f6d2e538f2a859326ca71689065287fb44b260b95055e8ce4c106617c5041285b5c3dc63dfd1731823b410361f5b057d82b1c2f4e3f6299c9c784c1ada1fd31efe834142dad259386528e4f42dae08250bd2858127d2717f104a04ba4e1912289104e48d94275271fed0f098318c117a376318498b58c76c60a930f298978a61271e130b7a858dc7c2616630ee985b5c12ea1fb704688b98c11ae1799040d8789415f608e505a28d6627c2716890f098244c15261e5306418978c12c60a4d0fdb85b5c1ada2e63040d82bec3c8e0ac70bd3877b42ca61ead069282394168a0bc90ba98cb0c12d925e38fff82cdc2eda097506a88234411ae2ae3040d8b98c3f6d2ae38b448244c3eb609db057d82b1c2f4e16530b9287db46cc23f6384728b41419913763865289d8e19521e569db1c29343f6e0d6d17318924417d92d6384898274c3f6e2e63040d85e9c512230891b284b98e103a1dc70f538e98e14ba2a63850982774102522638ef58271a78c717ad058a85fb4118e0cc70ef585fac120e1f0716384be8e71461ec311d187fb451d23e6d0f0948e8e3fda081d0641858dc2dea08430b8e822ac2b6617cb1491824dc3f6e17ad058a8e66451221e35156c8206c3dfa3e089c51c7fb43f5615b304558a3a27e4715a104a04bc8e3fda1fb70f598b08c2e3a08ab0555856cc3f661fab0fb58c4743d8529238f0982d4c12a6160c9f11c290c79b92e23840e858ec3b8e1ea7173e8c88e4b820a5d0b718284a58471e3d0bc28f1f43d861fab0435831ac2b660bb30fd98582c1b160d4b0f65830ac3e5615ab04b582dac17e60d0b0b458312c3f960b2b0f3585bac3c9608431e614cb0e64860a2304094f30e194a1e131f3e87cb463fa1f951704827543fca093713c182cdc149a3b3d0b2689df41ada0a93063185b5c7ffa0ad70fa28c90c10260a23055185d4c3d5a2ce10ef64c90e2d120aa70f538569c3bd6081b0f0d82d6c158e0d5b0ef68222410da208893c1c5e34194a17611c4185694430616bd1c9e85b5c103216850bcc8a6b243070ca50f098318c7ffa0ad70b4285b5c2ec61dd304ba8354411a23b7d046b4e20e194a1fed0f098b40c60060c63065e8fff4180a0ad70bb18344c164622b89681c32943ffe0aa515018e4f42dae08250fe285db42f320a750f9a82d6254070ca50f0987ffc17a6176d0bb1829d43f8a1f351e324c00e727a) (ReplayFast.packedGroup 6 0x16d9049c823926a9f24bb040082a247e1e165d06918963c3e0609151a478aa743d861fab0435856cc176616f30f658772c3f9609ab0424834343c1a16dd04d682fd43f1a084d04748f03c12ea0cd106404963e1802081d172b8a1dc59b2289104728250410362a7705038771c11120a5d0ad08d3c2691f0ca50f818d43c3d861f4516878fa5a7e1f0ca5178b8e7dc5cae350f0fa28320c7d2e1ec31687c99042dd5350f85448784c781e16c30fd5856cc2de60b6b0f758212458ae0a929507c5b0c4d2e3cf10fd54f03e4f5a1e129607c5a243d9209c5064487e6414b61deb069d4ffde487226b697fbc57f4641137f7848982b1c2f4e38910ef64cfde3ea6096c91fbc582411113df7860082fc413421f3904524e7de2d120c49190a8a1dc7d6e2cd904728a9dc191208890638827242ce217ed14488231c198e081b0ef585fac3bf60a070ee38241c3e0e0d35060087fb4103a09410ad0892ec186a16350aee8365414ba08750f1e82c0c4796171c953bc244c14b61e5b13e0877ac10360d330ed389c1250ef1689057d87bec10361e1b0f2d87b1c54293bb786008fadc6ca22955040d85e6c3cb63fd706448ca5c150224d504784fade2d121ec905e489d624d6f16890489833246ca2295505ad88b44103608130ef58796c148e08c7064485fb43ea60c8d04b64ecde2e86089b055d835ec3c4e15d104528250c3e7139378b448b0dc10363c1b04e4821b41912165b06ad85fac3c3617270ad38d592586f1e5b0f9387a9c19122b6704094c0de6a4a0b3906a14ff5e1802081d048987fac3cb61f270f538b98c12820c89040987c7411a6236a94ebcb95c63af16831bc64875e2d123cd7040d8796c11120c2905148239477b21dec9e6bc5a2415f60ac70472878a43bd928d79054828ba61af16891b488c55c10361e5b1b2a82224185208e5067d87bec2fd61e1b0b2387b1c12da1dec98abc244c15f617a71c124b95e497616f5066f4995e2d122e6317558206c191209c91e0d4b15e194a162510cb4915e12261653142bc769c73ce0ba6902bc5a24154e1ea70ad3877ac10361e1b0af582d6c1a8e0ac706ad83224111209c918cbcf72c7391219785b6820ca7d2f092318324ba5e180209a10b0449a5e2d860833132487eaa652f1689064487be410260aa70ef58e25e2bd60b5b193c83322412f0c01150b85a225e2f081d0f098244c3ffe0c6305c28bfcc4a4e0d9d0bce8314c132e089d0f498364c2e7e2d67055789bcc66ce0a92950bc77c42fe20cc905ad87d6c3bd6081b052d87fac54d20940900bc5a2411120a5b0ef582d6c2d0e1f87066485fd411da16cc96f3c23b42d9a170d0ef64e79e3bd617eb046382d1c73913ee7860085a2411f60cfb057d877ac2fd6081b0af582d6c2e4e1e5b0f53832241112081311b58250413e20cc905388ad9e2ce2086299b3c7fb474f63f6a9eb3c9c543db12d678b4487fb4100a352704df87acc4156173d065e85b0c3f5615b30b7985c2c6b4e081b0fad82bec574e08e50be2824943c4a0cc90fe782b243c720ad117104ae9e18ca34a7155387fc42be221a69ad3c796c3e4e1ea710c08cdac191121a78b4487d6c2e8e0ac7066482f2473912aa784448296c3bd609bb0fdd8bbc2694f16891f8085b1410361f5b0664857c411120a5b06ad877ac3c361fbb0ad38321411f208129a93c7cb4137d252791238e91c424d292786448bb1c111121278fff8d4ac744e0c3f0f59834fa744f1fff1e1385e3c444f1eb30ba74f09e3fda1e1312a38db1c3d662c010ed385e9c3f4e1deb040d8786c14b61feb066d8322411123dcb1763820fc135e26f304b18c01a438f32790538833225d8f35470b444db1e3ffe0cbf0b448244c3ffe0ab304598594c3b4e17a70fd3877ac10361e1b052d87fac19b60c8904448f72c2bbe268704b1832bc6a8f202b10c04951e3fda1e130fff8821c3fda1e130f598295c74f63d069d23c7ffc117e1eb30edf4891e3fda081d0f098244c3ffe3c87042e87e4c117e2a87155d8ee1c4aaa1dbe9dc3c30042d120aa70ad3877ac3c3615eb05ad8356c191208891ee587f7c12c620bb0f5749a1e3fda3d070f094aa1e2e5a1f2d1c4d8597a790f2007120387fb43c261fff1a958b01c410f0a97065f822b42c5a0d2d0fcf8577c15be31071e83c5c74415608ab1379856cc610a0a929883c20043fda173d045e8c06c4cda0bd504ea832043fca0a2118244b01e2e5a1f2d125d4901e3ffe0c3f0f96834fa600f3f6b05494801e2d1209130fff8e7ec195a0aad06c7830fc3bda0ac7040d87a9c41d60d3e9cfdc3004103a1e1310dd859a412d208e705c0889ec101e26f305498794c61f6088904ad8286c3c763228987dc5a243fda09131d3d85c74676608ab0bc6856cc3f5616c30bc18c8a418761deb0fcd8769c2cce16090b29830a414520b329d3dc7fb42e7a327b965c85b0a44f71e1304898201453761ff10f47882ac14c60a930f2988eec110a0d250b298769c3bd6226491ddc7eec18f61deb040d8296c70b60c8894ddc22246e120a8490ddc7ffc51360cbf0ff68784c5e762abb8b8e822ac2b661fab0f618fb742d8524bb9c4d8797a717709130b498bf22617732e105f6482ee2be20bf112e54bcee18021689040e8784c12261e3d1c4d8e56c2cc6096305498797c107e1e5316ed877c42fe238db1279832242ca60a5b0b2d8796c3eda1deb0bf58206c2bd60b5b04e38246c158e09410664829743bda09e9064a8772410412ddb86008207412260889052d8256c3bd60a1b0af587e1c138e1da70f1d829742ca615fd1a4d82e6449b709e904a04e36e180216890489877c42fe22f9b1279825042ca615eb0ff587db43bd6081b046387d6c7535395b8f098e26c3cbe09af13cd8322411121ff10af8820fc14c60a930f298e16c10362f9b10c04e16e12261f5b057d85e9c5536165297cdc30045d36168893cdc3004103a0a5b04ad877ac143615eb04e3878ec14ba15fd05cc8366413d22600974dc2f0418e22ed115424ea6e5ed21dec954dc5a242be2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadf0497877343f3e0cfd05098318c2dc60caf0b4294e84bc82095aa9d0c222419e25601061087c6477fe0a1b0fbd85bec11ca17c5045282f6446bd69a18600820743ffe54a1265082974138e15c705e3877ac2fd61e1b052d8329c2c360c890444825042ce20bf1056f85f8c3b9a0a130efe87e7a99431f2315bf8204aa9430c01040e87ffc154e16a704d38d7bc3bd617eb050d8baac795609c706338581c1912088904a082974616216710ad087c8c15be1ed30ee687b74146a1f9eae90c3004103a09130fff85a4c98420aa70f538269c2b4e1deb040d8286c3c3615eb04e382bec3c760d5b04a0823941912088904d0856842c6609330b3882b7c3b9a1f9f10b7829743dfa0d98a610dc7041802081d048987ffc8b820c890444829c42ce20adf0ee687e7ca7821efd05098584c2c660ce3041e82394ac020afb0ad08206c140e0a34a9e0c207412260a5d04e3877ac11f60b2704728218c2c660812a2e0c244c3cb62eab040d858cc40a171c1840e87ffc3e3a1f631f738284c11ca0cfd0fcf8773415be167106448296c44c62faea560c5a24139220aea960de304e182734136608c0c4d1816cc18b8b877343e2d74c191f487fb2a9830c0104a08f1cc457d78c18f6f877342fbd68c18ae787734139d70c18b37877343cdd60c1860085d0c2bea08870543877ac143615eb06a385b1c128235550ef65ad062bd639e705f55cd063bbe1dcd0b6f58d0612261653368085e9cf202081b10c05d50617de0c1f0ee68287a8a830c37049b87734166d694195179a904677d71418638832241ab61e1b0ad39b902bc830a1b1dff5b90618e20c89052d8256c3bd60a1b04e3878ec5a5d6a4186009da0415020c7106448296c2cb61e5b06ad877ac2fd6081b0f0d8226c1a8e09c70ed382b6c18ce1e9b057d8321c158e15a704728a9dc8b021689048985a4c74fe1f630b928f06c46161dc90536976042fa20b30aec0c5d0c2be96d81840082a242c220d1118178345a8b03081d04898594c2cda17c91b4490604bd020a5ca0c0c7c8c4ac21ed2af40ce2ec15c6230b11645da06122628ff394085a4c74fe1f631c9b829c4415d728196ff93204b4016281845187a8cda017c818fc5829cc2c556c8191ec8292a990309132440886043fe2081b0ba382b1c2f4e3fc8a440de404da02166d3780582067622081ca040c25043bda32e10af55bc06d60217f1167082bf477fe1ded050d87d1c2dd96b01860082504e60315eb0b0d877ac3c360c3b05538e2fada0309131d378594c2ce21da714fe83222f203091305388322414b6165b0ef585fac13761da70bdd859e42ca60ca305fc558061802094112b885822f40315b30be5568061802091304448296c3cb60d5b0ef58206c3c3615eb0b4387e1c1a8e1da705638569c128216530b36877b42dda0ae31bff8204c114617f49bffc2b8c2eaa1ecc9dffc300418361e3b04a082c641b312dff840e82974775e09c70ae38771c178e166d0ef585fac10361e1b052d8231c168e1f5b0b0d83224632e08889c7fcb744151528ff840e87c7474fe3baf0f91859b456fe205704094adfe6bde25610f698a72410ce0c670533877ac2fd6081b05ad8229c2cb629271ef78322274ff1689048985a4c4cae163305198239415f61efb040d8786c3cb61ec70644827243bd927bf840d8eefe2c761dc7128f4cefe3ffe0b3f0f9f82a5c116e0b8f06b78247c749232bf1f5fc23945d7f08fb057d877ac103609c71a8f4cafe2f8a28be915fc57ac2c361deb0f0d830ec717f0bc716974a2fe18021689065287ffc415e0c710538827242ce2092f056f8f57c138e15c70ee382f1c3bd617eb040d8786c14b60b27055382dec194e1f5b0b0d8222412820cf11ee58308417e215df065785a143eea081d04898977c3e3a3ddf0b198a98a7bbf3a6f0bf187c8c65dd25df84898ab7c18c616330bf18e9bc114a1e3d0f2982f647e3d2adf8f098244c3ffe081305098218c2d261e53045282f643e321dfd0fcf8c9ec69720a930f3187e0c46bf3029118f4f57e12261f7518b785a4c3ca6321f0f1e8ee7c5cbd3e5f94dd822925cbf25c106008284c154e09a70ad3877ac14361e1b0af587e6c16b61e3b06ad8250411120bf11ee58ba5c1b313b9f8600832943ffe0c630b7182b8c195e16851d4f825042bd60beb0ef585fac14b6085b11fb4ea7e1842351f040d85dec114a0bd91f8f8222412b60d5b050d8786c465d3f1f86788784c723e231f0fd9831ac3ed633f8918fc302c2f162f8c968fc847c3c25351f8b1d8947e3d4e2d2e9c8fc784c5c3e3c59108fc5ecc5cda361c970fc200478320c8105b488a647141321f840e829743e4632ef1af7895843da629c904338319c14ce1deb0bf58206c16b608a70b2d886047bdf08891ee585f8a6bdf0c0105538569c3bd61e1b0af58229c1ab60941044485fc417e217e29977c3004103a1fff17318baac79560813040d82224128209a7053385fc42b420a1b185887b4c2bbe1607058187b74146a1ec31f9c87e7a62df306f1d37485be19fa0a130b3e82a9c3bd61fc69d37c2074122616531dd78769c2f4e1f1d0ef58206c164e34389837c7ffc2e4a3faf90d082f3a5f5f0d5b13178786c2b4d3baf86008244c2ca61da705d385e9c3bd617eb040d8296c194e1feb10c08b98c11123e930bf14eabe1802230b0509897cc111209a704a085684143616070b1a4c2be143616069057c32247e5f0a5b04ad8356c3bd60a1b0f0d8271c465f1e3b0ad38b4be103a25c1173e8284c1b320c7d052e484be3b820d949f17c7c8c3dfa16129b17c21f41469262f8489858cc64d52a2f9f67832243cb6081b057d8bf3c11c9242f8b4187b0c58120b589817c5a0c3d8629cf0b5a4bf3e169e27ce9be7cd1743d8527cf8fff87edc2bde15bf065f8295c133e2a7706ba8e92453ad29cf93b8821aa639f1f1504a04873e3cda0b8c9f67c5a243ffe17b10638829c413921671065f87edc2bde15bf0f5f82d3c14ae099f05978277c3eea0ca504dc8d53a769f1e9b065d82bec1662) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd352564832fab5931e2b1096824aa95930c01040e85d0c46161f63052e895843dfa1613041e830f418ea0821051a878d412821df50f5082cc2a193081d0fff92d245a0a0cbf04718284c5d561ebd0ede85ce4d6920bceada4cecd418016b4985ec9df8296930ca50fff87fd4d0920b3f0f9f835bc2bbe1f9f04dc82bd4103a1fff372487734197e0adf04c682a8c14ba1f63050982bb475a16e498fff832fc103a0d35057685e54c492098d05518297475a21f63050958926103a1fff21c482b7c3ec63015052e8357c4ac20c75041e857742c25684986528244c7d6e1ded06ba828ccfb1243893544826e4133e15ef0adf82d3c3f6e24baadc4c20043fda17a90fd4821a43f1e25f8a1c4ca65410397d8996979df42bb13176f189487d3c3f5e08d1182459626d2826ae134f89a344a5126a890b38821b419122759052d8596c3bd617eb0b4382b6c2bf60b870b9387fd46fa96a89841f8797c3b9a09dea944c7edc14ae0ca50af7856fc169e099f0fba826e42d127f0904e48322414b61e5b0ef58206c3b4e0afb28845fc261226450930848239411f60afb0f7d877ac10361e1b0fcd82d6c15760d470f2d87b1c524e08890ef6858242dda1e331efc8a35a8a1309130ed38a15c3bd608fb04638d62aa21308e53084c30042d124bf106448222418e209c90fdb87afcefe256010ad08295c103a09af041f9c02412260cdf2a048794c2ca61725146b550263c26350f0f318258c565958098b1a830d42bba0d94b804c5bd45122081b05038771c2c6a0c350aee8c822efe3091310c083494103616530ba382b1c71754bf184898296c3cb62a770ef58206c2dea0d4705638e2ec2ca63c1b0b9287ab4db022a30b4f8c7ffc2f1a5e612be893ac42fe21ff139b891dc411ca17c5065f8244cdee20c7106448596c3cb617eb040d82b6c170e0ac73078913c42cda086d0b29858cceae144f1860085f243bda1dc10fa6835343d1a7570b078c244c87625eb10b198594adee309133d089f7442ca6166d35e851dc615f66a11040d831c43cb60c88b9b8c221c190e1deb040d857ac16b61e5b1ee583222eae33e050b7a991c4122617430b299f7442cda0c7106448296c2cb61e5b04ad877ac2fd6081b050d826ec15b616270b938319c158e16070b3c85f243bda1f911e4485d34dd220b830fd187b4ac8e309130b4985c94f4220c7106448296c3cb6095b0ef58206c143617db0b4387e1c78361e3b1d64825543faa171906cc52ec63c260a9315b88eb12c7632df1066750ec6194a75b10b92828bc3d722730bad8c244c3ffe16533ee8831c41912165b0f2d85fac10360adb0643832fcbd632a770b368df229d6309130ba18222414b6165b0f2d8256c3bd617eb040d8286c11360d3b055d826ec1af616870fc38229c15b60b87063382bec190e0ac70f1d8581c11ca17c534688a9dc1aea623129988594cfba2166d063885f2410a20d912698857d2a66309130b49834cc783616cd043685fd29a630c01040e8244c2ca67dd10b3682a0418e215d10be4877043f2215c10fcc948c43d9a6e91051a85fd414ba0b8d0ede87af43b461f39053c8f97aa4631fd505cc588c612260c630b198594c3ca6166d0ef6835b4103a15ef0f5f856fca7a20ca5040e87c7417c61e25051787ae43c862a0f0f095df462ce237d4abe8c769c49e61deb0bf896f4614b60888b5e8c30042fe21f4d204054f4614ba09bd063e83662fba30c01048987ffca4a20889052d8596c3cb6095b0ef585fac10360a1b0af5834ec157609bb06bd8241c3c4e1da7056d8776c2f7615fb0f8382e1c18ce1e9b0643878ec1282165334689834419aa0d5532b0820343f9a092b0fd992342d1a31fff065f523463f6e15ef052b880a2c1a30c01040e85d0c2cda2a7729a885f242ce265610baa87a8414ba0b311858918442be95351860085a24103a17430b649a9443f326e5132b085d543d421da1052e8250c3e7208a514dd829e42b461ed30fee87fe2dca37a51101a8768c171a1ed305da82652f4a330b104d182e32d4a31743062885e442be95251860085a2412261fff0bf887fc4128224f30af582fac3fd63cb30b29877ac2fd6081b0f2985a6c14b615db061d827ec100e170704638289c164e086705bd8341c191208a50538827242d926d91065f576463c323f80b6c8c77b451220d6d0ba6835d4c52216f523485664610021fed0f0985b943dca15af058f8327c50ca0a74b748c207461620a3504ee87b7470c94691b5488c2c4b52315fd051a5aa46103a0a5d06ca85bf4146962918f5f857bc2b7e099f065282d3c1372081d2188829743f463865058187b0c3f56086b0ad982ecca22209ab3b88897445fa977118ba19830417063b4f0f2f82cbc19be09df06b48348c102a16dca188c5974616246112a88983041a720b30aa88c2074a22215b30fd587b0c16063865061e82a62a2231fed0f09822ac16d61eeb0b8e82a4c3f0608331379826ba8c231e8315145e8461226163329085a846180208fb17c082beaa4230c0104899f78411120a5b0f2d877ac103615eb0b4387e1c15f60ac704a0823942e4a0d330b66827342fea0d553bf0821b43bd977e1865287ffc167e1f3f054b822dc171e0d6f048f82f3c3f3e1eb918185f786180216890fff85fc4128215eb1e59877ac83c20a5b046385d34191209c90ef6832fa83c30c010489995843bd60a5b047d8222411ca17f1069999d8412816ae186008207412261fff352082a5c116e0b8f06b79c50495826a612f3090d84a6c2169304718284c102609dd052e8fb9c2b7a08e5069999d84128217f11afe59d8617d60c1b1e5985fac1436084704c38cb22a6c3634128b08c9aa86c30c0105538569c3bd61e1b0af58356c570165618600857ac2d0e1f8704a085fd42fe21ecca8b0c207415c635ef265082972bcc309c70ee382f1c3bd6081b0f0d8296c3eb6161b1bb55a9863ffe15df2e9098d04d3421e3d38308269c2b4e0a1b0f0d8356c19121671056f877343f3e0cfd1dff5c186194a1fff304098a041946) (ReplayFast.packedGroup 6 0x16bd0b8e5b8161802081d0fcc95e6412a20bc5059c822e4191215c10fde8296c2cb61deb0bf5826ec138e17bb0b3c82974174617f8a202cb7d44e6178058b448d1e42d120cc905ad85d6c19b61deb0bf58786c118e0b470fd391fe49db22730a3fcc32943d724ed905175afe618021689048997984afa23cb33a7c8296c3cb61deb040d82d6c3db61f870b338321c158e36510664877c411da24790ef6824a43f5a1653357c8b0342da21e3104a0825c4c5f16af9840e8278c166617bd04e658be6103a0a5d0f4a89ab2b9f31ec30b618320c781d74f9926083002a9f366990472593e66fee1ec510eb5e3e63bd64778ac7cc7bd46ca22fad1f448e744463560f9840e8ff447daa0a99052e85c643dba09dd0b928d1c28ef3168905ad87b6ce6f20cc8a5bcc82a42d9d73798600820743be208ed04448805c14b61deb05fd85a1c3f0e08a70bfa82b3410fa51790f5087d52a2f309291b3098fa282f31fb7393c5f9e62d1209f511798fa245f5a081b0ff58796c53f23ee50b4d890e45ca172798adf906e46ca2081b0ff585e6c18b61e5b0efd87fec140e0c890444921e4cf716879867a8337a90f30c010b44825c46caa094106648568416b60c350ef58223448c967b9860085a24fb7255b904a0823c413e20cc9116882be455097db9aadc83004103a09410ad096022ab730c01054085f0455b20c35046a877c43fe23dcb16928ad6283730c010b44835d42dea09f5234c83224111242b90ef885fc419921f5b040d87fac5f360940a15cd8164edb26c39319c89c54967222c5225c592e6712e1688a25cc30042d1209132b1c830a413e230d710eb8239419a608fb067d877ac2fd615eb0b8d82e6c1282209505e087762967316890af8878946ce16339863282b14180216892f1c958e4145209f13e1c877ac2bd60b5b04a082f04550a081b057d8791c158e390aaf1cc5a242be20a191bc283322ac730c010b448332416b6175b0ef585fac1b36085b047882a042c117c3985238231cebd16c398600825c48fb209f132cc82504111a15eb05f58586c3bd617eb0f0d830ec100e17fb05e382074bb220a5d046a96a428fb30c010b448332416b6175b0fad8236c19b61deb0bf58206c14361e1b061d823ec118e085b0b5d82d1c3fd621810b9d87e9c12822e97055093b64526208e4a76cd5364122576d98b448244c89b2579932f48332416b6175b066d877ac2fd61e1b047d8231c168e1fa70472953662e4a669919dc513662d12081d048985d0c92b20a290614820a4dab25f990ef68231c198e1deb0bf5857ac1a760abb0f13859ec64f21f99059c82f1411721fbd0b498250adab3081d048985d0c11ca30d7047d85a4c3bd60d3b127252566180216890ba18332416b6175b046d877ac2fd60a1b061d823ec148e08c7064d8216c2d760b7b05a38249c2e761f992c2c823943c4a17250b0482a847bee5d9104a15616612260c65237496d2444921decb02ccf0c4133e0b4f3b4c57e66c33246e9193c8c204148d57998489835c4a732365532cc8206c2da61e7b05e254e662d120cc905ad85d6c3bd617eb053d8231c168e5998b2ccc5a241452227d1b2a5666612260d7105e285a4c3f5a39c8b0ccc244c2da646e905e28251c3c36097abb4cc57bc14ae2a30b34ccf92c122546998b448296c2cb61e5b04ad877ac2fd6081b050d857ac11360b5b0f6d834ec157609bb05fd85a1c3f0e09c70f138229c3b4e1667048d85c6c117617bb0b3d82e1c2c8e17c70b9382bec158e1e3b0b0383324fa320b4f052b90fa2fa330c01040e8244c3be208ed0ef695fa4cbd21fad123c8594c7d667c19119c8250412e208953d0c829744d5a2c310f289a86413ba0b98bd0cceb4412aa0a34b50cc207414ba26ad0af482b642bfa163cbe0cc3004103a08590ee882a0469360d550b288278c2bc60acd052e859e42e1a1f0d0586828d43bba1edd0bfc9dfa613b20bc4abf4c244c2fea20172374825b4159a08e50b4982554c7d3092505f150fa63fea3a492af4577a6164a39f504729d7a68dd21decaaf4c267cf3d165e9986b87eb443ad79e984899e3a418ca15ef2b7485b4c3dda46e9377488ce451ad6ee986008250412e27ae8ab74c77b473ea28d6a374c882c12257ae9844a8363485d217a3056285be43ca20820a174c20743e3a09dd046a828d299d31e13054982dac53ba278ca274c7a44485d78e9847282c942bde28d6a474c5a24194a0c49056482194aa517f698b4487b24179215c934b45dda6103a1edd0fee82e628ed31fed0f0987ffc2b860bc30be1834bc3dbe78c106bc87a2c13161fb3053985cac1056160d0f0687f941759696986448596c3cb617eb040d82b6c158e2d050be45b9a6156e0ad719d28cb14638166698b7a961a4138e15c70ee382f1c3bd617eb040d8786c14b608fb05238231c168e1f5b0b0d8322473960888ac34d86a414b6165b0f2d8256c1ab6230b0ef585fac10360a1b0f0d8351c3b4e0adb0afd82bec158e16070ad3976a411ca57290638996a2bb531689048982f243b8a2b890ef6596a62d12091304e487b243bda3c1b051994584717561a98b4482074191208890638827242ce21ec9147f8297419fa7ca90ef5827ec100e0aa706ca8d8bc14257ca986008244c2bd60b5b06a38f72c128209a10ad0982a43bda16ed0f19828cc42dd60a9866382b1c2fd6081b0afd8281c1b2a0a34ab94c3004103a09130632858cc2ca63e2f052e9820410fa0cfd045187d4c146a212f0be45d4a619461652aa94c5a24194a091332c4831943d920bc90b62877142b922c0f06448296c2cb61e5b04ad8356c3bd617eb040d8286c3c3615eb044d82aec120e168706a38271c3b4e1667048d82b6c2bf61f0705c385c9c3d360c870563878ec2c0e15a70b299432413721f75048987ffce7926dc906b7857bc3bda0a3311855cf2612261fff0f9f877b41466230b0adf5b726122666c91f5b877b42dea09f506b6828cc3c665b49118598ec4fd925b8915185fb2610020a89068885b9c1a2e1683106059b263ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d70f21823442d061e9110948330c2c620c6b136e87d82f36b0ca5043289ccad36b1fed060e859743e321f75334a8c884bf2a5235061b85bd42c6e2ee90f8187b0c3f56086b0635856cc17661fb30ff98362c2d161fcb06b9944d46ec61e090fb08cae4a16a48e93952877f4be6950b585dc8235c11a21e910b1857cd6194a48e91f978322411127535056b934d4126e49e504b88318ca9820bf10b6b88d4c2c0a1fc5060c534d61a461e0cba9ac3004c9722a690ef595304187609a106cc524d63c8608d10f1c544d6194a1fed056e82374122a09370fdb877f44ec632b905bc82b5c1ae21ea306448eff42c255235865287fb412261fff066a947542b4a59d50bf28285415ba175d046e82054126e1ec30b1b87eac10d617ad0ad982ecc16d6168b059585bac2ef21dad0ba98f74415ae31c10f2b835c413a60c89052d8596c3bd617eb0ed382e1c2ca61da305c6567563f6e71d50f0490752e3ab4ed50f2b54756fdaa1e5720eac2d84a0297ed58f04929543f6e4ed5b66a82cd43e061ec3063587f443f661e4b04ea85d0c2f2a15f5059b8321ce6e237acb66ac58dcbeaa0937246a821ac17661fcb15388588c3c1948d58ff68784c5d8216c30f618290c8bc95f55840e85eb4baaa081b0ff58796c3b8e1ea71f888d954e9f20a5d12e08228c14261f63122b575562d121f5b0563877b41ada495517608aac46bca7a55046b525562d121fab0635856cc3f660d4b0f658792c126a3cc104ea8235c2f2a7a5585dc82cdc91d23c08a52ac7fb42fca0a15056e85d7411ba0815049b87b0c2c6e1fb70bd6821ac1766168b05bc82b5c3d460d71064482e3479c2165aafcac5a242f4263e5063587ecc19e61e4b3ff28795c18223485061b857ac3fd617d505ea877ac103617e5050a8205414b60d87046387d6c126e16370bd6877b42f2a0b370476833242ce24e958f46835342e115695859a857d2cd2b0ca5040e91854d62a081b0f2d8771c3d4e5915052e830dca12a09a50fd28f9243f6e176b12e08284c17660c630b7182e2c400550959ee88220c3cae1ec3043582ecc3f961fb71f889639414460937050a87832d62b1f5b056385e9ce1ca289105f6824dc3d5a4be50b1b87c0c122a0a0d0be58cd243f9559158600820743fd6163b05038771c14ba2ad90b7e858d416aa0a7d04a087f0413314615860085e84842a0c370bf087b84128232e90fdb50856a02a34850ff58dbc410361f5b0bd39c3945122093725f2828542c6e62651078540563cae7fe519109bf92ffcb0ca50bd283422dfcb08f3067982bcc2b661fb30439822ac18d6094b1be752f962d124a65048954f9618226764b1f2c5b0c3d862ec10f81858dc2dea0c37132e99796148631c0a2f2c2d7415261e0d3d0082daa93cb0c010b4488c2c79e625f32d725fb963fda0a8b0fd589aa416f176e59e55830042d122e63175596b9610360889064487d6c2ce209712172c332413e20940ae72c7fb4157a0cbd18015d39616aa0940aa72d1594191208890b38921e2b1cb0c890b388935291cb5ba50b095c3962d1209130fad82b1c2f4e289105f687eb410da5264abb2d1594cecb1689102c8e664a2ca0c8904448206c3eb60ac7144882fb413920a2906645359612aa0d55052e8325412814565b4b283002f2cb0bed05368f022d2cb16e105f082502e2cb081b28b2c771c3d4e5fa4a0b2c2974fccb168904898271c3b8e1deb040d8231c3eb617a7144882fb494cb0a6d06369499671220cc8b132cf9243f6e0b6b0fc2856cc2f960a0d0f0687ab414463990bc32c2614bf495865add2858d2d0cb0a8305ac5219614e6082ab832c258c2e39506586008cba480cb0ce10af082502bf4b081d2dd28f3cc2c2616350f1a821f4107a0a5cadd2c99a410396ba5840e8244c2dc60ce331d2c29743e461652bed2c3294bb4b0ca9057b5b69649b60a5ca6d2c5a2452aa3651040d87fac3cb60c89044489354c54a3bb73f528c9e44f297ea58b448244c19920b5b0bad877ac2fd608c705a382fb43e9a0a330b765ca9682f21f753e5258a9611ca243910125f29618021689065287edc2bde15bf0f5f82d3c14ae099f0f2f97714bcc257d135fc8277cc78a0cc905ad85d6c3eb608db0ef585fac10360a1b0b4d8296c18760a7b047d85c1c110e08c7043387f6c3fd60b070644822243fe217f104a0835043ce209c10be082f04e84a0c6504dc8244c4e6217250b2996894c1f20cdead12c20743fca16830f488fb5448622459052e87ab4eed209dd0f695d09611ca3a49062c820041226174305e28794c2da60ad30ef685fb454520d6d066f857d42d060b31168f835441902085519108f03c1186274104ba58f163be208893c7c8296abb8b0ca5041f99714d51209b9125d59716194a0865060085a24f00a5b45066482d6c2eb61f5b046d8336c3bd617eb040d8286c3c36169b052d830ec11f6088704638216c2d761feb0b9d87e9c191208890472825c443020941174b82a84ce8a273104898f7e416721f99046c85714166216531a86878cc17d96745865287ae452620a2eada2c32943f923655040d87c6c3d3609db059d87aec3cf60afb064382b1c1a4e1e671b2882394168a09b9040082a24194a1fed2202963e419be17953f82828bc76c22ab10f21821243f56086b0ad982ecc115615ab05b58342c199616eb2d4285a0c1322175906b49ce14135e1fc52bc287ab43d6a16c1056e88fc452d23fcb0ff485af2af0b64f91bfb877b4165e1e5306b687da4a22173858489857c411120a5b0b2d877ac2fd615eb04dd87eec114e091b28c2993e46fee0a790b498a8e2a30b0c010f5687eb43dda1eb505e2824a42fca0d710b68878c410420940ad42c7fb42e863c250ae282b1413a60ced1bfb82cbc99d21ead064185d4c3c46171d0f1e8350c16660c630b5e82064135e23011cd25fc1618021fed040e8e7d43da21ded119c824a416621fad0af8826bcdc0a0b91046c82504167208b90b0d85fa42f061fbd0f0d85b0c178e1fab052e856cc2cba08ab0ad582dac7f96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x940a0cec24b4f6597e9d8b448244c128a0d4504725da7615d20ac51eb359a76180216890444832247216692ca54ec7eb411460b8ca94ec771c4b82622ca14ed04b4e60246cd3b0e5b2762d121f5b059d87aec15f61e470ba382b1c1a4e6f1d204e9427619920b251cfa502762d120c4904e2953e2de3b09133ce6877b42d2617253c16825b2f63b0a890b448784c12260acd0f66823b43eda0c6306648594c15921e53042482a4c14862196bc8ec7fac4a92421cb48ec321c923b15f538725c4763f562848a88ec32943b7273ed1130978766442541cb70ec9274cfd94e1d8ff285f52ec3b2ebf040d8791c158e7a1d860085a24690a57ed247482224721642e4a10ec57ac2c361deb0f0d82a9c178e75ecaa0ece2842de609f30ad987ecc14961fab05558df3aa03b0aa705e3903b2803b1689048985eb48c596fed840085f544ada0bd4abf6c7cb47e5d67ed840087fb42faa0bd5040a83054edd973ed954e8320c3c2617b33a608d8743f661f83166e5d7b63c5a25c13c96597b6bc5a0a12a2f6c7fb43c260a4b0f25899b42b661fb3045582dac18d61ec30f818320c725976ed842a99bb2addb48e9395259bb63f2a2a40a376c56b419697aed9bfb83322b5db08010544832943ffe0b010b80828442c221e11048887e2412ce08e705f38305c112e0a9704cb87e5c1402090104dc9fdb281db25c132965fdb6194a1f1906949d2b410ca656d29b68f744f6db0b670f968295ad6db0b5906ac85d1419d1536dbad683354bada1785052b575b67ba20b672396923a4c2da7ca4b2b6c2ee42dce4f2d10329dd342b664bb10fd588b02c2db0c010b44832941226730123668bafc825a3f2f24748206c19120889066498d3416760cbb0f5d879ec3c8e0ac70bd38d944fe9a0c2904f8828a42bce09e70472825043bda16850b6982f1472160bc104e08594c5a361db504ec830cc18c6085929d687a947c7153ad86c582e2c2b660bb30fd5832ac2ed63ad4bad6c785cc95a5ead0f5985e147ba20b670fb0963341ae60d1720d6c7ecc18d65cf8af56d1cb47ba20b670fb082e1412e60d733796856cc3f660bb9045582dac18d621610b735f2b6103a59150afe828f43c6974ad8bd0982b4c95b201105b987dcc2b660a73045582dac14d63ad4b056cf92416d615b305b988042de5b6b2d05b353cb6194a0cc5343282a0c4609472d8f598295af65b5f4d064456cb63f0a6764b596d23a482f14b2d8ad982dac7c91532da8328e664e2ca3a80be96d2f9417d95d2d8f5185eb41ae23311054a893c2ca5b0a1324968584af25b0a132f168584ad25b16712172524b6103a0913047182b8cc749412d8ff58d214777d5e2d840e8244c154608a32b16c29743ec61652a316c77b411da1f6d06648594c5a0a08a312e8588b6103a1dc70f538284c2c260ae31ae05d0b64ed222252216590b65ce21ec2a216c9efc4701782d84e282392b05b5b4904e287e62905b0913175f823943b8a16530ed396b342f4d6fcd8b1d903329f9b1fb10f065df362d060ac2abe6c58643c326da4a3e6cdc1412257bcd92f28fa22b79b16890ba187d6c3d760d2706648250c164a1738aee6c2a9c2b4e1deb0f0d857ac16b60d5b1bb55e736ac9a0b251e125a73614361e3aa4e6c28a42dd971cd8b799f5342b661f0310425fb3612261f5b066d8206c3c363f110fd39d4a28d9b0b5b0fad96b363bd6081b286652b3610020a890ff685b943dca0bd7052185b0c3f5615b30b7987b2c10920b6d053a563362dea6764b466ceb045ae26b4cb866dfd34191150cd861d82a9c819b1dc716975fd36438e1688afa6c5a246caa167106645dd3675822d71103259d36e1ca081b0f2d87a9cb1c96b4d840087fb43f5208691ee258d367e5e550d04445f5363fda16f304f9856cc3f661fab05558c7528a9b1f830b8e5e536194a08250b025a53610361feb1a425c5362d121fad0ef6823b4199216713fb49e9429c9b1e5b050395392ac9b1689048987d6c158e17a706648c2243bd9724d852d8596c3bd617eb0b4382e1c3fea0d8ca626c5a24761228910476859b41991784d8ff6830742cba0ca51d2482194fe1a166505dc8235c11061ec30fd5821ac2b660bb306c5825ac16d6168b0b759023415ae1fb706529a6342dae1fc50b0299a3418c60cc51ffe9ca346381698d8b448fc0410361f5b1a248207414b60d5b0ef58786c138e15a7191159a362dae160506318fff4126e5c8d3946c274c3cc6488d3c808805c166d5c8d8f0982a4c1ac616230bc685d4c8a8209ad29f285bd42c6d488d84e98798cf2022097059b50236da1a0ca4bf86c329491d272a51f978322411125e0d0ad98582c11560b6b288682b5cf21a2161043582ecc2d166d0d8ba2934363fda4c0d04bc554362d1215f117688b88af21b179906528220c3ed217451a04544361ae27535104b877f48a815e0d8ff687ffc2f960d2b0fd58bb043d861f030fae82d742eba0bad3f728243415ae0d71049b57036194a09b93a065303619ba0d78ba06cdd8c3c121f191a199a6d43f6e7bb52006961d47c925fb5139950036194a1fed31fa87e944e660bb9046b8a1a42e3a39a10f1e929d42d861fab0ad9919d2c7eb1fed337a87f94126e59f505dc8235c50d2171d1cd0878f494e959f5865289ccc7e5e17330f9982e947c920c8905b5835c42b666e690b3582c8acdeb1689065287fb4aeea273324748fcbc3e663e49044482dac2ed61f6b0ad982ecc3f66084b0be5834ac14560aab1b9e85c7414461f951a10833242be21df10b6b89df4166d5775865287fb4177208d7143485c7473421e3d233a856cc1516084b0be5834ac3f56166b1d608ae842d863de10bb587ccc134a0ba505d98dcf43e160b8b0515876ac2e465ce51592829641871467586a587b2c3f2a09351b6e529d62d061fe50661824dc3f5676e50ad98318c185615ab0fca85af4727a08190b6b561d63fda0b6b0fb5856cc3f660a4b05558d5b413a95fb58ff682ee411ae28690b8e8e6844cda2edcbddac30dca7ca16f50b1b9e6d41772) (ReplayFast.packedGroup 6 0xc810610825042bd62cd90ef5857c4b7a14ea38400858c411220c810ff48e6cc68223e0104508281418861ef106b150a8e47b20b72be51c3044be855ca3860082074fe4615e50ef28585c106e081f05bb856a4b77a081b050383044186940a3ad9187b0afe4747230ad48255c14ee1f770bb39908c44414723a8119a10ce6455b23a7a18f6c2d6471f39053282ae2e6470c010b448207412265443058b85a041b020a490f2492f0c2ecd4523956a8d872f2470ca504328e2842de609f30ef9856cc3f660a730fd582aac19d634691d6a5588e2d120913065682ab4192e1f3706c78787c2c7e093f04af823dc2dea1f8504f68231c80860ac6b211c2d6c3eb61deb040d8201c3fd61dc72ebe5408e180216890520859043b620bb105a4826dc2f6e1e3704ab85bd43f0a20590b8452f0e3f0a3999102c830443bfa7bfd044483224b7fa1635040d85d1c158e17a7144882fb418da2f890ba68594c154e16a704d399a6414661deb0bf58286c3f361fbb05fd82e6c3c761609046a823c414fa0999067c82212d9871dfd041a5330e3f0a2555055387a9c3bd6081b0af582b1c8aca17ed05368a552c187175305618257473415f438efe96ff4e4854f438ff685b0c3d861f83163451d0e3e2a2a690f1a8c2bc12b54b438ba89a50c3efe177f05bf835fc12fe17bf190a829441636171b0ef585fac2cb664b8b4a1c23fc18021fcf0bcc8c86410fe16ff057f833fc3dfe1fbf063f828642c32167904a0876ec14360c1ab921c5ee4522a29550b099da74e3060863040d87c9ae8871f852b9e5510ef0861f770fc294f92f0877e652dd29aa0ad087088f053b85bd43f0a0c11178c5010e3bd6081b0af591594f7f94f83860882ee47d7d5783a0968bafc8d9a57ed39808206c11120c890f2385d1c158e39cabec1c2a2415561fb304f9903f2eb071fff05c78247c19ee2529045687e7ad3075bfd24c1d7ff4e30716890fad82b1c2fda0bed05368332452aa0a290b098222410c6165b0bf585c9ad507677d31fe52a0e100241fd0ff654a0e2d1209130b49831b4939a1decb641c3004103a1e5b041d858ec3b8e1ea737e68b98c11120a5d0b0982ee4187a099904d09bc0e2e0a1718a781c5a24122634850ef0857ac3fd6161b3c8e877ac10361e1b06cd8296c118e0aa70bd382f1c2c260a130b29924b418da1ded35a083124145208f10b845840e169e41038fff9080c133e25290ba7826fc3bde0cbf0edf8337c2bee1e5f05c285bd41822640331fe5080e133e7c038fff894a4197e4c038afb85cb43cbd540386b29900e2eca2c010ed385e9cd0071deb040d8201ccd795003840e8244c154608a31ee457ff610361f270f539fdf2effb16890fad82b1cf2ca17ecbdfec281ca2c95bfd8bd682c542fda1e351e2482b1ac7fb16f53f3296ef48efa081b05039d5f2ebfb09130b098284c11462b88bcfec5a2412261f6d04768594c199208a31c32507f615ca16e50f728780492f94efd840e8244c99fa1613050982a8c11460a5d1de48271c2b8e1deb0bf58231c194e2e550ef6533f6103a0aa70b53877ac2fd6168704e382e1c3fea0a5d0551983f6152a168ca07ecdf0410917f7d84318584abefb17ad058a85a329efb09130559822cc2ca5677daf3e91df63fd636f1040d87d6c2f4e4be5144854df6162a25d91e3150df63d0a2926bebec3614e1995d7d840e979f45fee757d8600820743c6a16350b8a87c54d2fb74e5052e525f6dcfa38a10f7982ecc13960bb929de579f6a17a0c00b73ed41f47ba20d77353e8267accfb45650b7a87fac10365bbcb53ec329410ca08a91c5085bcc3be615b305398292c3f560ceb0eea82fbcae7a16f53f9e87fbad0fb7abd0ff7521f62d121f5b3d76541f63cfa7abd0ff79def47ba20d77364098ef2ef7b0c010b7a96ef410361feb285e56ef63eb60ac70bd39f4b4512153bdb99e8333ac77b0bef0aea8267c690a412d0af58586cf23a081b0ef58786cea8217a7055382f1cca5951bd84fa9ef34fcf141bd8f56877b2fd7b0913056385e9c67714ebd840d9daf6140e66bcab5ed0194180166bdbe568aa128d7b1f63052e5eaf6194a1f192c5e8232c159616cb0ad987ecc14e6160b0f6585fcc1616733d0bcc85a0c3d226b6cac5ec5a0c3d220ab4a45ec5a448dd970bd86b696642a17b1ee10bf082502817b791d1a425fcf63c261ec325668f3729e7b47cd1b285dcf62b52573d997495d92ce7b08c70563877ac10360b5b259ec796c8339733d84688790c2ce9633d84fa94cb2867b15eb0ff58586c3bd6081b0f0d82a9c2f4e0bc72dd2897cc2c265e2d24969b272a27b1fff0607856bce6ba0d6eaf1ec2004194a1fed3e1e82b942dca15af0bea8292c2b660b6b1f24826e43c267f5d17045f0f610021fed0fff97d74175217a90fd4821a418d20ce70bab8303c141e090f04c782e3c109e1e4f33ee85ae464420bb9306e59f76194a1db9286e82d3c3d6632210bd28784c7ba20c770ad487cb4825a081b0fad82bec3c8e0ac70bd39e8742bd6161b3c8e877ac3c360c8f055382f1c3fca25c10bea8bdc4142616130525899b419060c6335d2856cc3fee0d8b05b5828142fa60a92a66ec2d6c3eb60cdb0ef58206c3c360aa70ee387e9cebd970dd8654831daa1bb0b85206e583765b8a1df6a06ecf74418ed7f5d9f11899b2bebb1fff39ae822dc1ade0ca504dc9b8728ebb2db10fd55ed76181a35d10b255ad7614b60cdb20ce5cd7615120ca50f099d574188a1e450edc8219489d1755d840082a24a23a0ab10b5887ac4136215b106b382d5c13ae17d70b9b85adc3b6e1601068087a24d4ba1e093d2ec32943b7241d4b52ec32943cae15a905c287f443b727b9d0bd08d2142bd61feb0ef58206c110e17a716009be747c921fb705b5908742b660937052593872df3b174322f685f543fca0937049692472f73b5c0d0f9687edad73b169b0f4d877ac10360b5b0f2d9ecb2fb3b0d8705c385e1c3bd617eb040d857ac16b6165b067d8331c933b1e47334e5c676180257cd040e586762c32))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cb906615ae2ebcfa76bca5c5c32947ba20b770edc8c884b31615f724c59a22cbcfa1777057a950728b177e6521859aa0ab31717a10afb9262edd16081b3dfe8eefc2eee0bb91818859dadd172891335987dd43d5a1f77288e85ddc73321dfd0f1a85f947191528b860087fac2c760a070ee39f2b41282430b3f7982662c91717690fbc5122e2d46788b8651958b2b1170bb905675a22e2c36271913b45c22e7ba20a76a845ce4642d31608b8bc2857da81171e350b1a9dc2c3f820a3d34be5dc2e18027b0b0f4c8768412817b0b840e90c2c3c6a16350f4c8325414fa0a5ca185cbfdc10397d0bb8728206c3fd64e4ca685c7bd4cd65750b8af587fac2c361deb040d8786c154e17a705e3897042c266ba505095f82e61d21ef2af05c5a24111248e923795d82e16320a5cab05c7faccc17163b0ee39102af417081d04898284c2c2608d335d28594c8d7a081d0f8e830f42e321698ba05d3df411c9540b8bba89274b015440b86cc9c6741731580b8ff682f543f2a31b0b805c7e142e11500b8b3885f22c0170c0104448a49cbfe709a10b8c5bfce3f72178504728a894cde567f385ea9bfb46ad97bf38fdb87cb43cad6bf38f21828e460921f0b14d88f92287e7475d06615f7ce166a52f2aef9c92c4136617b30639856cc3f660a730fd587dac3d56177522915c7ce3dd216a30bfc587ce3bfa178505095fbce3b421634af79c271c14b96ef385ba973e29de70b2d2c325dbceb74a757cab79debcc58c966f38bc28fafa8de70c2906645ebce3e0e5af3943085fb2d5e70a072eb952bcefcca25c13a1654bce11ea5e3cb179c7fac2c761dc7174a89704e33a0d98ba79c5dd410aa0bd4b279c5a2412260c2d1b92563ce15ea0cf505cf523ce18221766b879c5a2412261f5b056388884195a0aad04f653dce122608891d848296c3cb61f6d0ef58206c2ca60b5b262654dce1802081d0f1a935942c695d738bd685fb4118e1deb04e394df2cae73a492b3982d942eca1e6505dc9d4ccda661fcf04cb85adc109e1f6f0b8f85afc41515673bbd987dbc2d7e6a72bd39c26fc3bfa7072b539d91cc16ca17650f3282ee4ea666d330fe78265c2d6e084f0b8f882a2c8e777b30bfe8265c2d6e084f0b8f9158ae0e70c010ff5858ec140e0d990b1a878d43b4231cebbd9c5a2412267db3065682ab4a76675330af683594ad6553b38fb282594ad6609ecbed9d36cc12ca47331110536ce103a6d332259835942dfa15fd20b2566ce2b520b850444526ce3c1e0d8f05278353c111e0a7705fb99acc170a0bb912b255ace9d7a0ac6b359c5e9cce6546b3860082074100e16070f03877ac14361e1b0af58271c12b6093b04a08222413422ff706cc512cec7fa477d16008769c2f4e1deb040d8201c3b8e757cbf99c30d4100e0a070ef58206c3b4e6733960096ef28e670b5b340187d6ab66715f7069f8595c10ee174f04df877bc3b7e7633066f5b4ce8efa7a32a699c76841b3175338b448244c195a0aad06c7858fc127e095f0ef685bd4118e0ac70ef58206c2bd609c739195d8ce2b5216f523be82e14f46764032dde9f994103672338503975f2a4671ebf2119588ce597233a8a119c57dc1b3e1657043b856a4194a08a91c508eca413e61e7d0fd982aac1a7e4102a819c5a24194a1e13048987accac467f930422825141a8a0be70ff38775c3c1e0baf0bd7823bc19de1eef04f7829bc12ee16f50ad487e14f2460c110efe93e0cf7fa08cf040d82b1c2fda0bed0f56835b4d2a677530fa882d4410ca1ea504548e28410623b291d3085bcc3de609f30ef9835042b660bb30fd9829cc755e090b0fd5827ac15560ceb06319fd4c158608331ed85fd4e3fda39a10fec835745e497753b3a990a8c2c616753865287fb415223b29043287694714216f30ad98242c17561fab05759894c167a08fd06ae8220c12b217d905615a54e10020ca50ff6882a43b4a38a10618828c42de615b3048582eac3f560aeb312985884167a74e3047e85d0478016253865287fb43c261ef304f9877cc17661fb3053987c2c15560ceb1f008f92415260a8306629830a80a763630f615fe4e103a6b930fce8217418ae17b7046f827dc2dea15a926615ae4ee42616f50faf87fbc3eee1e37044782c5c103e175f05af8345c18de15a90fc283044194a42933c9195e0c17721ecf04688790cd2261631043287a94714216f30f79856cc17661fab0f8582b0c2cb21638a149d3d8c10020ca52bc182ee43d9e08d10f219dc4ce9c61e210b109424c3d4a4934a849c7c2c11160bb3053982d2c2b96093513595dc4e41520801065287fb4112217410f5287694714220290b7987bcc3f6615b305d982aac2f56090b0f858e8042eb20b3d33f15a44e3fda0b730bb987dcc5fa215b30fd9829cc1a961ecb05b585eac14d60935399e8f92415860d3d33f15c84e103a09130b3f85ffcb9460b9d0bce85ff42c06090306818265c172e09b70fb785c7c2d7e089d0b4e87a4c2ebe16f70ad487e1486c617a123f159f8e110608fca3f1c2004194a1fed27b1877f4b7fa498323a19138c3f9e08d110549eb8c184274e3044885d043d4a1da51c5085bcc3de609f30ad982ecc3f66090b0f8582aac2eb23a01044182cf42e397ae38600825042bd60beb0ff5877ac2fd6081b040385feceffa08d50b1a5d38e10020c81107487d8289c70c0105dc94e8c1282161906cc830ec3c761deb050d82d6c12b67d7ca7b1cf164136617b30639856cc3f660a730fd587dac3d563469229158d8eb6461e12a1b1d0a8c18220bbf0f3f9558c3bfa6982aab1c79e4ecc6456386528784c10ca38a10b79827cc3be615b30fd9829cc3f560aab06759028aecc71e7d23a19e48c10020c0106529f28c3d4a17a51c5087bcc13e615f305d987ecc10e61e73040587c2c17160d6b0bd98322c3c161f4b043c824d414fe0bff0eff857fc13fe55a30fe782ee4a746094106108320411224b430b1854e8e2bd62cd90ef58d1547db20c3b0b09827e4173155a384008300411a21631275182244155e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1da70bd387edc1aea1deb040d830ec3fd61dc70edc90c2c881628d6afddd776c3c256fbbb2b9831ba9f7750b51ee887d82af770b5f0b1b831bce7b57bbb846893b6ab7771fed04b9835cc2b661fb3045582dac18d616c30f618320c3e06454d18e0596ee1aca2c010ed385e9c3f4e1deb040d8786cd6b961bb86c582dacf29a31c0af5ddecec1aca2c010f5985e9c10361feb0fba856fc85756abba1858322488160d9916209802a8577080105449fcec2d621eb104d8856c42f120b570beb82adc2c020d010f44970347ba234850f2b5fcee194a1e132b9d8324c3b7256eaab9dc3294137215ef39ed5ecee194a1fd1335587824ead61f753d1d940ec16ae160f0627876e4c27617a12ced9e4ea8a77256538255e4eea276170f3fa5940cca46649b2a89ddf52c44c1613ba9ed9b8ecfe963221271d5b8eebc3a763aa71dd632ce635763b8b87940cca4660c1124d95e8ee18020ca5040e857943bca17d70ed787c7c3b72249d3ea59e0ec2fde53db321dc207c1822703abc1dc329444c276cb0b949f60ae07716f53f99540ee194a1fed0f0994c6c8fb61ffd04018324c156e1db92dc551f6e194a09b9236d95b6c93b673db991099d2aa7b70ca504328784c71425ddb8b79877cce39a15b3053987eac19d63e94bceddfe4cb66559db84329a76e59726ef2a4edc2a243c260c450f2287ebc2dea0c6f1910913a29db71e43051c5db6e2d060d58ab6dc30dc1822615aa36dc335410025e5b0bd08318412c2615b0640826cc3b6617b30639856cc17661fb3053982a2c3f561f0b05c587dac3d560b85054485a24194a1fed0f099456c188a0a450b228791488560bb92b769cc0491d23f2f236698d3419927d7d0644822242e5e162f0bd8833c43be21685268685814e0ca1e6ea8adcf92480a5615b854485e24170a49eaaf2dc200415121fed3ef99be6c2d621eb104d8856c42f121601068087a24170a69b5124e85f5417aa1f950b8e822ac155615b30fd98212c2f961fab0fb5834547c921ec30b618a48ccbc96f9b8544832943c265e1d05228791418de0b8504329f66c177215ef324d8d214db357d9b8fa78cec488556d9b8b44832941226412d24748fcbc8d9a081b31a683324b3660c892f059fd343d761747056385e9c2e5e0a2904f8877c4a506162f0ef6879bc53d616530b4285eb4bb120c6306198eaa47c722dd105255926e3fda15eb0ff58586cf23a1deb040d8786c2cde0aa70bd382f1c4b8216130509924b43cde3f39169c87b0c2d86084316345cc6ef23638a0a98dcf0c4ec360b85308d8d2143fd6081b382583044c3d5651b866f91df46909791b8b79827cc2b661fb3052582aaced95611bb4458d21282371fed0f0987ff410060c932d755d86e170a41eb230d5986e9bd60c88a30dd106c2ede521b059a9f92cb65a15eea90dc31bcfcca66b3040d8796c17b6163b0f53832249bd615eea20dd47ac9036085f2d9687afa903749eb33f582cd4bfd656ed05dc8a35abfd75765214e82ee496f177eba6d2831944f8967ebadf582e7cb65a5b32adf5df994cd66081b0f2d82f6c2c761ea706449a9cc3cbe4deb92e08584c14265b6b364185a8c3ec67ecd3ebe527ae100252eb0544547aeadd66aeab0f5c2ee44e6141eb8b44857ac59b236f10ef5828a4b7a156eb8ff68784c3ffa08032d75c2adcb7156aeb840082a24b9d652eb8b5887ac4136215b12855573ae8ed6511d10d0913ac853a0bb90f67513aefcca66b3040d8796c17b6163b0f5383224b6d67d7d05ad8336c3bd61e1b046387e9c41c9476bab7682ee47c615b6b860082074df9a17b912e09b20c14261f1d063e8266417820be8bab5c32943fda1e130ae185f0c112615b704a785a7c3b7217a5333582e142b7e4eab32d588984acd730290bd9599ae10020ca505c2986accb5608651c50822a42e5216f304f9856cc3f6615bf05b982a2c14961fab0bd985f5417aa1ec30bf293eac3ebe0c15045a8e98416421630a7d5c2004cf5674f3064059eae10020ac10b0a85b0416f21edf069787a8c1ae217ad266e9e474171a348505c38f364faf965ab852f8329410ca38a10b79856cc2b7e711d3fc9586ae1aea0cf5057a87d7c8b160a5ea755c35d415ea573d052f59aaed55652aaa355c32a43ced7aabb1fe85bd495556aab9ee89822a95577e652dd25caae2dea4db2a955c200415125c4b06ba9bb2c2f427f2b0b5887ac4136215b10bc482d5c2fae0ab70adb942ae2c020d010f4497032fe570a8906528784c12266dcb341583114148a16450f228583c3b5e0aef0f3b876e47e620b6104d9876cc18e61faf0ad982ecc14e616f5054587eac3e160b8b0f55831bcbb961fa50af7877f488560bb91ddf9cc04d296081b2815987cc2c2617a70b978318c14461605048485bc41af21e6f0b178238cea51442b8fa78c4a411a21638b415c32943b72678b2be5540ae17723bbf175f9a52c103661f3059d85e9c939557cb86529a72cfa96226104328e2842eee16f30b7a856cc3eee1fab2e7c5772e7cca1fecb6e5c32943fda1e130ffe8200c15ee1db921f98fcc2d3977d4b1f985272e14321e2514b28338c2dc61f99241696f32dd970ca504dc95b2aed9767f30ff655b2e10020a892a6585ac43d621789055b856dc3cae3221280a830dcffca16f50679906b42c6d54cb86529f694de9678cb865487bdab19709b30639856cc14e60a4b0fd587aac6f9d7f4b8b8785bd4111d6f4b86528f7443cee086533a5ce2842de609f30ef9856cc3f660a730fd582aac19d63ad4bea5c26cc2f660c731b0e856cc3f660a730fd587dac3d562ad4b4a5c2a9c134e1deb050d8271c3c76440abf25c7ebca27a0c6eb725c2a6c16761ebb056385e9c122617ad04518dfdc3bda3c1b243e8594c3c660c652c165712ee116644b22255312e1036744b8ee387a9c91c9644b9ee8879da889737632bc55e12e15ea7a5cac25dc12cd097081b0ff59ae2ae0970afb05638a24417da1689048993cf46ca20d33198255e2e8f16678b9ee887bda8f170ca52ed292e2ab717) (ReplayFast.packedGroup 6 0x1deb040d8231c3bda08ed0fb685a2412261f5b0b6d85e9cb77a0cc90b29859c4e50e15b51a42857ac3bd60a5b06c393a52b8af545705a787acc3f0a40bcaa2bc2e14f0ae70570af75e15e90ae5057382b856fa90af1ebf382bc7acc81795057afcb87acc196616b32ccb57e5ecb2e40bd35cb53e5e2d121f5b056392a1acf2f081b2dcb51e5e18020ca10b0456e5e2e86691cb5cbc337c3f6e5596b9cbc7eb43dda31570632824a2fb2f17fd0b5b8213c3ede16bf3ccb5565e4e5253dab2cbc2cd42f5a4196bccbc9ca4e7b55997a4cb877bccb7549978ef78244c2ca66197b4a685e9a832f1689040e8244c8f4e1e7d344b87e7410ba1f93062b8264c3b7e381512aa82a9c3d4e15a70ef58206c3c3615eb06a382b1c1ab634850ef69273411116897860085a248e2e0a11058887c441ace0ce70bf38285c1b2e085713949969a8e2f7d170bfe8265c2d6e084f0fb785c7c2d7e27292c935f45e1802081d370b833942bca1de5060b85f5c121e1daf0bd78787c3e3e169f3f0b89ca42fdd7e178b7a8d32410696e17a60b9f05ccc2e75330bcf5985efd4e1e170437830dc14be085f0fd782e14c3ce51e6a10bd42743bd97c178b879fd2c18225bfca60bce054cfce0ba9047382d5c2c1e0d0f06278253c4e517017861d858ec3c761deb040d8286c3b4e0ac704d39d7f43bd967e7be339b39c8bce0be7050782ebc11de1eef1294832ac15560bb30fd987c2c139609f30ba596d9a8bcf61e7052b87edc2bde15bf0f5f9479e50526102b0f3d3374817a4b3d040d82b1c2f4e1ded3afe82a9c2d4e15a70ef585fac3c36168705c38356c3fea6e873133966cad9cf17ed04638331c158e1deb0bf58206c2bd60b5b0b438271c3b4e1ddb05c38796c2c761ea70ffa9ed9c833a651b32f697a1af6cf4fa70ef756d9e3dea536704228275c7141536785448784c92ce0a450f22857bc8856791d05dc8d214c5e6694b040d9b92c2c254967840e824d471420b370fdb85e54e67a4efd3c8e8235c3e3a348505dc8b384cc16694b0ef68206c2f4e75fcb133c32242ce26506be33c5a2412260aad0b56834fc3bda08c7066382b1c3bd617eb040d857ac138e1ddb05c38796c2c761ea727d3cd214bd0e0c890f5196daa8f4f418721d385cdc131e096f0b0f828fc3c7e73daa1d3d669c1ace0ce70bf38285c1b2e085739ed5969e122e0b150b7a88642b34f6aa704228275c141e0baf04779069e3dde73dabf53c5bd42fda08c70563877ac103615eb04e38281c8aca537cb553c3004103a41272c939329cd14e15e50ef2990ec2fdd4ca7840e8244c3f860c230b2f97df42dea7886b453dbc9cc14e0c4f04a79dc9ac14f5f273b939749c10bd5f27ae938297ade4f0ba9399382c3aee4f6b2705ab8583c1a1e7f4b0fe89d8ead64f7d2705f79cc9e2dea667d14488206cd5e57d27b6939549aba4f667d39555b49e3f5e16f5333e9beeaaa4f0b853c93830dce7b579278b7a9f42ab24f081d04898580c12060c5f0b7a95bca824f66270bfe85adc109e1f6f0b8f85afce7b56627840087fb4f04e088105d487ea410d20c0f048787e3c2c9e1e4f0b4782e14169e44272e23877da884f08d135f95e09e10021fed3ae3833942dca1ee505eb8343c2b5e0b1f064f82a7c143a47c70fc28267a8f8f4dc7274382ee4199e1e43399e87b2c139615b305d987eac2ed62c6ca6e3c5e84950575c7a76397aecd38e71c704a785a7cf18d69c7862787c7cf18d71c7af639fb1cf18e0b5739ed5fb1e2fae73daaf63c583c3b5e58c6a763c2074122609c30fe18308c3b6e16ef055f87f7c3b7e1f8512aa85a9c2fd60b870b4685f942f2a7d4b124e889843ba978c7af5d9631e194a1e13302387e14f68e1f130bef9e474690a4e8705dc820bc3c8608d104328c122f68f1e132ea38324c156e20a93c8e8d2142f9e0bb927435751edf0e0801054483294f88e16b10f58826c42b6217890f4482cdc15ae791d1a4293a1c177208d70f21823442e8a30490b9987ccc3f4a3e4937349e13416d60b230ad9859aaf88f744739ed5711e1772791d1a4293a1ae88f0a8906528784c148a1e453c8e8d2149d0e0bb904329f66ac08f15ef0adf87afc3f6e73dab7c3c244c1ae25d2d0f519c61c103616db0ba382b1c2f4e0a670ef69161c90fa16530b6285f24146615b5040988b84439d45878f6294a0c75ba700b04da9c932e30f1e870bc387fd4131941878f4b85e5cb5d95e87b07e8fc42dd0f097111aa53a1e2d1248e92b7695fb499ba088932cc83322d50f1faf39ed52a1e42121decb943c5a24122616930fd69faf411da0cc90ee29402ae90f1f5b056385e9cc9e544879e599d3e2f10f5af305c35621e17da0d550b765221e2d121ea70ad38a55410361e1b05638356c54294f07840e857ac2c3625f30ef58786c100e0bc72dd2878d42c6a1715043e82972fa0f0a5b04ad9b41e3bd60a1b04e38581cede56507860085a242bd60b5b21725a41e170a0cf6a483c2ee43b9d71078b4487d6c16761ebb057d8791c158e0d272ef483322ac0f1e13066a9f01c112615b70adf87accf5561f5f05ba8e92463ad7c078ff68784ca00e1ffd04018324c156e1ebf0f599eaac16be0b75165c8230aa00f61fb0af787accf55631091d248f7443cee49db3a2159fee1802081d0ff58796c3bf61ffb05038771ce8963cf3064482224b74a79fb04a085684146a083d06ca5e7ee1802081d054085f04146a087d046a587ee3e32427b395593bec16ea42faa77dc329419be16370bc292becb0961db906ba95eea95f716b90fdc87dd47ba279daa17dd65ec17720ca50edc97eeca75a6ef30fd5821ac2b660bb30b758e28410020a8906528244c3d6209b10fdb85e143bfa3bbf39809a52ca056081b0b09987cc2dae0ac70bd38288c18c661bb0b028794c19060aa50b2985d4c146641bcacbdc2004194a467b0b00834043f6e08d70bc287ae45fa25bbb27dd83294af062762a33dd69ec2d7269daad3dcf0c451ae17852bc18f74441521676a13dc32941aca1765160087accc806))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16830f4882b0cedb6093d06ae85c72b7df16830f4882b0ca2de39a0a9f7c7ffc2e7e08bf0b4b8347c187e59ef14149d60cf80565ef8b4482aa43d520cc8acf7c34a43ffe0cbf38f7c32943fda1fff0fc29e65c3f3e732f0efe903dc2bbe7eaf0f52876942f4a38a10b7987bcc13e615b305d987ecc16e6090b0545879cc3e160b8b06b585ecc19160aab233785ec4bade0bcf05dc8fcbce60246cd04449a52cfe9a0cf130f98584c125e0c6305119d9bc1af2171d185282cf412095d6f8fff9f9bc125e087938b785974a2de698d0518820c49d460caeb8b7db9bc3fd9516f8ff6879741aba1758bf37c7fb4ecde6e6f8b8e82cf49269766f8ff68357412ba1f78a337c20043ffe0c89052d8596c1ab63f2f32db88c2c3bd617eb0f0d82ee415be0c6304dd8271c3b4e17bb0ad382f3c2c260a2335d2832bc2cf267af049795ebc5bb20c80abd7c21c4c91567af840e8244ce3e6788aadd7c3004103a0a8105e08266418fa1718a1d7c3004103a08f104a0827e42d46760b04cc596be18021e350b1a85f047e4569af86008781c8d661e1b05e0824ec17317eaf860085a24103a091323979e33c1772081b24748fcbce60246cd0bd38332411120c892f059a52cfafa09f127c1987cc2c2654c10469825c4178217c10b298fb5417321f630ef5824ec17f609c70f0d829743c0e42e8a397c7ffc179e3b6117e08df044c41732f8bb293df43b4e0ba70bd387e9c3bd617eb040d8786c14b60c3b0fed87fac3b8e0cdb04448322486fa0c013c678886c58825ff2a717daf3c147e5fb70f5f87accf79e1e7d207b82ee4afda2ebf39809e33c8d9a088906449fd34d296081b0509879ec190e1747056385e9ce0960c01048985d0c2bea52830b298e46c2c6609410472831c462097bcfaf5d9a83ce6816bcf8ff68784cf32e15c30ee182f0c3c7e5fb70f6f856fc3d660bb92bf69cc04f19e46cd04448322410360cf10bd88f72c190e1747056385e9ce09678c10bef97aec3cfa694b05098244c2e8615f5294185e542ca6164d0519830ac3bda15b30f5685f2c2c1978cf85dc98bcab19f1fff04e182afc117e1dbf060087acc4aaa0aa704d38569c3bd60a1b0f0d857ac3c760d5b06449cf6c3cfa0bb905cc836641782619caea7d153c13861db7054f82afc6e520c2ea2a7c20043fda614f0b7287b9417ae4ff706675853ecc9e564f051787edc50521ebf0adf8b662ac9f1eb325275993e3ffe0b3f0f9f822dc6e520bcea527c200415121fff2cc785ac43d6209b10ad885cdc116e0ab70adb858041a021e89046b97edc126e7f8f2e069a83c8a817f8f8f09879f416fa2529207b822ac19560aab22a0856cc17661fb30be587eac1396174b0fb58f924f31e1fe50506878341aa62b713be65e63e9bee6f76acc7c7ffc951e7a8f14149fa3c147e5fb7059f5fa3e3ffe768f16cc9303c8d1d768f8fff9583c4342468fafdb87cfaf51f1fff05e78773cbf6d4a8f8ff68784cfc1e1e7d26079c83c81ee680f3c8787ff410060c03050185b7ce68217cf0ff291c3c44c223d905258232c5f8215d5055a922f414aa0c911d3051c3e15120ca504d9876cc2f6615b305d987ecc11961fab0f85827cc917a33a90424826943ea21638bc87d565c3dbe78c10ff2959ac44c21795364085752fc1f1fff2b079e83c167e1f3f1fd75583e147e1e3f10d08773af41f5ebb29609a83e81ee5e6112e05c83e3ffe1e7d2607903dce81e0b3f0f9f89ca2981f0a3f3c075d03ed01e440f051f9c03a881f700f3c07ca0a43c7e2528b407c5f7c3bbe2728b807c7fb43c261795141495fdc180617cf27fbdccf4a1ee09caabfbc7fb43c2625290ee182f0c3ebe78c121fb82994e1ee65f6a1fbd5fb411120cf1387b859329bef1fed0f098300c126965f7860085a24103a09130b268313419e20d6d04448296c3cb6095b06ad877ac10360a1b0f0d8226c16b61edb04e38769c158e1e3b0ad3877b42c260a130536831b419921653049487d8c3ba20a5d0b50830f4133170f78515943de17661ef31c50503deafa25e612ee6994b2deef0b37046b85e54e6795777840082a24194a0b010b088784412220d110fc487a5c132e179704808295c4a521eb30455832ac2b660bb305b98242c10161f0b05c58272c3fa21631056a87a943b4a17a5353b82ee42dce266534328adc2d4ef412d2bf69cc048d9a081b044483224190e174705639c12c19e23dcb3fdb8345ca506733d168d8e16c18320c6304828579aff6f17432b4a57ede101a5bb705f38265c14ae38150f59902f4ab6d5bb7a1db8211413ae0a0f047787bbcf32d43b7becb90d5ccb766db7a96b96adc3f0a55b7b39e946dacb6f0a5b06ad877ac3c3609c70ed38569cf25951b7bc8e93374967a081b057d8791c2f4e6f573a7c9965ccd3a1fb93fab56ade3d7e7e3705c299cf42b7e15ef309b95bb42cca0bb92a5b9965cd72d54b7abe897984890e3cb3052d8596c3cb61deb0bf58206c1a36089b05ad82b6c2bf60b870b938319c190e70e52dcb830042d12081d048985eb43bda08ed0fb68332417a216530b389df444592714d06a68793412820a5d058c82e82c26f25290fdb8a0a2fc6f0c010b4487fb4170a1fb9216b9ae74ce7a346d0f3e82df412fa1ef50af7856fc19be7d9d0b8e822ac155615b30fd987eac3ed63e493ceb98f5c11120c890b38825c4ca0e1deb061d83664173209a104a087fac10361f5b0664997a410525799066c82cc2c7af0a5b04ad877ac143615eb04e3878ec88160a2f22ebc790cef9979d7abe897984890e6bf90b2d8796c12b6086d0b389a5a45a0a17eb040d8286c1b2217911e0d8776c2bf60c670f1d9b942a5af70d72e6b82d3a85af0b850fdc95bb2b9af1f8533a699cf43dea791d266e87ee4967a2ebf2bf68206c933970d7a3ab9965c169e1f853fabd3374cf2e4b3cb7abc296c1ab61deb0f0d8271cc6ad475785a787e14afa25e6122438356c3c3663578ad39d7b286af5c5736ab9865c58016d5785c29155c690a1fe133cb87faa8aaf17ad1a42857ac3fd6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1deb040d8201c3fd61dc73b7962106154e6d0704d36c1067ba281810b448244c1192094506a28592412920b9304bb856a43bde1eb30fc293c1cf7fa7d07040d8222419120ac70bf685eb5b701bb818fa685f8bb7030c015f4093e0d3302080706038581c3c0e1deb0bf58286c3c3617db04e382e6c134e093b30f98584c875e5baf05e085c141331b581d7408201c2c0e1e070ef58286c3c3609c704d3824ec5a5d998186009dbcc3c6a163504e38571c3e2a1deb0bf582504118e0b472c4360607bd020b653bd96fa063bfa1deeef40fba04ea664db2f740c5d94ef65ae818600a12043c6a16350ef587c5418764d3304a069a0612261fff0bfe8314c14a609970b5b8213c3ede16bf0b9f8e92505021f6504b282d94e1e6081b3d3960a0779023dd10b7b6f2063c121fd1564087dd4cae5ac818f3e9479c3eea5032fa40c57b43eca09ecea40c30443cad94818608825dbc9030ca50608832a412ed84818af58271cbaf9b881840d87facbcf998819ee88255bd1031f7539559a1f3910317a1333e887649505b081857a9061ba1031e1305258ce243c95a081861b8785c17deff018fba9cf6b7e031da51c5085bcc2be615b304398242c3c163c64db80c790c59720ac2cb80c2a243c260c450f228d66418ddfb01e98082ac413aeeb00cd80d7edc3cadeb01c5808206c2f4ef300c580c7fad6601f301b34facc06f8be3762e980d5cfc10361f5b057d82b1c1a4e17a705339bffc154e16a704d3877ac2fd60a1b0af58271c3f8e1ddb05c3878ed3c02890104b38575c3fae1eb705db89ca4146d8901e8808211417cece00e880df17cc89660ff22ef99e2c194a5da51ee8835dc4e519e01a0c3ad804108ace0185d787bbcb57e086edb00c3295cc0209b97d00798062bae1fd70f5b82edcfe7dfa01b09fa6804f8be35a8cd00f2804bd75ea018fd782d84e1bdca0186529046da4027c5f23557480618021689040e8244c2e861fd135439f17c4b82747f2dcb900742f5aa0010ef6823b43eda79fd06648594c3d0609b5052e92a742d1a0ae305b885dc43c9a094105f482c642d32167d05dc82d0b400309130bd68228c52097fff8f1592cb4b5916fffa15f99ffc10de669f32ef59ffe10021fed04899a3fc15ca16e50f7282794102e15af05d782c7c3c020a1d334f903b4f8be09c70ae3835dc3bd617eb04fd8361c2ff6084727bf8307c2f9a62ff0b298238c3eda0a130409877b43cfa0a230f569ed7413a962ff8f29832943b720b610aea9a1f414960c6d0ad9877b43d960b6b385e5a3fe81fe0be7334f9f17cc1ff3dd105b3503feaafe0845334f9f17cc8954f7f86008244c9afe16533f5e8228c3f5a75fd3cfe8204c13fa094d0b4682634136a17c104ca535fe11c62b6b3c3f555fe12265fbf0f3e8970415fa09c70ae382f1c3bd617eb0f0d8361c2ff608470b0d944fc3fa25abf3e2f97aece8fe787f0b299400cfd7a5b970fd68204c129a79fd04da85a32e8ff0ca5332f9dcfac8ff1689240f83322f0ff08e30fb68204c3bda4f970b868b79c199a08090faa57efe14261613047191efc3dde669f309f51efe194a09132d5f99a7c81da7c5f0b298f7442b8e08d30fa982bdc2fd61ded0edc8fca4108e0b4d0fa6825342cee73db05dc894a411ca0cab055585f1417661fb304f5827cc3ed63e493d8e56afe194a08ef3f4e876e417723729046750afe180216890ed882ec4169209670aeb87f5c3d6e0bb7051b903b4138e1deb052d9c02cbe7e0956bf9fddcfc19495f3f8652886c44a52773f8edc9cf6aae7f0ca50ff58796c3b8e1ea704dc83294103a79df0f3e988b414261613057187b8c14460a5d0b51924fc3fae0baf3e2f896a2927f413f05db944fe3dde613fbe2f99e2a827f0ca53b1f87adc11de7c5f2ed25d8fe18021689211f876c4176209670aeb828dce016252910d88255a847f0a8906528784cabbe2529045585aac3d5615b30439829cc16e60a8b0be582f2c18e60bf525ef82114188a16450b3785cbc2c5e7c5f0b42879dc3f620d78a5efdd77c2f421ed50b6a9777c496264deaeefc279c2e2e4fcd326f5d77e40222828aaefc21bccbbf7c5f22efcf7442eed79dfa0c39bd7c2f4276df043782fbc14be085f0fd7828dcd41e69cb0bbb5db7eb5be1fd705d79a83c16c20d76ad6fdf37cb9be0bb70f7797aeca53a6a0f20af5f37e3d6e5e5eae6fdd37c2bae5df3306f5d37e16c270df326fc9704f19e0a1305719b20c7e521676b86fc2114d41e1e76b06fc30042d121db106448255adebf0c010b449157c3b620bb10aeb87f5c3d6e0bb7051b9c02c12ae081d12e094a7414260d37057185f3414ba165d2a055157e98be5e5f3d2f87bbc14be5ebb294e9f17c82bf1edf0be687bdabcbf08ef042f97aeca53a7c5f332fc5b7c2f9a0af6bd2fdaa1ca53a7b9f2f5d9f17ce7b61e770be6859baf8bf348535075717e444a1fb916975317e10021fed057285b942b5e0baf058f8327c143a0bef0eea8292c3c9615b30fd982dac18d63e4915589371cf19e0ccebdcfc2114834d5b9f8b448769c3f4e1deb0f0d8231c19b62208becfc2bd4e7b55d9f8fba9061adb3f1f75343e5367e3dd23e5506cc5567e16b61f5b066d877ac10361e1b05538771c3f4e652cb0cfca494e90e56bd040d8281c3b8e5ba529b955a7e4a92669f8af58586c3bd61e1b280e5aa7e3bd60c3b0b4c5ca7e99ba2220a94fc5a64462270f2a14fce90418757c9f862f85bd42ebd6c9f90d8894a2993f168906528782413721dbf0f598204c9a3e0aa70b5387a9c2b4e0d750ef585fac10361e1b0af582d6c17361647057d82b1c1ab60c893ebe87f44ca3e16f5334e8e42caa3e08f0a68fc7acc910e0812aa8fc312440ad651f8b2f9633cba9d791f8600820742bca1de50f0f8227c103e703b0bf75f87e138a15c53883921f4191a161306cf5987e1802081d0af2877942f021e9d0bf7828d4100e16070f03877ac14361e1b0bed8256c134e093b2cd9987ccde060d98a40fc22949059701f8ff68773c2f320a2f0b6787cb4ff26) (ReplayFast.packedGroup 6 0x99f052b87edc3d7e15bf0af7be847af421e5edd08eb0447ba20d9f0652876e56421ca11865582ecc3e16442ad908c3294133e0a570adf857bc145e15f72b76879f4c7fa68790432a3d0358230bd90af787fb5c822161d1ee8be04415ede411e2088c4b348230b355820710463c1215bf48087e0463fda90110f0e82474189e1f1f055f87afda022fa61042f74046a37add60c808c207412261fd167f087e7410ba1fc3041187e5c3b6e1e4f7a3073f861802081d42f087904175208e705ab8343c3d020b81054e826758bc2453b191485bd418760a3b0f1d824ec3bd617eb050d8786c17f615fb04ad8269c3c0e0c89044485d3c3bfa61f30b09a97841b2a0a350466823534bc30c8d380b71787af42170ec2f0c3004194a081d5670833942bca1de5060b85f5c121e0981064e87a743b7281e16bd085fbb03c30cd5381d9e47c19ea53db7770c79f4146a080706038281c2c0e1e070ef585fac10360a1b0f0d8229c3bb60afb04ad8269c12760c8904448366417320a1906cf987cc2c2609f905f49f87c11ca17250592aee04ac99ace1cc7082d3c133eb8e10fdb8329414ae1db92d99b13862d061e917c70efc041949b8e18f8cabe843cbd98e18b44b758506c2cb6177b0b3d842f1a57d17d8093dcc9b4a1df10632833247fee0b5b0fa68c2ebdec30d753bf5963cb9ec378cf236698d34e60257ed6a308206cfafa0b25059d87aec3cf60ac7069399bcd98423104e5b0c5a24189248e90f3e903dd7ac2da613c678206dd8c183618400822058cc1bd618b38ae983bac316893b9e96335bcc2f5610624999a3eac31689773092795e2c20c890444b458413e20cc90fad8336c10361e1b0ee39d12c3f4e5e2cf8b0c296d2a8265b6e8b0c300412e209410af590cf43bd60a5b3b6c82223bcc35e612dd2903dbdcc37107040d87fac3cb61dc733fd8322411125ba52acf8f72b8cc3b621058761986fffe082cfd30c7c654f41ba61b2db83223b4c316890b62877143d920c89052d8596c3cb60d5b0ef585fac10361e1b0ed385c9c158e15a72ed490e23d8c317475ea085c94cd32564cfa30c2a7c13264c9eea30c30042d120cc96c3087d6c17021781040d9e33bb0c31689066482d6c2eb61deb0bf58296c10b616092cd96418612261fad043696e7c2ca580618652876e4f32dbfa18652876e4ab2d9fa1d7d0bbe867ba23814d7d0f9e843f6e0a570adf87afdaf43ae21065265e86125a5fb6f3d0c34a54f4308010544832943fa281210f59b36842c221e110f4b85e5c3b720af520c382df412fa25290455856cc16e63dd10b1882d9cf6daada18bd095ddb9b430ca552d082adc3b720af54ad0c329410ca6232d2d0c32943fda1e1345908570c3b860bc30be1856dc3b720af577508573583421ef72fdba86875a8278c0e0d0c5f34179a1edf0bef94a75a602b120f750c329419520ca5048987bdc3e5a412d56a09d5ac9c5e5fb7040d85f7c3cfa34850ef087b7c3eb60b3b0f5d82b1c1a4e17a759e0aef042bd60beb0b0d8284c2c2616af0ef585fac3c360d9b052d830ec10b60ca705e3a62857a82172577908594c2d0a0ca3069766286103a09136610976a42ca61f63052e830f42d4617950b4c823c42fd21709067885934f9022352f790c244c2e4a0b250b2985f8c8f2e0ca30f0c85c241a5e4f030b4c85ec43ebe0d690ff282de43c1a486504c562c8610020a890652a84843d6209b10680876e415eab9211ee88795cf7e65ebb0f3e894a56782bbc106558284c2dae0bb306318202c1716321911a96e4862b9ad1210be682f34126e0b377d8094a756243081b3825744863cae9b0156a09150342430ca504dcbf50302430ca50fff82cfc3e7e0a97045bab8863b72fd40e710c7ffce3de0cf6fb10c5e35f601b621840087fb43ffe0ba90bd487ea410d20c690fb38339c1aae175705078243c131e0b8f0fc78213c2c9e1e4f05a787acd1b821e7d0bc28e925fb82c020f610c7cb55382d420e610c5a2412261dc50b699085ba8430c010489904b43fc2081b2bf691b345d7e73010bbd8791c158e0c8904448e42d478209414810ce46c13e21693323f70086194a0d290f5285e94195238a1063b87bcc3e5a0bb30f8582e2dcf827bbb0efb79f0767820a130631828143feebbc18f1287cb56782750b05098d21419c6482d31a66cf06154e1deb0af58d214d295a3c1860098d3417e22104fee0c2ee43bee0ca50ed28e2842de63a25137c63706194a3a490432a63042f0a177574e0857343e5a0c2d063b85a3c16c284c0f4e0cf7459381a9c18f7a92bcb93830a890652831dcbf6e0c8f4f6082ee5d1821df7055282314198a28f9406067b06825aad41040d85a3c3eb617470563877355982c6c10bd0a13038d831689214e923a4afda7301066498d34fafa088906449782c3fee17f70678827c4a50617b15ea08a7ac168a0c6304bc8e3fc46a5acc18652a13042f4248e92bf69cc04c69a7d7d0ffb85a142fed84c18bca82f544cda0a436840663062b5240dcf460c2ee43bee340905419a3347e0a3db8e860ffd047492b0810af787edcfb3d80c1937c82123fe830ca50fd7876e541019f419ee8823dbde8315a90b96877b39e833dd147a0c7edca466b7418b41adc03ae83081d05538269c3bd60a1b04e3878ec9b3e0b98eda0e9a042ebd9b418eeb8783c2f5e0a6f0ef785bd4165ab040e9a0c7fb42c863e01056182cf43cba171cfea0c2bd4f32dbd418fad82bec2f4e65ef3a056b506825a569f3e2f6350676c222b0faa0c7ffd6a830d5f5ca0832fb2a8322632dd27950619520cf6d2a0d97bd8a833dd1067b615063ffe3dd134836e507f0824f7d0bc283004103a1fff27839eff4fa0e8841040d87d6c3bfab58130f985ee47ba2161305b282ee419eeb2413ebe82224191265af04038301c3c0e1deb0bf58786c2fb61ddb049d96ebc128209a104cc830f417d1b24186008244c3dc60ce30b719ae942ca609c70ae38328c7c5e1deb0bf58576c187608070bfd858d43c6a1f15046a82fa43b420998fc20c769c2f4e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3dd10635829ac3f660a7306b987dcc3ec21630d6b8c7c3d8ae28e10c6b8c8885e361f571840087fb415ca16e50f7282c7d0ae1c57191ec8242b0ae31e01050e9eaf372e30c1104ab979f332e30c010b44876c417621f0904ab7c5c6162e1db960b887b9dc2e30ca50432add0382e30bd96270605c77ce2de70ff38cf7442ecdbe719ee8923cbbce309130fffa59c43d660ab3045982dbc2ca6b8810bd3659c798e23dd16338699c613eaec70e338e84443fdaaa7105d7828741aee15a964406a9c7290208116138b134538e20d7506529fe4c10cafc70e138c888571021f5afe38c304578e30bb95ba0859db38e332e92f3e7b1c63b525064d638c304419edcc71865287ffc1822e540da38c336c8d9a1e1b0fd393df348e31f853b9e711c63fda1e137288bc6c41a3a0b1d0ee182f0c2f2e15b77dd8a81c414be3dd17ba887bdb40e30cd5057a8f7443deefe9163d8ace44825aad412ea78206cf182177b057d85e9cbd761e7d73c871ec63efaa1a12f5d7eec6c67a0a5f49d887d7c3dea4d0b3f3291df41036163b0f539717b276308f50f8ca0ec34763fe917b109e3030763080159c8bb0843deec1a12f5d879f4e85af6210bef85e54456216f30f79827cc2b660bb30fd98292c145617b30b26892c415e221490aea7c6c610020ca50ff6a2ac5c5620ce5057285b943dca081705eb8343c2b5e0b1f0f00828741372dab136cfaf84417de329926e38f7441aeee23122a776ac6c67aa9c105f787fbc11ea7abcc558c2ea4181e090f41b0bdd4481b9e2b19d24a8ac61802081d52c8a7cc42bca1de5062e8305c2fae1f1f04c0832743d3ab8b106ba9c12c10360a070bba9b30c2fddb8b1b9ed879f5e162704b040d8281c106adf30f858c32957e62081f5fd085fbc19520b770608bbb84cc3dbf318b7ab7cc700c217eecf98c30042d12081d048985d0d89a20a690b34879a412d208e705ab8313c3d020b81054e826754ba20d756518af8c4e7b61e7d0b4c830ec1476163b0f1d9c05c3bd617eb040d8286c2f5a1fad043687e6c16b61edb0fdd8769c2e3608bb0b3d8589c12b609a70b29833241b0616135a688c55c3d460c8d05e2827642ca20d310f188322414127396df18dcf6c194a1e7d0b4c830ec1476093b0ef585fac3c360bfb0afd8781d00c2170f0b7a8365411aa0a357518c304419520a76e518c5e356fa292310471ad744e7b59231d1189cf6bc4630bd97c08688c62d1209130ba1879f42d320c3b051d858ec3c761deb0bf58206c14360b5b055d835ec3c4e1da705cd82b6c15f60ac704ad8269c2ca60a130b098234c3dc60ca30fa98239479ae1ded0664822943e9a09431d9b9ac8c3c6209310be4822243ee1b7d18489820347ba20a7769e8879f557a295d10b098228c2ca66a9f0ed36af46122616930fb68238dc7a20a12e9e8c7ffd0cc25ebaf1e8c2a9c3d4e15a70ef58206c3c361f8727cb8dfdc1ab61df10b6687c34e015b5d18f3e8284d2ba309a734e685a634ba3704b040d8316c2c760c7b0ffd8311d29a21e097a6885c3c194a09132845879f4bd7617cd05e682a3c3d1edcd15d68a41842ca617ed04518331c2fd60c670bbabeb4599a23add058182194c859fad1c6a082fdb75a309130b4987db569a208e305f68231c3bd60abb0f1385a242e861f5504e68302410520c29181b773463b4e5b9f0ef5821b448c9ccd184898bd942ca5f4d18efe9422b69a30ce306928221329a30a7762f0830446451c4d1ea2887dd43fa2a75154688f745eea20b66d468fc3447ba2f7510f2b7c346194ab751065483294d72608650ed28e2842de609f31db0a7d462b661fb3048587eac15565beefba8c3044af05b751cad0832941952c4e135c969d463c2e0c37042f8f7442eeead4145a882034cb2e40bd3fab62d46194a174320968206c3eb60b3b065d87aec3cf6177b057d8321c3c8e1747056385e9ce096ba511a4287784d50e15eb0b0d9d42c3cfa1deb0f0d87cbdcf220d9b052d82a9c178e0a130b098318d3ca21e2f0b42857d4194a1ea51c509f82d5ca19e51840e9122c1225ae518b448244c9e0616330619828cc11ca1ded05e48332411e23e390b846e9461802168939808fcbc11120c893ebea8f0568a208597a28825045ad60bc106388270472160a290614877b411ca52830eda9dfa3e8a3902104896d14617b2b610ea28c33542eeaed914ec8b8144830e1f7d04be82df44a52b391045585b9c2b660b7310088f7455b422958f028de65c3fa23dd10f2bab5048a825ebb0f3e87df56722412d30a78206c2ef60afb0bd3b9e46122634850570857ac17d6161b3a85877ac2fd61e1b061d82a9c3fb6d390d9c8c2f65cf41d39185e38284c2c267a0b0472858cc114a16530fa98f35b3b231e9746c87b647fd2260ff1ee8bd6431b230ab74ad07d64615ee1e577ea075646179a1ddf059ba01834b230a890f0983114148a16450ef387b5c2c1e1daf0bb7826242e26b5110fd782bd58622f0915f489912dfd231e094bd06fa462cde644b0652820741226ad410f379c304bd761e7d12948d214825a08ab065587aac2bd6161b3a858206c2b660bb30539877ac3c36172f0bd3859cc2f960d2b05c5831cc14b60c3b055382f1c2c260a1305118318dc92216852245858bbc92308010b028281419e21ef10bf49c02c190216990bd88a6a42c2a3260f848d1b34e6023f2f4048820347ba26db70f3b60246194a46ab06529f17cb3667d7d06449c30419e2162f0bd8a8f04bd76172f0f3e894a42d0a08ab0655856cc17660a8b05c5835e412f20c050511835a42fd21613135e82a63862317a105b0ba80444c21e770639a5e8414e670c10f55894a4bd75b511e2888f744af061e76f288f78442bdeb910e288c329419520c110f3b6e446133e0b4f052b87edc3d7e15bf7d08bc446194ab1118608832a42bed91118652832a542230c11063b70446194a0c113c657f8467ba2d480df08c5bd4b095de118ba782d3dec21ee118efbab846f77650f70f85638463d2276dafb08ee845ac21b611c80885ddbac23) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8a9860085a24194a1fff06bab6ca415621db105d882d2412ce15d7065b85bd43c6e1db97b94b85c419adf72985dc8f74412ae0b850f848296c3bd61da7160095fb410eddb298652ba8a413720a890f0987ffdba5208450522879142fce0d6f0b7abbdc4c89615a97494774a62b7e08010ff687ffd52521fa9043487d9c19ce0d57050782e3d5c221df7065282ee5549270dd7494c2e152251a9298b2b8295c3ffe9629048f85bd5f7919129ef088b0043b4e0ba70bd387e9c3bd617eb040d8786c14b60c3b0fed87fac3b8e0cdb355d658a71b221fb70fffb672416de3dd10fff833dca7deff00f514c32943ffebc2905088359c19ce17e70b4b8365c2deaf170e114c5a0c3d22b7417c706f0a62d120ca5048987ffd0852084504a28351417ce09d705b7823bc3dde1db96e64610a7bb921eb30b7a85e1415121e1371e485ae5a0520a450f22bbdc3a05308010ff6aff242f5208690fb38355d5ae1bfc9840082a24194a87c90b80858443c2209110f4b85e5c14020901068ba3dc4830d87c9dde4bef27eae21feedde4e3645179215b70faf82ee5c2e2082ec5e4c2005b39216010680a6dc42c6de3c98652826e5fb920aef71247f72788e2b471111077726194a1fff059f87cfc152e08b705c7835bc123e17850edcae72416ca1fff5a38a950373933dd16710767262d1209134564832b4155a179f6564bdb25449208c70563877ac103615eb04e38281dbd93430b67c4878d43cca528b064a96453ed930ca506ba85bd412be3dd1047b82e1410caaac9069f87acc825a249177a06ab276e824906e564c30453e818ac98b448244dc992094506a2821bdb9920d7505ba829bdc902b040ee64c77bc3d6617851ee8a05c412ee9b410ad493e0dc2e208cef264c32946442e54906baaed2413ea16f50bd2b71243d663dd173a4856a43f0ac47140b8829942cca560727c18e2842de609f30af9856cc3f660873048587eac15561e0b59a49c07bce931f770bc2bed2578e2c470fda4c2d95b711bb49caa4bad243d66dc48f5a4f71242f0ae2b11cd49aa1d66931e131c5085bcc3de609f30ef9856cc17661fb3053987eac3e160aab06758790c11a20ac369a08f6c32a9315a922ef795267ba2a5499c0ab99238a930c01040e87ffc2bca1de50bd78787c1a3e0981064e87a742fde32211ee882ddc2b520c1105c29e47c19eace495724add04b115ae49dc58b94439c932c010ed3877ac100e0a350f3ebfc03cc93ac495324c7acd6d11c64984b282d94d096bc48dd24c2d9444421f5b5c4091b3354930965111087d6c10361feb0ee390c2ccc15e249a366a35c3449316890489832b4155af480de24c7d94e1e5dc498edf8367c137eac49869483295f4221db906528c8842f4a0ca558889caacac0e68790f3ea2123b0930ca50b5c87ae42b729fa1051762127e222ff8906b285d94580217a7040d9582d9e820a2effc4c3294c7fa0cdf7bc4b944419523814e7c4c30050f12081cfbc4c329417720a2f0ed28e2842de69f5104f961e262c760a070ee39022bb71322210bbb82ddd84e246cce5c4c3004194a081d0fff829a42cd20ae70fab8783c1b1e178f05278353dfe021e7d0ba787acc2f0ab98944c4835d500c27f4b42c482195531185898b4c90a7d1ae1b989859687cb42e1e6c9f053b6a6261772b74105fb62626444e174f0652876e4194a9e890b87877f5bd120b6575188bc63bd13529f515867a2615ea372905fb82ee5456215a938456da26180216890fe8a922414220b110b888359c19ce17e7050b8365c1492f2890ad4bf9c3e513d7a1048b8816473321dfd0fba832951c120ca9048985d9ce4260c11059a83224a2ca1e35040d82a343c8e33f714486922615121e130694bc6c59e1287090522879143dae0c0f0ad79a22c1772ef090fd782bd47ba21e77308dbfa44910e7a0f0f3eb0c23de135e7d3699bbdc39e13688b307fa91c4c2361e17244382bd586121e7d20c361c27a2123dd17484a34243eea8b095238ab7c4a8858b098bbb8e6a417de611b34459221d47e2c3099c8cbb42410360ac70bd38dda45121ed098f2d82f6c3b8e661ac684c7fb419aa0af57284878757c11e5098ff6ae424143a0d777c84d371da5e1b9099b9482ee5fc121676f484c795c1772a471308d830dc15ea5d4ee884c20043fda1fa904348355c1772ee10ff04d846cba9dbe0986cb82bdc2b52c471308d82ee4ac9d8e098b44b28241a920a370bc2877f42c260aa70ad3877ac3c3615eb06ad8f74572e29970e504f48241ace0c3752388dd8ba4130c010b44befc42d020d81052487924122e081d0bc2877f4e8961613040d82a9c2d4e09a70ad387a6c158e1deb0bf58286c3c361f9b05cd85eec2bf61e3b0b038356c7ba217670ad48304419120889144882fb42e621e350b1a8223411e2174d0b04940cdae820b350b3283654147a09990582877e3f7e3c3f1065285e1468428d7111108e6a4d1160ca90bbb8d214910e161351f8c79f44151c3f1d238ad7c47ba28df128198e05588e2adf185dcb85c42ced8df1840ea57c41225b5f184b29312ce1e595f1b0cfa47c42e62169b0f4d8266c3bd6081b050d8271c114e0a070f539e1942d8e5ba540f8647c74ce256bd0f328ec142bd581f1a77987f8c17da087d172a67bc63cee1f850ad4bfa454b22f621386091b6c4a520bb9650869bc775e20ab106b385e1555e1baf1c57885e1555e20d9739ed6abc6bd76f6216ac862bc63d6e7f3ef978c359dfee25ebae978c2ee4ba9d92f186cba0183c5e31fed068e85e5c10ae15b705dbbd3c414bd9cf1fb1097aec2fbe80f105e687bdbe9e3c8f10f3e85e1468421613111082a9d88e21deb05dc857ac7ba2e8f18f7b8d214b31dc8f1d8788259468422220d878d7aed01e21ef705e685f7c2f0afb00c078c7e154761ff718f2ba6c043f0af62122a07bdc61772442b1784a5c031ee3e77105dc85b9c3c86168349b879dc668d208ab0ad982dcc12162011044c9db6b36e31f1975b8c3294177208d70f21823442d061e9149b8c21941586) (ReplayFast.packedGroup 6 0x173f6bd08317c165a09beefacc3294103abe594dac82e742f3a17fd05cb826dc2e3e16bf1ee885bdc3b72d7a1062fa77a530319b598652b2d641b1ed658e5acc3295a6b2f35986878253d2cb1d3598600bb5642c821fd70f5b82edc7ba2d7a1051ba47a5fed1ed598fffae564167e1f3f048f8347c194a1db9568c87ffc4e52c8e9663887e7b72b30ca578f4a0564194a081d7f2c87e7413860abf0edcb5e842cbee8e91ee8bd7a302b30a9f5b2c7f9667492da58df2cc32943ffe0a1104b38239c152e09977b2cc7e5d6cb31db96d2c759663b72a658cb2cc26e4189ecb88d32cc7ffc192e1f37061f824fdb4b39259044b85cdc131e161f0f0f828fc3c7ed7a15a0c649661002825904408243d12318259865287fb43c26ed99068e8770c2f8617970adb87bbc2d3e0b137ecc8297c2b7e1eb31ee887bdc2b521f2d0fc2b11c414ca16650bbabfa454732f6214e78879f4dfe60bb90417ba3c5c5e215eb0ff58586cea161deb040d8786c2d5e0a5b055385e9c178e1fc50509a79441a5e16850ba28e28411521ef323b482ecc2f620b8b0b84833c42c09a399b7f982ee4d116e8f0feccc33553b32172d33c5676678222ff68f6ccc2005fd32170105f38305c3d2ead1942cc8785c7ba2c9e905b36166619aa0b7d04be894a43efa0a570455856cc2f0a0b731ee89edb416ce17750ad495ddc2f422010ff4cfda64156e1f1f1ee882bdd1d3217754ad063a6793d2085efb4ceca6413ae0baf0bd78f74412ee15a96d4c821bc2e5a90e8ed4cc77bc702a1eb30f9682bd46e52cae904676ca6781320cd57e4cbf5043fda0ce5050eacc63f93308010f8085f5d5a321fb7129487acc11560cab0555856cc17661fb30bc287eac1396174b0fb58f9247ba21e573df9856a54c92c47106babac04177208d722eb9e63b8133ff190bebb87a3fe3394197b8cb506417de8ac91ee88a52450527c02fb8cc20043fdaad19057285b943dca1e01050e82fbc133e1eb30596bfda42f421f750bc2ae92492f9b31985f78267c3d66c3190f968d6a386331fd1057a8f7441aee15a90fc2be42588e1ad198fffb306572320ab104b385d5c196e09b7428cb1467af420a36c28cc3355a831f9198596821db72331fff708c8243c131e0b8f0427a246763d20b0f488c85cb481b99119c888bfda3c233811904cb85addfe0181198fffa7864152e08b77f80678676c3217370f0f824fd6dd20cd55a0c6d86610020a894e0c85ac43d620b8904eb85f5c3b6e1fb70f59a4ba5143284e9061b6286619aa0af56b34af0643c12784b0be6a9bc4126e0965394f6f0663cae15a9797867066bb3ed7a16a0cafba3983316890fa48339dedd1b4199ee8ae063a8333dd17c0c650663ffe0d1f044f85fbc7ba2bbe8fc0cfcfa52fd1b819849fbbfa42f3d98198fffb206540329fe8e40cc244c3ffe17930fcb876dc2dde97e9045f68066132e16b70fb785cfc2e5af8e952f467fa71fd2efe9844b85cdc12def9e8c7f4c7ffdfed2172d0456832fb2fd3dbe90b96aefa5dbd2ff690b0fb97a377d30ce55af476fa613ee08f705bb835dc2ece09574cf47cfa7290248f348f4bd7a53bd2dde954f4ad7a5a3d2f9e97f74777a618220d76cef4c30442dedede98b4487d242ece172d7fb47d7a6182209f6daf4c585c106e1e9f62f4797a6127ef9e8d2f4df27db681c5e9e2a485cb416edf9e98fff87cddb1d20c3eccf4ee3a43bdefee8d4f4c7ffd58e1c9e98b9683045fed1f1e9850bb8ba363d30cd55b10747a703d2b8e8c8f4c304412ade1e9861b87edc165a84e8c0f4c2cb58a91fee9a601b71237dd31fff0fcf85fbc18be179f051b8597d75d1f6e985cbb8ba36dd30ca56d7485fbc18be179f0b878785c1372bae9d974a2b23b5d30ca50edc82bd4830e73dae574c2ee4b57e349120966cba67ba22949686064ba67ba27bf2f174c30043ffe08410620828441ace17e70b4b8215de9d216570f96bf9c3e9d31f750652a4bc4122eff690608832a42ecd84e9ff08bfda3f1d3322140746e3a6165ad9c8ec74c23dc2e5ad9c8f474f6725fed2165ee474c7ffc2e7e08bf061fb8da43f3d90e98fff82dbc19de09ef63d4603a619eac228ffb4c3294103a09130fffb8da43f860823042987e5c18ae1db70bdb8793c2dde0abf045f876e46442cb6906ba85bd5845208dee5b4fcda42b529368f9b4c76fc2f0a4d1f49b4cf74413ede3698544832943c261fff6454ae5a4108a0a450f2285f9c2bae0d6f0577a90441372c6497cb4bbdc47ba2e9290f3b7e5a62f0aa648dcb4c7ffd42d2085705db87bbc3e7e97a9040d85e9c580215bf523899e2b42d30ca50fffad9a43d2e0d97055b87adc167ea41105af876e419ea95a0db34cc8858cd1d669f33485e156d11e6698b2b87eddb891c669d9d48e924180216890fffb49a43f0217490b4bac9a4170afe70d934e99242cadd2698fffaeea588d20cb705b7a5ea410361f5b0bd3a1504d1a24f7d0efe8fcbce602c54132f783224111269af32d7711a62d12b7a905a4a61a42b529880cc34c21dc3d661785040e9eff47332081b056385e9c51220bed0efe8be242c6a1e351c8c82a9c1b320b990ef5829f4147a5ef2dbd4f1ea58c92e7a8cbd4c7fad0351e7a9aa01bbe8588e1c7a984eb8283c175ed9c8ddd4c7ffc12ce0be7054bb1924a806c47105c2983fb675316b905b285d9414ca16650f32820043ffe1f190fdc82ee50b52a9a905588359c13ae08b70b0083404e5561637067abadc30b531fff05088259c17ce0a9767848295b53531fff5f548339c2eae0a0f05c7877dce5561f0f067aadd0303530a070ee3b7b237d5308010ff687ffd8d520ae50b7287b94142e1fd705d78247c3c020a1d744071aa775520ca50654be2a3755316894e54aaaa42e92f2a8d554c7ffdb3920b6f7aa07caa63ffe92a96ce4ad50325530c010b4487ffc162217110b4b82925e5121656ce54c33d47ba21fff7c54b52a43fcedcc905b7752a63ffec4a90b4bb3884197dc4a9d2a4ada242cadf8a98b4487ffc16920cb7306f8816410ed))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16ef5aec87ebc2bde1eb304dc85e1415ea3dd10f3b87cb53de2b688daecc335593d2644acaecc3295beb285d90473bcd630bb316894cec87d24142ef6e8ccecc7ffd23b209670feb832dc3d6e0bb77c8cb146323b30ca560ec858fdacb1c1d9865287ffdddb20d1f044f87a7d6cb1eed9865287ffd61b2d6d904e1ad9643e7dd6d98fffb3364167e08bf054b82dbc123e1fff0f8ca4b643f3e0ca504dc87ffc7ba20cf754f4a7fa325b30ca50fff83354d1a21785766cace44179e1eb9566c7b3662d72acd99394ab46399b30ca540ac83295ecb20ca5526c827bd6cb1a4d9fc6c8e92526d2da58fc6cc32943e5a172d446c8217c2cbe09b97f8c623663b7ed8496d2c6c3663ffe17fd04cb85c7c2d7e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa89065287ffdafb20ab10bc48359c16ae08b70b5b876dd6cb1d7d98544832943c261fff4aec82114148a1e450ef385f9c2bae160f0ad7876bc12de0d6f0bb787dbc15de) (ReplayFast.packedGroup 0 0xca50fffa00e417520ce70bab8303c171e084f0f27ad9630073))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = true) (b22 : f 22 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 33, 45, 79, 90, 113, 120, 169, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 16 ||| neg 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 33 ||| 2 ^ 45 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h33 : (2 ^ 33 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h33, h45, h79, h90, h113, h120, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 33/2=16 by decide, show 33%2=1 by decide] at ek; simp [b16] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R2.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (15, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 15 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b39 b45 b56 b60 b84 b96 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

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

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R1.H2 := by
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
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed33Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 56 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 56) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 56)) (b56 : f 56 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [112] := by
    by_contra hno
    have : (pos 56).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 112).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek

end Packed33Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L3Proof : Packed33Bank.R0.H2 := by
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
  have result := Packed33Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L3Data.link m sz extraU0 extraU1)
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b56


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main (Packed33Bank.R2.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof) Packed33Bank.L3Proof)
