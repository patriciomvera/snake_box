import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(59,false,true),(61,true,true),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(59,false,false),(61,true,true),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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

end Packed34Bank.R0


namespace Packed34Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(7,false,true),(59,false,true),(61,true,true),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(7,false,false),(59,false,true),(61,true,true),(31,true,true),(31,false,true),(55,true,true),(41,true,false),(41,false,false),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R1

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 118482109776551452418818180) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565))) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517)))) (.fork (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (leaf 43433863536647) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 81605370723237347941498886) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 88520417976457) (leaf 120899075936032527735685256))) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 48932092846103)))) (.fork (.fork (leaf 48929945329673) (.fork (leaf 48932092846101) (leaf 48932092846089))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127550160291368085293949090))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 31338833174537))) (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 103915460010125)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 96218744414351)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))))) (.fork (.fork (.fork (.fork (leaf 64325255864341) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573461) (leaf 134702859460773))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322663) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736)))))) (.fork (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))) (.fork (.fork (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56629748359175) (.fork (leaf 56630151012359) (leaf 98531217821732469624815622)))) (.fork (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 57730333745221)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 128107132035271))) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 50033081294923))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 42336231399437)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 112713566560397) (.fork (leaf 121510062301381) (leaf 130306155323589)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031))) (.fork (leaf 61028197556239) (.fork (leaf 61029271330887) (leaf 61029271330831)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))))) (.fork (.fork (.fork (leaf 122609573945487) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62128917192783) (leaf 62128917192781))) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449))) (.fork (leaf 140244250521373594172883144) (.fork (leaf 140848787191137255437123730) (leaf 135804250415303)))) (.fork (.fork (leaf 135804116164807) (.fork (leaf 135804653068487) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601379020) (leaf 143871470702081848601378972))) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538517150)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385))) (.fork (leaf 53332690018337) (.fork (leaf 53332555800657) (leaf 53332555800609)))) (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))))) (.fork (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147497805479605312215908520))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))))) (.fork (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 68727329300533) (.fork (leaf 112434528969722038816768052) (leaf 139104933028069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528306077785)))) (.fork (.fork (leaf 66528305946681) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 136905775456441) (.fork (leaf 136904835801273) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833435) (.fork (leaf 8255332443) (leaf 8255332411))) (.fork (leaf 17114833147) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 16846315739) (.fork (leaf 16846250203) (leaf 16846119099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243663455))) (.fork (leaf 69827243532351) (.fork (leaf 140204578889967) (leaf 140204578889919)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4227337))) (.fork (leaf 4260105) (.fork (leaf 4276489) (leaf 4309257))))) (.fork (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (.fork (leaf 4276537) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))) (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4227417) (leaf 4260185)))) (.fork (.fork (leaf 4276569) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4260201))))) (.fork (.fork (.fork (leaf 4276585) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276599) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4325757))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4555191) (leaf 4456895)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4440531))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))))) (.fork (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 13825630286))) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))))) (.fork (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 113261241024556) (leaf 116559775957036)))) (.fork (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494)))))) (.fork (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 12080341044))))) (.fork (.fork (.fork (leaf 14698315828) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))) (.fork (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 113263388508236))) (.fork (leaf 116561923440716) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 16309125196) (leaf 116562057658446))) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14227824724))) (.fork (leaf 14698578004) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 1925211) (leaf 1925339))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (.fork (leaf 1925235) (leaf 118482109776547054372307076))) (.fork (leaf 42334217707533) (.fork (leaf 112711552966797) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 122109330011298504530632850) (leaf 118209782145159))) (.fork (leaf 2080595979) (.fork (leaf 6107160603) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 88521357615255) (.fork (leaf 125736550106432867944038544) (leaf 55528894341157))) (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 103915460059277)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 127008023044231) (leaf 57730333745223))) (.fork (leaf 119311039013063) (.fork (leaf 119311039013061) (leaf 59929625468997)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912724033677) (.fork (leaf 140244250521373594172883088) (leaf 140244250521373594172850320))) (.fork (leaf 69825498701855) (.fork (leaf 146289027247455171178430628) (leaf 66528037642313)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478))) (.fork (leaf 139104664461493) (.fork (leaf 136905775554777) (leaf 8389615731))))) (.fork (.fork (.fork (leaf 4309293) (.fork (leaf 4292975) (leaf 4456865))) (.fork (leaf 4440541) (.fork (leaf 4440549) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))))) (.fork (.fork (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 120295719893927177397289094) (leaf 10537361555))) (.fork (leaf 22542605918217) (.fork (leaf 33538124849165) (leaf 131404458746027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65425170161703) (.fork (leaf 106115288719513) (leaf 128107668971721))) (.fork (leaf 113813078204559) (.fork (leaf 53332287299617) (leaf 15772459235)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 128108608643271) (leaf 147498100659037338362216616))) (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 139105067180253) (leaf 140204578889951))) (.fork (leaf 4292877) (.fork (leaf 4243755) (leaf 4243763)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4473321) (leaf 4555241))) (.fork (leaf 4407799) (.fork (leaf 16643981323) (leaf 16644137080)))))) (.fork (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 136349643374616) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 136350717116456) (.fork (leaf 136350985551916) (leaf 136351119769646))) (.fork (leaf 136351522422836) (.fork (leaf 136351656640566) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 136352864600136) (.fork (leaf 136353133035596) (leaf 136353267253326)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x46e006e87d741eb80eba1b5d82d700d743aba0d5c055d0caee095c015d0f2e83970197434bb052e012e8717418b808bbc30b810ba005d0fce07ce81e761b9c0b9d01ce87670367702ce0cce8267403383d3a0e9d81a706a74153a029c1c9df064e024e862741138013a1f1d83c701c74363a0b1c031dc3a381a3a051d0c8e048e804761e1c0e1d030e868702877808707074183a041c181d040ec00383fda0fed03f60df6e0bec03ed0ef6837b017b433db04f600f687bb41dd80ddbf0d76057680bb439d819da04ed863b023b401da1f6c0f6dc0ed836da0b6d01b60eb6835b6056c196d04b6805b079b7839b019b434da0a6c026d0e36c18d808da186d04360036e1fac0fad03d686eb02eb4075b0ed606d6816b43358135be01ac1ead075681ab06ab4155b01560e56832b40958315b822b002b43e5a0f2c072d0d96c1658065a1d2d06960296f0c960496804b43c581c5a062d868b028b4045a1c2c0c2dc0858305a082d00160fe683f3607cc1bcd05e680f307737f06e602e6867341398039a1ecd83b301b34359a0acc02cd0e66e0ccc04cd0c668233003343e9b07a603a686d341698069bc3a981a9a054d0ca604a6805361e4c0e4d032686930293701260e26831340898309a084d801307e341f1a078c1b8df05c601c6876341b180b1a198d8263006343d1a0e8c068dc3518151a028d0e46064681236188c088d004687c303c3781c306c34161a030c1d0d0686c0a18321a090d00860f06e0e0c060d0d06828300834381b060602068203400183febf07fa03fa86fd417e807ea1df5837d017d433ea09f401f5c3de81dea06f50d7a057a80bd61cf40cf5027a863d023d7803d07dd41eea07741b7505bac06e83aea0d7502ba0cbae097401750f3a839d019d434eb053a013a871d418e808ebe18740875003a87ed03ed40f6b0dda05da80ed43b681b6b816d066d4136a01b41eb5075ac0d68356a0ab5015a0e5af065a025a862d41168016a1f3583cd01cd4366a0b340335c3a681a6a05350c9a049a804d61e340e35031a868d028d7f808d070d4186a04341835041ac00683faa0fd503ea0dea82f5701ea0eea837540ba833aa09d5807507b541daa06d41ad5e0ad402d50e6a83350135431ab046a006a87d541ea80eab86d502d5406aa1d540d5502aac32a812aa01550f2a072af81950695414aa02541c55062ac08a830aa0855002a0fcae0f9407950dca82e500e543b2b06ca02ca866541328032bc3d281d2a06950d4a054a80a561c940c95024a862502257004a0f8a83c540e28362a0b1580c5074541a2a05141915f8245004543c2a0e1406150d0ac1428042a1c15060a020ae18140815000a87f903f940fcb0df205f280f943bc81bcbc0bc833ca09e500f20f7283b9606e41ae5057280b907397067202728639411c801ca1f6583d901d9436ca0b640365f0eb206b28159432c812ca01658799039940cca1a640a65c04c838ca0c6502320c328219600641fa507d281e906e9782e900e943b4a0da405a50cd2c1348034a1ea507520352e1aa40aa50152872903294094b0c520452802943e481e4bf81c906c94164a03241d250692c0a48324a092500920f12e0e2406250d12828900894384b06120212860941048004bc3f881f8a07c50de205e280f161dc40dc502e286710271700e20f6283b140d88358a0ac580b107314198a04c418c5f0462006287d141e880e8a1b4582d100d143a8a0d440545c3288128a01450f220722819161a440a450122871103117811106114108a00441f8507c2c0f08370a0b8501c20ec2e0d8405850cc28261006143d0b0742034286a141508050bf0e420642812143108110a008587c103c140e0a1b040b05c06083a0a0d0502820c828241601041e050702818106817828100814380a0c0404050402c00083ff20ff903fc0dfce0bf803f90efc837e017e433f304fc00fc87be41df00df3e1af80af9017c873e033e409f30c7c047c803e43ef01ef381de06de416f203781d7906bcc0af032f2097900bc0f3cf073c033c869e414f004f21c79831e011e430f208780079c3f701f7207b90ddc05dc80ee61db80db902dc866e026e7fc03703d720eb9035c0d5c82ae602b81cb9065c812e062e41173802e07ce41e7207381b39059cc06703a720d39029c0c9cf049c009c878e41c700c721a39828e008e438720c380439c3070107200390fec07ec81f661bd80bd901ec877603767c0bb033b209d900ec0f6c83b6606d81ad9056c80b607367066c026c8636411b001b21f5983d601d6436b20b580359e1d580d5902ac86560256402b30f2c072c8196434b014b380960716418b204581859042cc00b03f320f9903cc0dccfc173007321d9906cc02cc86666099801990f4c83a601a670d4c054c80a6439301932049986260226401321f180f19e07181b19058c80c6074641a33028c0c8c8246402303c3383860186434320a1802190e0cc183008321819040c000cf87fa03fa40fd21be80be901f4c3bd01bd205e90cf404f4e01e81ee9077481ba06ba415d301740e74833a409d031d3c11d001d21f6907b403b486da60b6803690eb4835a015a70cb404b4805a43cd01cd20669869a029a404d21c680c69fc08d030d2086900340fd483ea607a81ba905d480ea076a706d402d4866a4135003521ea983aa01aa435520aa802a9e1ca80ca90254862a022a401530f94079481ca43650165380ca074a41a52052819290494c02503c520e2903140d14f828a008a438520c2804290c14c105000521fc907e403e4e1bc80bc901e48772037240b930ce404e4807243d901d93c0d9035920ac901640e648332604c818c90464803207d2707a403a486d24169006921d49835201524329209480149f8792039240c921a480a490124c3890189204490c240424e00481f8907c481e206e24171301c40ec4836240b103313c131003121e890744034486a260a8802890e448322012270c440444802243e101e12070986c202c2406121d080d09f02840c848242402103c120e09818206824141202081c09c18100812080900040ff883fc607f01bf105f880fc077c7837c017c433e209f001f10f78c1de00de21af105780178e1cf00cf10278863c023c401e30fb807b881dc436e016e3fc06e03ae20d7102b80cb8825c601701e710738819c069c414e3809c071c418e2047018710438c00e03f620fb103d80dd8f05d801d8876c41b600b6219b1826c006c43d620eb006b1c3560156202b10e580658812c618b008b1005887cc03cc7c0e6036620b3101980e98834c6053019310498804c078c707180318868c4146004621c31830c010c4306208300031e1fd00fd103e886f402f4407a30ee806e88174433a013a3807407b441da206d01ad10568c05a039a20cd102680c68fc11a001a21f5107a803a886d460b5003510ea88354015470ca804a8805443ca01ca2065186940294404a21c500c51e045018510428801407e441f2303c80dc882e4407203b238364016443322099001910f48c1d200d221a9105480148f8724032440922189008910048c3e201e2207110d880588e03101d110688814406444122300880f08838440c203423c142004221c11060802088204600101fe107f081f806f8705f001f0877841bc00bc219e18278007843dc20ee006e1fc35c015c202e10e7006708138618e008e1007087d803d8703b00db082d8406c03ac20d6181580658412c201601e61e0e6006610d3082980098438c3063002308618410c000c387e803e840f421ba00ba101d0c3b401b4205a10cd004d0f806807a841d4206a01aa10550c054039420ca102500c50e08a000a10f9083c801c84364305900190874841a400a43c3240124201210f100710818861a200a21011087080308702100c108208400403f820fc181f006f04178203c01dc1f837001704338209c001c10f60c1d800d821ac105600160e1cc00cc1026086300230401830fa007a081d0436801683c06803a820d4102a00ca08250601401e41072081900690705200120871041880088218418210001043f020f800781f0dc005c080e043b001b02058186600260403021e800e81c0d0035020a8101400e4083206048018810440802007c0783c001c0436020b0003010e80c1a000a02190104800080e1e000e01030086800280404030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbb043d859ec10760a3b059d87f6c110e1da70aa0830cc2e120a750bd24c9a6681238209134c7fcc3a16080b05858596c2b3627509434c3004450216289034c7fcc13013fa98624820a414c21fbb041d822ea57530c010bde8808415e2083b0f5d8289c3c7615fd063d8291c2e0608290430827324d5315331904878cc2c6615930ea9821ca595320b1056d4d2a610521fbb0b3d820ec16760ba70ed38ce225e53080105de82ce43a720b7d04c088ca62b363d2985858742a5a531e3b0fd38c8224a5317891c94c2c242e122c809894c208c16f921298fdd859ec10760b3b05d38769c64121f530b19488a62c520829061485e243a1216689c14c7de43c0a30299f78830aa40531f890b344ff261016165a97e4c56ac3b56080b05058596c2d36275091e4c29242cba082896e4c54746b9309310b7849726123a39c9863882bc2539308010f8c87ad410d60a6b04058782c3fe60a2b0a7c88b263ac20ae104c04b3265e921f790415828ac10161e0b054d8256c4ea12f4984008d5244ea20a9b0acd8202c1616082b0e858b9226a9308010b2d8256c10161e0b0ff9828ac5c9309810fa0853e24c93080b058d4e9261016150b054d8556c4ea13c498fc4820a258931dd90aec891262bfa38498fdc855025093166b05098542c2ab53f898fed858ec10761e3b0b5387e9c671332090b1948e26180217bd18c4857f43f420a2714c4cab4410513189860085ef46e12095d0bfc88cc42bfa0bd90f41855043fb6163b041d878ec2d4e1fa71844cc8243c6520898aa0820c42cd12f098618822126e13095d199849c2616c216e104c04ac26641217749984c2ef410d60c6b04058282c15361e8b059582df417a20ba30e824b8262ab636098f5a8542c2cd53a098b3487ec443a132098a9985fcc17e608729604c23642e4934099c408789a48132ef10a8d4e0262f7a15fd18388ffc24013083b055d4ffc62c5217bd0afe8fdc42c4e1e2705d8828ec3c7617710e83855ec2c6217051b684c7c618a6156490f8c596c14253ef1850582caa5de30a0b0b4d4dbc62bb21dd91db84ebc677a215409578c78ec3c4d32f18b1482aec2d76083b051d879ec2c0e1669046a8221241e3085305be4fdc6180217bd0f6c8276476e3154115b8c57f466e31d3b059d8549a7ae30c010b1487b8c167a1ef904fd857ec3bf6083b051d878ec3fb608bb0f3d8541c3e761f7b0f5d82b1c5b62154105d88fec260e30abb1038c20ec144d3fb18bb882bc4796216310498859a43a3a0b890576829825b630c010b1487b8c167a0c3116c885dc42de20a21063887ec43a3a166904d68235415d13cb18b1485dc4198a1631051a859a251630a0105e84c2c63d7616f09058c2df47e63080b054d4bcc63fe6080b0f8549cc63c0a0905043182f42666322d1131848cc61802162905138789c2a4e083b0f1d82cec15761fbb0abd874ec406126318600858a413f61dfb05fd820ec3c76153b0fed879ec3d760a7b1018c550410520c290be08c7424fa309fb05fc4ef463fb62bd1841d827ea67a3090505098f74616560a0b0f2d4d7462cd20a050ebd854ec180d31d18e848864243a316290f3d8541c6da31669051a85d1275a30a271568c20ec3f7532d1841d8541a45a309fb1da08b34610761e7a9a68c76e42bf924d185138789c10761e3b0fdd855ec5ea308291ba8c2e242cd12751902882ef276a3156305be4ad463f7215fc99a8c5ef42e4615230afe4b54610020bbd0fa685d346ca20c4304c087fd416f92e518f0e8ba026ca30bbd0ff98742c10160b0b0fb58596c2b36174d06098284c18860c0305be4814618260a130ab18768c16f927918adc82fe277230abb15c8c20ec3fb5339185de8570c2f860b7c96c8c58a418621e210bb8874243f62166890c8c59a4183217709748c28a412661d5d05ae826f2552315a305be4ca4610020bbd04c8856445c0209c516b08af8413021ff306058582c3a16080b05058782c16161dcb041587dac2cb61fcb0bb582b2c2b3633611bb08307414460c130509880443f7a0c0305018cb0439f208f90ef285a342ec61eb89008c2ef416fa0a43047c853e43fca0ad895f0c2004177a09910ac88b8045ac209810ff98582c3a16080b0f0582c2c12d61f6b0b2d82b2c2b363361060e8288c18260a131b6082e8c6ec20b7d062183034658137618514824cc11660cb306544cd86145209bf052f832a25ac3080105de823d419ea179f0eef8d0046582080b0fb54d986180228610614831ec14f61e3b0a9d87aec2c8e16f1041085f3250c30c010be0828847f4316f11a1085f326f430c010b1485ef4167a08290fdd831ec14f6167b041d878ec2a760b3b0fed8771c104e0a270f5d82fec3b4e15410bfc82fe43f820bd90b7885dc42bfa0ac30b61856742c661e190b7682fcc3a792b218b1485bc415e21e311690c76c42cd1352186008a88410520c7b053d878ec2a761ebb0b2382bc42f420bcc9510c30043b4208611e10c2bc4179a34218f5d890863c760a469c10c5ef43a461e230afe4808618020abb0fdd82bc43b4208289de0c7f6c2c76083b0f1d82aec3f76157b12e0c20a4185216290b7882bc419d20c190b344db06103a086305094eb062a3a0a0d0be64cb06183a0a2305a64f306180217bd1b20820ec3fb61e7b051385504768217f91ba0c2c8c124615fc9da0c30042c521dfb05fd878ec2a761ebb053d820a418521da105c485dc419d216689b20c30043f7609fb041485fe43df209230fd08e1042a8124418a9d82fea708317bd0fed874ec10760b3b04fd8549c2ff20b230afe4ae0614621709061485ef43f76087b041d828ec144e1f3b0afe824343c412e818600858a415e216f10bd8821c445030a310f188b2062a8216690b1d8e2063c76157a9440c5ef415761ebb041d878ec144e1dfb0bfc87be42e8617230afe4f4062f7a1533065187a8c190a0bae9480c30042c521e5104a885dc25c030801051487b3c2b9e0c2f04c0888061952160b1600c782c159534018400828a43fe608cb04c0878fc1951) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16a70ad3820ec2a761fdb05fd8a0d667321540981ac20ec3c7609fb0b1d8789c2ff23bd58aa082f642bf933d584c2831d42ee13dd58ec882cda5bab0a270afe4d756107616a692eac97642ee139d585e287f142a5d31d58ec88264415ed3ed5844a854542eed36d5844d8542c2ab62124956ac56e42a8132d5840082ef4137a1e6d0bd18204c3cb60a0b0ab5877ac165a08ad0ffe89d562d82080c9daac5cd4126a176499aac2ef43b861fc305be82a6c10160b1b0b2d8849413c62d149f2ac20043e623f8504c0833843ae12a558fed830ec10760a3b05038741c48ab168504da8231250ab08010eb8823a43e92174106084de5610020bbd0bb18558c16c609e31352833bc16fa1fc30bfe87b7416e61dbf0b9a824d43aaa15550f2a876443ba20a251bf2828042b3e0ab918f84e256137a0c3d0b36822b42bd61deb0bf58202c1416150b046587e6c2fb622c4968ac2ef43f860b7d054d8202c2bd61edd0ede859346c2b09bd0b3682cb2742b0a29046587b74137a0c3d0b36832a4165a0b690bf582dcc2a1617da9ff2c584414020a109bf2c26e43faa0bf919c287d1267cb0801051482ef4119617a304098796c141609cb0ab5877ac3dba09bd0ede832b4187a164d0ffe832a43aaa08e91272c2704101938e58b758206c1536082d1c624fd9610020a2905de82c6c2e361f1b044d8202c14161e0b0a8587fcc119616eb040d82a6c17b6085b0fc58556c105a33910ab88e3141682156304f1826042c4617210bfe85db4187a0ca9194282da416e53ba5840082ef43b861fc305be82a6c2b36080b05858762c3a1609710ab882d046d4b156104c049a96177a156304f182df43ffa3ca58f6e832b2594b08cb1a52c32a4494b0c3d1c52c7b74137928a5851482ef4187a166d065482b2c3c161e9b05be87ff4464b1edd05964f49614523e25061e832a41196292584058c4962cb621258bd18204a7c4b09bd0e96854b4102608ed1512cfc142cb532258aaa82412444b0bbd040982ff416fa17831fe28a3e4181626c50b054ff1612662dc5060d8282c199623c519e2c25cc137923c58514830f45d892dc5851487db419da082d061e827ac2a1616cb1762c32a42ed231189362c282c3c160c1b0f758d862458b0a2906548ca143aaa24c59222876f2718b238505de4a31610020a2905de87fcc119616eb040d8a3e41302082d18c285c842eda1e5b04ad87db4187a0a0b0f058558c650a0ca905ed8786c16fa1dbd0eaa8568c16e60c93062e49116177a09e305b982b4c2ffa16229fc2c200414521f3106588dee2770b1d6d15c2c57741379338595e88541a470b1f6d040985e0c17fa0b7c92c2c212c16161d5b18c2c2ef418260a130ab18aa426d0b0a290ede8ea163ad215c89542c231419dd328585148232c790b15dd06544b216139a17cd05868270c182621190b2d48216640a1d709f82c202c10352f058b14855043fb6163b041d878ec3f76157b1682c80a410513505851282d924a0b0c010b148211c2c8e083b0a9d87f6c3cf60a7b17a885502540b21990ff94c8162a4209709102c20043fe60981174c854844df138058600858342f8220058be6830a45ff316470a9d829ea4ff30a151dfcc86644a712bf995c88550267f309730ede48fe6171a15409efcc2c6c1136080b0a8582a6c2ab6377898fcc8b24100121f986548fbe658021e9a977cc758c552136f98432858924df309710ead82c2c109532f984008258411c20980967cc2d1c14760c46927ccdd442a8138f996688976251f308010fb08798413013f79864c85a642cd1377999c88ba624ef30a3b043d4ede62c0e0a3b0afd4cde6179a2e790af64f5e61636080b054d8f0644771397984e48a5e63c160b4a98bcc7a343dda0bcd173cc8ba43e8d36798efd82fe24cf3095d04cc8a9e66a423a58993cc226c44f3150b0aad8ba6258f30b0906144d1e618320828923cc27242bd215bc943cc30042ff20bf90aec82ee42a8137b9865485d4413013bb9860085a441622154091dcc2ef43e36089b0f058542c1456155b155c4c6e6177a178b04258782c16160a2b0ead8aae629f21cf905098304c148634b9850182df24973084b119c4e2e610020a29054d87a6c2b36080b0f0582c2c3b160acb0e8588ce62ae21d710fa88334457d12539840082ef43fe60a9b174c8256c3c160a2b0e7c853e42ab21d5904c08f0e62e720b7c961cc2c6c1136080b0a8582a6c2ab620399e0c8ba627fb30ca90504857226fb3158d0af649f66145216290e98821c43c8a16690eea879a4195125d99e6c858a273b316291a6c85ec42b1a15ed0fa38231c10760a3b055d825ec5d023cd9854c87a642cd134d98600858a46ab22e81054c87a6450d216690f3d855ec10761e3b0ea3858ec2f5a2d598b06855026ab30c01055d85aec10760a3b0fed82d1c2a82160d051885eb274b30c011de08d9842a81225985148596c3cb6080b05058232c1396259906548574411d12f99860085f0418423b998f42821d4150933998f6c85fe24733080b0ec5875c25b330c7104624d6663dba1dbc92ccc28a41632171906544c6661196219984058596c5d331fa305094da6614261cf91d4cc256c3c160a2a994cc5a8465812299852a825643d6a34998435829ac10161e0b054d828ac78321f78978cc2f4c4bd2095a938cc28a43a56086b048287ad4100a09d50a95832a42a1616ca948cc202c10d53119862e876f24233080b0b758206c6c33082d0fb64986610160a0b0f1582cac443308050f024f066177a0bc318944d0662ff21df905e2859e250330a0b0ef54c0661636171b04058282c2dd61deb0616822b257d30ca905988260247d32649054d4f7a616363a49044d4d7a62eaa0ae892f4c782c3db539e98bee821b253d3155b18f4c542c113521e98f0587c6a7dd31f790590873e26dd308d50b4249ba6184a17f89d74c202c11561e449974c5f3445d3083b04234f3a64d5232090f1982e4c3ddd38e98600858a42f7a15330e8982c4c3e26151f05cf8f5a41052252906144f5a61802) (ReplayFast.packedGroup 6 0xad10b2d8202c594928a38eaa82dca6147080105de823a4195a1603127249c8e1002222305de4ac8e2b7a0c3d1de148c8e177a09e5054a832543a2a1f15057b82f3c113e17ef18fc853e439f20b390bac82df264470b1d0b4e4888e2ec60a450fb68250c2d420a8c9c11c27642ff128238f298574a60470a870b43820ec147615870bd38ac227787165b11c18cf0e1016328491e1cce4417a60cb518c24d70e7a8608711721824744e8616f10f4c8dd0c798631431f1a82f347582098d1f864f30e180208470623820ec14761fdb0ffd8581c2a821ed918414dd0e6686162893a1c58a41262163119a1c29fc12be16689ea1c75fc3abe1fbf0b5f8e50e4bb22dc894a1c54742de131439f21829742d7d3e43852e8b90e157e15bf0b2f8e90e4bb22e509521c30043cf6157b041d878ec13f6163b141a4e10e6606095d0ebb831c43ded3f8385de8568c481a0a1293c1c7b7447053b8392cc856f257071da310814ce0e2c4a172491c1c596c2ab6080b0a858232c113625990ede4c60e6b320bbd058d8226c1016150b054d8556c16fa1fc30ed185f8a59071edd0bd1876f453d217e29441c5b146da930838b14854cc18e2091d0b78831d4110a085505024cc0e2d7e0c710ab74f40e3c5608ab0ffc859124a070b7512ec820cc620735d50f3d4840e3f860a129f01c5bfc54052e038b5a896645a7a0c129d01c592415c92a03860085ef475da24f51c0685504173a1fdb061d858ec1276083b051d878ec2a7609fb0ac38331c194e16a704c38231c178e157b0aa387e9c2b8e17f905fc8cdd47ee216d904ec858e4198617b90ac182b0c2d862fbd1dbe85fb4103a08f10578824c412be25d89dbec58a444fa357d1b5e8217c52fa083e9abec58a413be177f14becc8244bb217710498858c43e0a0a2d0b3485dd412320bec913ec31b415fe1ee3059e8daf410be25d90bb882bc412622ebc97dec58a43dc60b3d04478c8244bb217710578824c42c621f050516859a42eea091905f68baf614ba1d1c9b5ec54cc597a09310bb882dd44bb231f504194b2f62c52153305168a9746a7a0ab30f59833542fe625d90bba878d4163a0919050c876727a7b080b0aa54b4f67f9208ca9a9ece0f418da343d0b378257c2d8a1763131e8d8f66daa3598931ec7b8c167a1d190f8c82bc411ee095d0e8e4d0f66412179304194e0f62c5215331bae8df74142e335d054b4df7616be2f5d05de8c57479ba2add05be8bb742bda091d0ad18204c2fc616c50fe1855ba5dbb0b6f0fdf85b143b460812956ec2a6c10160b1b12f64f376177a16b512cc8204c18260acb05fe8782c3d360b7c97aece5745239375d8b14854cc106e08b719aec21cc4bb22c4d0bb8854f44abb16310b344e57662ba15a31fce4c5762cb6155b04058542c1196089b12cc897b254bb0a2904998757416ba175d046f831fc2d7a25d91b7a82d442ee13f9d948e82d7c6b3a1ed7045b85b142bda091d050987f0c3a6d359d85de8f2743a3216b512cc85dc4142608cb05a887f0c3ffa080b1e8e857ac79493c9d85de897b41636171b04058282c2dd60c5b0ef5830b47dda16c5050987f0c3ffa23251e8ec7efc157e091d0af64947610160b1b1acc4a476177a0b7d054d85a6c3d36080b05058782c1636158b06558296c1596092b05af87fe46fda17630f6b875bc4b3235989bf6c20047dda16c512f682c64166a2599042282c04136125ed8ade876f43fba1edd10c687efa7ddb15330b3787d8c19e608729d76c30042c5217bd0a998237419ba0add0fd98765c136e164f0faf824fc17fe1da90b598e73413f615fb0efd82fec5a1a083b051d878ec2a7609a30fed82eec3ff61507054387d1c3b8e1f3b0b0382a9c158e15a70aa08750418621ed9047885dc42fda1d1905ba82ed418ea09990442877dc140a2c2d124688f343bfa284d04418320c123a0b9d0419878842b7e0c091296892b412c6171d05f6492b610020bbd040985f8c196a1dc305be82a6c2b36080b05858552c3a161ec90ae4874841301252d840082ef42cb6095b04058782c3fe60a9b06758260416fa0b610ee1822342e992c2d8bde8298c2b5a3f0d0f10876e4198a1f430461820cc2f261ea50ece833943c9123cd8f7182cf4491a1d1d052e8a132739b0c010bde85fe417f233751fb887b642c7217b9066185b0c158608ef0aa08267c2d8a1ed5061d828ec2f7608c705e382fb43afe1fed0bb18853412620a7f0bd18204c2cb6080b0f15822ac43e9214d8bb8826643c921d9c9b26c300415761ebb041d878ec3fb61dfb141a4b1362f7a248d10c68330c17f1284d860085ef42efa09d91c2085fe42a821dfb05fd8b43418621e3b0a9d8220c3d7615a70bb88c63616ea1e3290c6c30042f7a3f0d124685fe417f21ed90b618550417da0c3b051d8231a491b1ee30afd8b43414761f270f314fc362f7a3f710afe85fe4761b2bd105134ac361636165b04de859b410252d0d8600827ec2bf61dfb041d828ec3c761fdb0b0387aec2a820c310f6c8cf52641b0bbd04098558c3dba0b7d1206c5ff416e5380d860085ef42a6624f50aa087f6c107609fb065385a9c2ff20bf91fb885b6413b20ac31fc4828cc63eb1eb30bc9487d63ff20c449f7ac30b4101616ea9b7ac2ef41636171b04058282c15361deb05be8768c115924f58b14854cc18621ed90bfc857ec5aea0a3b05ca821542c0e088499bac5fe417f21db91fb84b5d6180209fb0efd820ec3c761fdb0f3d87aec52692e7599c885f0c1536080b04b5857ac44eb080d05964f1d616ea1632963ac58ec3a761e3b059d8c6d250eb1d9105ef4c1d6180209110ec8822442cbe15bf0bdf87c5c676b154111dac7f6c2c761d3b041d878ec167616a718dac7e9c2a4e3ab49f5acce4410ba0a9b1324876f2756b17bd0a998fe2464120b530aa9878cc496b15fd1c5ac564c10e528b58bde854cc3b8e0a2705d387a742bfa32090aa98276410e617f90ac982fec3c6639358a9d8569a526b154112ec830c42ee13e35860085ef42a661d13058987ebc1466))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6e92ddc7b642bb2152f04378295412093ebb8bde876e4417615fd05a28289c6326083b0bf982b54746534bb8bde827ec7496083b05a98b75241770c010bde856e43b7215410afe820c4144e20090bb84f4ee13aa0be50b4485d924a770ac30afe4e4ee2f7a1e7b0abd82dec10761e3b059d85a9c3c4e086710f94c8ee100209e50e8a85b3c13aa16890bb287fa411420ab8901dc2ef416fa1623054d8202c2f353bdb849e859a257b70c95163a4cf6e3dba09bd0ede87f74187a0b9d10e58adcc105e0c25176d4fb6e3be60872976dc325479b63dd5143a88b6c39fe3074916dc76442b1d3cdb9c6d8253c3a9e1f4f19ad4e36e2f7a15330e7f8ad6c3dfa0b130f2b829dc4de6344a95adc53fc66b70c010bde854cc40b60859052c8583c151e2d4b0bfc8554c13f615fb05fd820ec1476153b05d38581c2b4e08731904833543c66177306424816e2c520bbd0a998fc6c172a08550f0b828dc18be1f2f0b2f8ae2c6d36158305be82ff42ffa08131fe4895aa6d370c011c4d82e84171a1da105fc827ec107616c70ee38c88a71370c011fb88b7ac70822e729f8dc30042c5217bd0a998eeac7bd616f50f7a857d4162e153705ef8210415fa1dcd04238291c3c8e083b0f1d82cec3cf616fb0ee382e9c3d760b870bfd89764153a320905fc87d4c2aa616790439833542eea0b45051a8f52a7bd7099712f54b7ae2ff23b790442497ae2d6e35131f758ae2a63d70ac70f1d877ea7dd70c0105de854cc50d62e6b0ac087b642ff209fb05fd820ec2a760ba70ad38c8243c66089312b58202c2cb6081305fe82df42b063f0d16b5c564c2aa6087292b5c28a4119633e5065485e8c16d23f329735c28a42c5217a304098596c101608cb0654879a42cd20c010ed88ced250d70c011d258fe242ff20bf90f6c82e842a813bab860082ef42f7a0caf04f385b5c476a282b0e988ecac749617f905fc858e41742154105ec8e2ac1016165b040982ff416fa15831fa54e2ae2f7a1e2b045587fe4148a0c730a978c64c69a13b2b840083004145217bd0a9982d4c2aa63125040587fcc119633e5065487b4418e6098104398c64c12420ba70afe8550410760bd904fd85fe2505725cb0aa98a4942a660c7319f2821cc16a20ba70433820ec16760abb05bd897524b973a4b1fc485fe445960bf890e5c28a410c608130b2d8202c11960ca90ae88cf9245970c010bde8adcc4de6152f0edc856e42a820bd91fa5c57f45e970a2718c9820ec2fe616a70b194cd2e10ce0b3b05bd4f52e4f16166896a5c30042f7a0859062c82a3c129e1d4f0fa7857e4192a3a4a9325c74f43d393a4b84fd88e8c17f5324b8f5d8db8c3c761db91b3c4d12e2f7a15330e898f8d42dde0a330adc8569c48820bf893c5c97642c62177095c5c200414520bbd1b1e82e74624a080b0ff98232c3dba09bd061e8cf9419520b690f688a2cc13020b7d04908560c509a3f0c9245c200414520bbd0ab18278c70160b1b0b8d8226c10160a0b0a8587fcc119615cb054d877ac17b61f8b0aad82df44d4a1edd04688fe1415a23f8304c0855c4195228a5049a874843fd1380b85de8cfcc16fa1ffd0bfe8bbcc101615eb0b2d87b747ac533f3854d87a6c10161e0b05658c8cc42c638a494f9c28ec29f6151890f9c57f464123ee29779ce8543dba38949379c28a4177a1edd1bb98202c11961e2b0455832a43ff232d50eaa8291451661f8305be4ddce2bd6165b0bd18f58a56e72925054d4cdce3d620a8d0fb64f5ce2f7a0abb0f5d820ec3c760a2705d38269c4d5215fc9739c30c42a8136738a8e899e24ce72b1316e44e9ce163627330ede4c9ce2b7a1dbd061e8f21258e70c010bde8eb042f9a0bcd0afe858342f1a154097d9c30046d66295305318283413b217f91c20857ec2ff60a3b059d82d1c3c8e086d0ee6854c447f136b38edc82d4c3b1a0bf9054e827ec7967083b0ee34b2ce14c609d90bfc8ede4190928b385de82ff42ffa3f33840982dcc62c61e5a9399c24cc2cb63f929599c2d4c2bf933338ec6857f2466735d310294f4ce726a16469699cf0645f260a9b0f4d8566c10161e0b05858762c15961d0b13c94e8ce2b0e17749519cfd9412e132339a19828a24467087319048254c2c65343386588ee141951383385de824cc2a660b1b0b2d8204c17fa097305be831cc3b7a158305ce8ce4c52a535d3851482ef412660a9b0b4d87a6c2b36080b05058782c16161f0b0ec587b2c1636179b0b2d8306c15961eeb0e858204c105a0bfd04b9855cc2c4609bd0ede85e0c187a1f6d06548954e3e623f85142a4a54e2f7a15fd1f868c78c144d2e539f2a8ee926ca716290a9985e5410aa09cf15898f80c2b720bf919c285d1270a71fc30ee182df260a70a3b05a34814e2cb622629fc9c25cc10252f939e0c88ca465f127939509855c277273c1904174ae4e3aaa08e899c9c27642ff209fb05fd820ec2a760ba70ad38dc4a6327153305138789c10761e3b0b5387e9c6e252a938ade876f4187a32849e49c30042c663f890ad3854ec17f617f905fc87b6470912f13863d8f1226e2732091389c21cc2aa616329589c7aec6dc6364d0f1d87ee46cf135138bde879ec2af62a43041d878ec13f61e270bfc82fe413b22b509509cfe143ae132138600858a42f7a15330f718228c3a86174305a183314186609b50b1a828d410e616690b3187dcc15d2086d1771826124bc7093112ea4e78e3cf62a4318f1c20ec2b7227d09f71c2d4c2c652ee38610854326dc717bd055d87aec10761e3b0513877ec59c738230afe4d38e2c6a08729271c58a43dc60b3d0fd882ec42cd2364d19ba858c42de21dfb0e8e878ec158d3d6385de8ac3410260b2d0ab187ff416f93163850582f6a42c71d8b0af582c6c12e20ad11e928558c13c628a49131c20041452168b0ec58286c1636179b0eed855c412e20b410fe882da4444a17690ab1893124747083b0a9d82e9c2b4e338892d1c20041132157104b882d04454631851b51c596c2ab6080b0a858226c518922a3851489d447bd2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9550ae8874126edf206f0ae18308c2f86316f1c078f5be177a21f705be8a2dc153631f715db4c5be10020bbd047a8245c2c6e179f0f1f8e1dc2bd61deb04058282c2e361e5b0ede8204c15a62ef29037ccb3c5d2209bd0ede87f74107a0c3d05ce8f2bc755e38770ef58282c2c360c5c94d7c211c2d4e08670ee68c824193a16329357c78ec3d753aaf9e0c82a6c10160a1b062e4f2be177a332f14978fedc18d6166b05058542c3bd6155b04098c8dc2ac61ffd101d4ccbe177a087d0b3e8e1dc2c461deb050587e6a525f2a2f1117898bc5a6e1d6705c882b9a4c5f095705c88235a545f17170e9b8c81a445f0ab7040082ef45a6e09670a8b8765c14ae1d010eb38d6dc2bd61deb0bf5887dc10160a0b0a8587ef43ffa22370f25856ac3eb61e5b0bed8314c3fce0989105b8ed547f0532cf85de82c6c2e361f1b044d8326c10160a0b0f058542c16161e4b04658572c2f960aab0ad587d6c3d161deb05ed8322c3f16155b0f358d6dc70ee08131fdb8e03c2ec60b630ab18208c3ffa0b2d065687f3412da166d1fc1824d43aaa1e550aaa8b63c10021dd11245855c416020c1096c7c200414520a010f0082ae419520a25138787fa25d1f0c010bde85bd43dea1dcf04b787c7c3b9a3bd71a47c791c167617fa9c47c30042f7a0859052c8303c2c1e39d516f549c3e18a615650ac44ac3e2e6a230e9987ca0643cb5230f9d078282c3bd6169b05ed8e1dc15fe0bbd120682ef416fa380f135b876f2741f161b0b8d876f43da60c5c9e07c3004476a3cf70b8485502701f0bbd058d8226c1016150b054d8556c65ed27f796fb82cb43bd60a0b0b8d8ba4467f52df78fe68c81c2e360a0b05ed82dca63ef080b1586487de177a15eb0ef58202c14160a9b0f2d8cbde16fa156304094f3de14922fd6967bc284c3cb6095b0aad8282c3c16150b0ef582f6c3c361edb0b358226c5d221dbd1adb8e1dc54ee173514bb4e5de3eca091494bbc31742da60b7290bbc7edc6ec13e77852488f243ea61fbb041d8c0da54ef3fb705de824cc18ba3db70f098244c2ba53877840082ef411ea0af505964fede145209330f4a826543d693bb78ae983172576f0801059685b0411593db7855b8b75a5b6f0ba704394d6de10020a29042885944115931b78bde8289c3a4e15fd0ec687b0a4d6f15630ae18204c18ba095b0f058786a596f082305058796c142538b7849285e92516f0bbd10588acda416f0813191b85d8c2bd60ab9040585f2a566f096b0af58596c101a3236969bcd6645bae084f19034e4de145209ab0ab5877ac2eb60bdb040682dcc5f2e0cac951bc5e8c646f36150409488de14921f53181b820ec3f7616a71e3a88f22606f16c70ee382c743d392fd7909487f226faf1f531d2549f5e7bae15fa9debc2f146ef52bd7860082a443a2215409eebc28ec110d2dd79c0b89e5c7f2e31d7042788e5a63af0801051482ef42e6a084f17e4889a454ce27510b0a828543fca1e5b04ad8282c3c1609cb0ab5877ac2eb60bdb06758786c2f461edd04de82dcc187a0ca917438260474ae15790b9c85a8416fa160319608317274af0bbd04c9831743c061761047c4b15e3f76167b041d82cec174e1da71904830ca7f2f281704654be5e12d2172504c949e5e14563b978f058256c672f17a3050948e5e10020a2905de8bf2444d22a6713a88596c3cb6095b04058282c3c1608cb04e5855ac3bd60bdb05158786c4c2e351705be89294195209dd0bd18755416e62e8704c085ce429f231f90bb0831726a2f0a290ed18d294177a09dd128387554550e1e0305b94985e2f3a34170ed18b05c13ba0c9314514b05e694a0a289a0bc2ef4402e0b7c9c0bc2a6c502f080b0bd1887c2402f0a2905de8558c1826165b0f2d8256c2ab6080b05058782c2a1608cb0bd58206c1736156b0ef582f6c14561edb0b358ed9c59920b390f21854e42ba634a50514824cc3c5209dd04de820f42faa1e730f5a4ed9e10020a29050085ce4191a080d0aa1853e419a61521067685e8c3dba0c3d065682dcc16d20ca89533c200414520bbd1d4385e8c3dba0a1304de8596c3cb6095b0aad830f410160a0b0f058542c2e1608cb0be5878ac11560aab0bd58206c15360b9b0fad8272c179609ab0ab5877ac2eb60bdb05a582eac19d61e1b0b35832a43aaa0b73174382604618e153517e387ef42ac60c8d14938334c2a861f39045c85f52524f3027045c8550c3cca0a6514138264c18ba34270656822b43c9a1e6d0f504d09e145215d104b48b022504f348704c94c09e2ca617d50f9c8550a5f8f0801051482ef416fa1e9306498580c144a0c5306568d854165a15d104b4829b43cda1ff9166382d3418ba0ac90f4483284148a17d49663c20043a420b21052282d942fa930c7840082ef43d6a16d31a2382df418a61e930b0182894195a361505968574414da1e6d0ffc85914648e0915062e82d343a420b210fb24c91e19920be50ba4832e43d41344785de87ef42ac60c8d1ec389e1c2a8616530af28264a4f0f0801059082d3413260815062e4f61e100209930af282c942ca608e90aa1824b411421f6c9743c7b44195a17f518514ea1e3a6609329543c200439f21f7905908b21e3dc209809a43c200414520c3d0b9e832a43caa16090f5a8896411d21ed104c082364191a08b90b92829942a852507851482ef43dba09bd061e832a43aaa0b730f0183174540f31f90e7c4c81e100209c319aa8cfec78320823054d8202c12d615eb15b98278c3dba2b0d1b0a89d54115933fb85de8cf6c2ac609e31a7d8200467220a9b0405857ac3dba389515868d8542d822e74957dc30042c520bf10bf887f242aad34fb901d87ff42ffa2ef30405857ac3dba361497bdc76e417f1377b84dc82fe24ef716290bde854cc7cf608dd066e856fc11de099f1b59826e42bfa3b0d05fc4f9ee4cf6166f0ef38e1ea4cf73c7b1a5d8e1ec17f209b9040b4f1ee2c521533042a8df94163d387b8600858a4476a393b12ec859a4697617f905fc858e47d7625bb0aa082ee47a76) (ReplayFast.packedGroup 6 0x8130ee887b74115a0cad0b3685af42c9a080cb770c2004e5c209170b1b854043e0234010405857ac3dba3876b970d0b843f2e0c573a7050b8615fe7ce1ba7082edc3dfe4b20a670c202c119574e1ac708295c10ee1edf0eff92c82b1c30b5f24705a3862fea0980a470c28a4177a0933345082e74157a08bd3150855742eba159705cb87adc2b6e1e4f046f854fc3e6615f72ad08284c102609c30bb18558c3ede17c539d082a549cc23c192a9082df4185e09bf0efe826446e120bf90edc88e229cc3080105de82a6c2d361e9b04cd8566c10160a0b0f058542c1616168b0e95857ac2f361dab046d824ac2d561d0b15db822b4165a080504c0877443ffa164d0482824842c4609bf04bc825642b220a25050f8314c781e15650f4f5ce866722179d0be182a6c43ee080b15db82cb412d6080caad0c2ef42cb61e5b04058282c3c56081b054d87a2c16561deb15db822b4165a34010ee89ca84100a0905048182df42ac60c8d16df5ca862ec616b1047658a86b1420a130f2d8282c3bd635b735905d2865d3e3820aa50c30a4105217093c50c31242a8158a1a7909ac82d1436f21051482ef412661d5d05ae85d74fa8216bcb790c7a5cd6414f2185de8d6dc2fd621f70a8585ff42fb60b72b590c2adc96430a2906548232c15963f9704058782c2cb61ddb0f4d8c832aa43385305de594863e221e110aa05e486477e0aff055b9848292431ec93890c76f4a24321e905a55848610020a2905de93d043c5215290e9482ca413ba7cc10f40856643b3217990fcc8239c2eae088f0b478593c2a9e0b4f048085c0418fa1e7d169b82c6c2e361f1b044d8202c14161e0b0a85875543c9609cb0595826ac2eb60bdb05a58216c2ab636d5048282dcc1426176305078270c3c1e1dc52ae05d706102215c8aae0c234ce5826ac104078588c189a1f9d2d60823a416a276c10b3097b062d9215c905f287622ed832b131a89897645fdd46c18448824442a815ac18b048264ad5830a1505118e4dae58309e50f8a8543c2c121724be60d1d045a6e74c104e18f7a2e9830bbd169b8907c701e3de90ffe85ff410461d5513fb543062aa61df2b060c59a466960872bfa0c3004192215110aa053d06de027b410bcf878fc8e833cff1edf5ed0614520bbd0499995043aba175d05278ba44fa833de90b8d8e03c14161ffd0ef582cb2ca83084f05af9e50610020a2905de824ccb102241f169b82c6c2e361f1b1c078f7a410160a0b0f0587ef43bfa08030ffe85ff4138617c30411874cc3dba08cb0ae585f2c3c560aab0ad582a6c3eb61e8b0595877ac17b60b4b13fb8db5419520b2d0656831542e6a09350aaa8258c2ec6248b145285ba412da0b510ffc877443fd20b41066085a242b920c5305ce820bc2c520c252e4090a04cd0256812d4085ea43f520a771eea8275c69763bd6ab40c8b6c711d66818bde854cc3d463794ad40c5ef42a66307513bd82c4c3cae344aa140c2f7c50ea2e8eae40c5c3c3e3e159f05cf8267c2fae0c6f183a899eab10308010514821442ca23dbf05de8e03c3f7a1edd1b7a5bc06100209e529808220419025b01064a82b9ab6031edd1adb877ac596e21f6a980d7004f802367f04058232c2b9617cb0ad582a6c3eb65101308087c3c3a3e217f0a8a87b3aa2031d150f4f5840614520ca9061e8b4dc1136150b0aad8284c1026176305b18558ce4021d1505875c80667223c1905298325464757c018e8a85c7ab80308010514832543e2a27ff0f4087c3c149e150f1b3f8b4dc10160c9b046582c2c3caa0ca90f358f3ba4fff29ff1b3f8e3fc101609c30ff982a6c52fe0c2f0f678807a53ff08010bcf854043e023cff0f6e8e1dc137a15eb061e8202c68013cff8b8d8282c3dba1deb1c3b4e3fe177a367f040587fcc1536297f061787b3c159e2d37120f8e03c7bd21edd0f2a87a4c3ffa27f694bfcc7e45cfe217f9fdb8f06450912e7f9ebc8a9fa6cff086b058d8fedc54ff2e91169b4c9fe3ea608350b2487b9258ff0c010bde82f142ff20bf90edc856e477a93fbf9e598211a5f7f1e7b0b344defe3a721e8905b24eefe18021e910b8885502477f1edd125f4f6fe3d2e29be96dfc204c544a0b6c92dfcfde42c5139bf84ae87afa537f0a3f055b8b4da437f15330ed38219c446536bf8468875c24d7f3bb90e9d88ed4657f0b3b0a938e082797f15e5052a87ad2697f096505eb492fe6fde373f1f9f8217c127e3b3e9f9fc2ef4467e38de9b9fccbbc152a28de9d9fc2ef45a7e097d119fc55f418ae245e969fc28a4177a28df1c6f87dd43afa09170e8b858dc126e1e8f0bcf878fc167e1f3f1c3b857ac3bd617eb0ff58202c1416150b05858232c3c56171b0f2d85f6c3e5609bd0ede8284c10260c3d05ce8288c129a176306548573c4ebe08050f37831cc3aaa3f6f05e282dcc115e0893182f4e37e109e2a5e946fc59dc12ae1d670fbb857dc29ee241e93afc2004177a1f75047a833d43a2e09370f478e1dc3bd60a0b04758753465820b4d05ce8573c1386391e952fc20041452245f04288d6dc443e21f6922fc2bfc16be0ab7138f4c17e2f7a1533174f8fa7c6b3e083b05d38c82410e615531d258f24c59c5359f8bde827ec2d4e17f905198276456653e9f9ba085ef25d3f153305138789c10761e3b0b5387e9c6412321f04394d27e1002165b0ead8202c16161ff30425826043e621570938fcf47c2ab6150b044d8ba44483d3d1f99aa8284a5a3f1f8b18f4826f24a3f1fdb0aa04e47e476a2bd6948fc74e4127217d4908fc30042f7a3cc10bfc85604164623310afe4c87e2aa60c32910fcae0c17ea1e5b140c832b2483f301f1c078b4da503f330f04564c07e3f86201f9ef48b4da7fdf279119ba4bfbe49c617709bf7c213c59ee09c3158788bbc5bde0a950a7b4b7be63de39ee9af7c759c112a0ae69cf7c2a54192a097698f7c208c65de380f174882a5412ae1d670fbb8c81a65df0a950bfb48bbe15fe376e9e77c27543d692cef8fdd859ec10760b3b05d38769c611120ef997c855c27edf)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf0b064c2004177a165b04ad8202c3c161ff3054d828ac19d64ff10a7c91e2416fa173904a1826042fea32c0bea4ca07c14255d4985098cc3c3e594d498fc78f7a4bc9155498b1485f347f4208470523858c410761e3b0f3d87aec2cd27e49843882bc2bc932d370fc75b92610020a2917c9883bc3ae236bf05688afa2b4930ca90eb985fa43d69724985de8777c66c242499f7c82df2f893165b04ad8202c3c161ff30515873e4aa6214f8bc24c54cc174e16671f6d5212687125988b824c24d4c8e150498f468587413994049841d8b6daff13093312cc8c6143a6609733e8498742cf134e71046551e262cb6095b04058782c3fe60a2b067597422c71315a3050950e26177a082b0b2d853e414860c12bac4c2ef44b322e0304658290cbae159898499874cc2e66788905098596c3cb6095b04058282c3c161ff3046585f2c155617ab0b758206c15361f5b04e582f2c14560ceb0f0d87b6c4b321cf90a7c9af44126a62b0bc44c2ef4126615a30ab9825cc16fa0a9b0b4d87a6c2b36080b05058782c16161ecb0415821ac3f560acb0e85873e429f225992184dccc43d697d09b104826f2ba132a873a84853e29a1308d50b345d42610020bbd0fac8240c65320980ac84c58a43f6216350b34823542ee961099c108789c96a21e3b0abd896fa9c130a290499825cc3ae60a130aad8ef0c2a16166b044d983443d696209b818828a2841325991de18232c19960acb05098202c14161e0b04b982c6c2a361e9b0b5e8c61414796009982985aea80131f4d0ba685a842b820980a7f8d8244100177f185de828ac3ad60ceb37788aa1ab7e309330ede856f42e660a290499997c4101609730eb98ca14142617e91704597c6f5e20932a2f8c24ccd3e2080b3d785a7c6145209330ede856f4d5e23284a0f8ccfe414257ef19ebc87b84c5e16ef1850182df414860c432488830342a997af18b2d96bc612e60a12b578c5fa42ce661d112f482f4ac5e30801058d8f5e410166f70b678c30042f7a0abb0b5d820ec14761fdb0ffd8289c2c0e15410502857f42a6217d905318ee62dee31761103453dc6163669711ebc55dc670420bccb3b8c55bc3b8a0aaebdb8c74cc3ec55b718b7987d8ad6e31d8b1f988c6e2e6e31e1d0498833c2c6e31f1116d850dc63fca1de50f77575c61016082b0a7c535c62f7a15330f718744c16261f7d0451828cad2e3080b0ff98cbe2e2e30c010414877042f914171841d8281afce316fb0a83829e419894e718405820aaece309730499559c6100208cb066582b2c10160a0b0f058552c12961fab0b058a47c13021ec12718531c63c161e9aba38c2724a24215bcb238c2004177a165b0f2d8256c2ab6080b05058782c2a161ff3046585f2c155617ab0b758206c15361f5b05258272c17960b4b0515833ac3c361edb044d873e429f22e910ecc8ea1c3d2e6ab12d189ccc415fe0801051482ef4650a15dd0bf4827a42b7a7cb1056487b048d63150904c085d6478716ab184a4964c415fe0ab73158dccc42e7a7cb18400828a4177a0933129c8ca142bba16730f6e8775413aa1de904168589489a267310fde8240c3d7216a10bb682d34d061673185de82df48e2209430f2182d34776d73318400828a4137a17e906548a47c13021ec10560823a2aa6308010eb8855c415826990ac98c28a42b7a1dbd0bf482adc650961318a8e85644185216f13718c9abc18f54e318564859943b115631995f874eacc630af105e68c9a44bb15a318400828a413e215f105648255ac4630c011de082bc415761ebb041d878ec3cf60c7b2218c20a4445208490aa05a0c62faa51d138685c0c62fd20a3ca818c2004177a165b04ad8202c3c160a9b051582df43b321cf8a3e8c73ec140e0c3904c25af4610020bbd049982df42b461f5904818780c142609810aad874e42d42150b1960859ac3d6a1d7311c19474650460c5cb0e8c24cc14d6095b0f5a9bb462ae60a12a768c2ef47af22e911c0b82df43b460a130b2d8796c12b6080b05058782c2dd61deb0515830b439f21edd048182cb289a308010525826ac8d2168d184ac829543e4970d1851492644c1a317e90ade503462f7a1fbb3f288b15c10760b030b638771c144e15fd0fc69ad46163a099ca5a8c30042c520a270f138549c10761e3b059d87eec2af61d3b0614820a43f120c4934a8d71442cd149518b5c82112e2a30b89053885462c2a30c011c94858a2fca317bd0fdd859ec10760b3b051382e9c3b4e32090b1989aa42ea615fcb928c28342bf952518614820a4189247912e28c74242a816c5184658332c10160a0b058d8546c147a15bcac28c58a415761ebb041d878ec3cf60c7b3fc8cb1e42cd15f91852487d4c69514f918b2382f32ef230b930afe55e462eea0cd5043951e46180216290fc4831242cd24d910aa054e462ec60ab10ab88762c10163d02b6c8c789415c94d918f3d82dec7276083b059d87834535d599190df857f2d32308a104c05264616361f1b044d8202c3c16150b062d828ac2ab614f9060987e143ec546918f92822943d820908b548c2004145236bf0ab882fa4166209bd04c082c6c9923080b0ff95d2461452166b0f358542c16161f8b064d855c417d209bca848c58ec2a8160918bb08b21a81230825048e899e470421e23119885ec4575167118ac6855028e2308010ae082b62b6230a0b06055ac4612360a3ca588c762c2cb615710eb68304a8623157b0f1d858ec3c4e2bd73a88cfa7c6a255511840087d0411b145118f92822943d8208d8b488ceb44704149118400853e43e821f78b088c7ad452321ff2bf08cc9fc2cd15e11865082602dc233ee9040053846f2421d19058c85c643e320899059a822d4156a77e105098596c101608cb26088315c42ed4c1184009e04411020c810fcb9d382f02370110eab87c3c149e2598b808c2004dfc216370bcf854043e023400b7f0df38419be74e0bbf0c2d7c10020bbd377087a043b3217990bb38755c149e0901063e896641196080b0b45874ac12d615eb058d8596c120a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65798400828a4195215e9061e827242d9208150a84828041382168d0ea65b9e6d4f209cf0b17825dc181e0a9511da9a4e2b4f309910a7b5a9e613221e7705fb823dcc4f37b39064a88ed2f8f30a2904b482da419494c798f1f826fc5d2223e92a90511e63b864878bc3cc26f43d6a1ef3051e521e6145209331dd2954841536169b0f4d8566c10160a0b0f0582c2c3b160b1b0b2d8546c14b60acb0e85875c45ca665b905f4822c4137a76713db88204acb730a2922dcc24cc1952176904de926e63a660a3cb8dcc2c642e321f192f9c992e4ed726eb98bfb826443c5d76b9851492ae43d9e0c2f05738235c43f240b8a55cd8ae48572099104ab58ae613221d66a15cde2e43d361e0b0565826443eee15f712cc592e6101e09910b3b5e2e6100240b918ea954842a021f011948853da81730bcf0ae795482be73082305e18288c177e171704c7874dce4917b39a36083002b6730c7139b85ace616aa16d905d25cce69c121dbca99cc27246d0a15e906545f4e6138a6228ae9cc7d2c17a60b0b0aed5d4e618021e8d054e826743c7a09a10f245a4e6ca420c00a49cc96fc8a3171398b0e944e63d1a0bccb09cc3004c8720af7047b85bdc476a151d251c820ec108e7a398be682f34d473160d11fc528e62f7a0a2705d38c824d93215a70a9d8591c2f9a0bcd05068cccac87378990e7f85ef42a666fd90bf78587c2bde23b504cc96c6496a26098b7ecc58a42a664ed9046e8337414fe15bf04cc85ef48bb2083b0fdd8211cefd23ac1061d874ec14760b3b05e38549cfdb145d98bde87f6c3b8e0a273bf4829ec2a7616471d609fb662bfa0b530ec682a729db316290a99915642b521db304af8597c133217bd346c820ec3fb616c70ee38209c144e77e9058e829ec2a7616472eac8eb042bf968d98bde87eec108e16a704149dfa41876093b0e9d828ec2a760b3b05e38309c2b8e1527058e975642bfa0a0d05c987734193a0a32aeacc2cf416a61d8d054e82f342c3a1d3ca2acd2e642f7979599ded821cab2b316290bde82d4c3f7216c30bdc82a74133a16190f245b966180217bd392c92a64641217f305d38c64c107609fb2e745c966180217bd0b539ffa42b4d7c598638823c2b8b30c010b14879442aa216e70bf38279c3f8a16d905aa8b7aa90b317bd05ba855d44b7e1e7b0abd820ec3c7609fb0b538789c2ff20bf90b19947243c656b998f41857f29733659905ba896fc3cf6157b05bd820ec3c760b3b0b538789cec316599b58c8c824a2324d190bde87eec2d4e45190f19855ec16f60b930ec9878ec16761e272cc859a662c762d29288c5ea6664124c98ad4cc78cc620625bea54cc78cce3926c98a94cc74ec2a8162998414830a43f120c4930a85b266883217bca64cc54cc2c661e330aa98764c10e578998b1485ea43f525f68a44cd2d44476a5b19304cc7eec2cf62cef041d82cec174e1da7190499c662c6615533d8cc2d4c49695b19a92883002d6330ba70fd38219c10761e3b059d87eec2c760b7b228c5346610761e7b0513933a48a330c010b14820a4185217090584893e2a23317bd0fed874ec10760b3b0b538549cec3356290f19558662f7a68190eba9f064efd21fdb0e9d820ec167616a70a9391062f83317bd0fdd859ec10760b3b05138769c883316330f1982d4cef216819860085ef4afd277e90fdd829ecffd3083b0a9d8289c17f65ce8bbf4d5284180157e98bde87f6c3a76083b059d87eec13f616a70a93830a42ff21dd90ad2857f416a60a32baf4c30042f7a1e17051b8317c15be15df04af8597c139e095d0612826642a3a35211b30855043fb61d3b041d82cec13f608470a9382fe4758278c905e650ba663aa159105e7573a62ff22c4905fc533a62cf60b3b2714553a615361e9b04058782c16360acb1dc1523a63cae0a770f3f824bc2f7e0c251b3957da62f6e1dd7157d87eec2cf6083b059d8289c9c515b69848a87ad2d6d31e770ffb82fdc39ee1df7057b825dc2aae08f705b385bdc3aee1d91064a830942a3a4c68b4b4c2004177a1d990bcc824044e6141698fd182dcafcd30955066887812dcd30801051482ef41502168104f8857c416fa1ec92534cf4f415357269841d854ec3fb60bfb143c5f1a63f463224ae34c25743acd6c6984ae8255a98d37869057885bc43f620bb114345e1a615761ebb041d878ec3fb60a270efd8b1fa80d335131589897645d016fa984008cbe4402208f933d4c2b043ae147a998388fa7af7532f7b14a956ea62a6609fb0efd820ec3c760ba705c38c824af215da985de824cc14260c1304b98568c14e61dbd05be87c6c10861e0b3a54546a62f4627830509506a614520bbd04998256c2ab623831de18782c2a1616730f6d8226c13a615bd0f2982fa43ac61e430f22572a612666ca9858d8596c83e174a98f6d8274aa95325d90b78592a6155e156f044f85fbc179e67710fea826e416aa16d906628261482e21506a794ce6fc13ed77298f2e8297415ed67298f2e827da8e530801051485d4412d209810f9085b22a6535af1049958ca610020a290499825cc2bba0a130f2d8256c77860a0b0f05857a414960b4b067585b243e9a09c10a845f8a63e9a0c0305095b8a6dd9217f8a714c5ef459de56298ec982e4cb32146298af29b722f4530815050a8775c19ae0b550f91908a2c4533d792264508a62f7a0be5040a828542fae1dd7066b85b643b4a1f0704438321c10760a3b0f1d87fec144e0ba70afd8761c3d4e1e07190489ba413f217b904dc857f4140a0b930442820cc16e24dc8bee4c57f417260832b6e4df9442fad4dc9847285dd2eb930be90ab85572619820980b2e4c32dc2c3a0a7b0f46854ec9f2149c98afe9c7263b263192a8e4c7a0c4a7561c98b308778455f66911059b5bb263bb217b90afe5db265d3256c98400828a42cb61d5b040582c2c3fe608cb125c54b26177a093305098304c1886174d04b9833ac43d21dbcb264c33846d4944c9a2f8876f2f19316c30afe56326d6e27c4919cb523262b1a17b11e10543266842) (ReplayFast.packedGroup 6 0x4404a0eac762c3f16080b0a858226c650a1dbcab6ac5d7c10020bbd328a829f43cfa15830aee9ad541636171b044d90c5410160a0b0a8582e7419921ff304e587e2c2ab6450529429cc5416a217510668874c4134609810b989455413860c1304b192654c9516b558ede826f4173a0cc90fee9f9541016091b054d828f42ac6615529c89455413860c1312c28d27c2ea21d70a8aac5bfcf8a961558fd195b2410257e558ec58596c3ae2528505a885d4419a20ad10e989cc541346639506098270c2dfe7b953e2ac20bc73aa5e9504cb873fc180216290f5f9415417e21ff10fd49e8a42dad50558a7f97e54cd323bbf358a57e569d0a086f0fea826e43ea623b52d029ac52f72b0801055885cc4147a09812d888546ac72b080104b18758c2ac664a9051e8546c14160c0b04c082484932a7194b4cac7c8c125d49958f91820bae32b082f1cea97a54132e16b7394a57a563a7e173f065f832bc17de1f1f04b785b643ea609b91d25827e2e52b17bd0a9997c542dfe3bbf0fed858ec3a76083b0f1d82cec2d4e1fa70a93982543d460baf152a833bac12b17bd0afe853fc79d15f159f1a873fc2c521533358a87d7419ba0add3612829fad62b23b5372c8307ae62b0bbd04098760c14254315858d8226c1016150b0ff987e2c51f27e04b28ac2bfc177a51e5063e9d8541636171b044d8202c1416150b194282f6c2ab63f82bb0ad4e9414520cc9300a928542ed22399194252856137a28b306098596c3cb6095b0ead8202c14161e0b058587fcc1196091b04e58322c10960a3d12a994a12c02b0a2905de9379413c617fd35f28202c3b16179b0eed875c42ed22444b5f2c246c650a09bd05b9828f417b63b85050582e2ca5094de5b8f28202c12360a9b1942826f4147a25851dc28968ae3cb165b31c454796177a084f05be880ec1536169b0acd8577410160a0b058582c6c2a361d0b04de8a3e496220a3cb172c213c89ca48e5057f943943d7d4ce584008260415b20ca10bbc5139616365c45040587fcc51f148e58fce857849f0950e585de9f69451f209e10fb087fcc1816160b04858742c10160a0b0f058542c16161d8b0ee5874ac3d56086b04b5857ac1636165b0eed876ac3f56151b0565824ac3dd616ab0acd98e94ae8a7ba5040982ff416fa080d0fc182e0ca4ca4c650568827742e5a2a37061654996126616090b2a829cc3f4608d9055253196144a0cd938328334412aa7e6904b887ad4170a0804b832c24cc2bba3a7304de82d243a661d5505b2828f43d6a17d5055888ccaf74b0bbd0ec1880ec2bba1d551fc154e962bba1dbcb1d2c217467225da8bed2c200418020a290bde97114df0a0b9d042e95b14138648250ff98302c2c161d0b04058282c3c160b0b0ec58552c3b961eab04358596c3bb6094b0a8d82b2c2b361d7129428f06416a217510668825a416d217690e9882b24da0a1eb504de832243e420a3d0fee876247f060ab119198319411b208130b928268cca4a66250f7a857d43b9e0bef065785a7473aa16d905aa8771c82e20984b292c30042f7a0859062c8296419ce1f5705478253c181e160f04878ee6473aa0a07041d88742cc4b09973a12820bc135e176f0b5b853fc2dfe175f0e7f8325473aa3832b612c76bc5f6608eeba12c5adc2dfe082f0a7f85d7c39fe0c9537425209610020a2905de824ccc68a54c50ec582e2c2f161f8b04258202c14161e0b0a8582c2c3c5608ab0bd582dac2dd6081b048d82a6c1396156b0ef582f6c10b6166b0ead8f064650a09bd276282b242ad20a090f5a99d1413014ec58ea487554a28956c5ac6298d14a98a1d8b04258202c1616091b054d8756c630a0c132e62d3314650a09bca662c24cc2de60a3caa62c28a43ae2724504b482b22b18b1ff306058582c3a16080b05058782c1616165b0a8d82b2cee8b159b2ba2dfe24142567458f79828f47f061f310b11820343b062a371c7258d16145209330aa582d2c10161e0b04658246c2f160a6b0eb894a1416d217691fc29e1e2a28b1eb50400824cc11d209bd0ba88334415a21ef304c087fe4105a0a3d0f9087a24b20972458400875c4a50a17510f9082602b88b0801051482c6c3e36089b04058782c2a161ff305a587e2c3ae252850ba8825a413021f2105645be16d20a4f858514876f46d0a176905a5875c43c16178ab5c2c564413ed4b858eaa82dcc3d6a08e93a4292212fb0b08010514824cc3ad216090ab482824b58209bd0f5a826043de6291f0bbc82dcc3f460ad8bf42c255c142a5a30b742c8ed4777d4e8585f2820543ddd56858ac899a1663aa0976a342c8ed4777e082ead42c8ed4fe816a85b8dc91c1414461ebea942c28742ae162858bbc8dbe42e497c85a7188260416b21778a642c749412c97485840082b2411d21f2104c0938c415821778a442c200413c61fa30bd187fe42fa2082d13918280466e577058514832f475096705aafc824ca8e0b77f9373c5ec1610020933066082b2416961e0b053587c6c3d6a1d7304de5b41610020ac90f5a87c842baa1d88a282c5cd4119208e8ac82c9c8c2fa96905858d8226c1016150b0ff987e2cfc0b0a290ab8875c48e5217693890558163dd20b312ae485b22f40b4a692a905681618023a4b04fc82f042a8209a10f7282a1c2d0e083b051d85a9c2f4e3388b202c31b49c214405851482c6c3e36089b04058782c2a161e4b05a587e2c3ae209692f6053fe6eb9215bcbbfcd6fe42e9e09df0fff989e43c5d5bf9b1fc87d9c142e1f97313c82b9ac7f34df90acc8223c2a9e62790407537e6cbf21ebebafcc7af4abf31d730f5a597e6183a1fc30ee187e7498f256f905ab820dc176e08d7373482794102a7b39334c8575aadf364f93a7c85a54191e179f066f95484f6720c95054d99a64101609ef0435820547f6d74f9851f953e6b1f25520b27cc7b3c2b9e40b92c7cc2a6c2d361e9b2a748202c14161e0b06258552c12d61f6b058d8252c2ed60acb0ede82004145265790f14827743ad236850b6482f943b120a010550830343a99))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169f04cb858fc183e16b70627873fc2dfe524d0b2a8550412fe570d0fed830ec12761d3b0f468247410fe083b051d854ec167608470bdd82f1c2b8e15270f6682c74141a2b333a9c557b68bda410d2fb6517b62c520bbf0ac782f7c2b7e1f17059b8597c131e76cd064a87c543a2a0bcf0bf78227cda6a16090b2a8c7e47af2524d2b8685afc157e2e51055d820ec3cf616690f1e821c4d7aa0c8905648552c2e96080b0a8582a6c2c563c19119157db610020bbd24b682174b6da1d9905cc9cbd4d6d95b6d857f9db32d6db080105de876643f3209010b808203c162a150f0b04859542e4a09ab05058222c3a96171b257a525b615fe7e6d20b6545b6192a080eb0b6c3254145d416d864a820bafcdb506d2f36c2004177a1d9905cc87e643cfa1f150e8a8543c161e1655396087aac1356080b0505856ac3eb60c2b063585c6c2ef21eb50aea8ca1418a61dbd05a482d92a0db6d3518fc8f5e4975a14ff0e7f85d7c2dfe16b704cb874542d3e524d3de6825fa975b0c010bde87bd418be1d3f0f8a8745417de1f1f0b2a94934ae1a584ca2d6dcc3417ca0aff3f565a6b6180217bd137482fe4c35b09d90f6c89122fd5b410d3a668213c39fe163f29569aab42b1e15bf0b2f9bb32d55b1d9105178273cfc1952ad8baf853fcbe5942ad8bde87b8c123a4ef50f468211c3c8e083b059d87f6c3e8e0a27045385fec3dda2c7f05fc8330c2dc55f2d86279df341802097f0b7f85adc132e082f0f5f83094476a6e59060f858242caa6a2d3296954b42a3a7a38ba96da8e42f99552d969b821faca5b17bd04238591c3c8e083b0a9d82cec177616c70ee38289c174e15a70bfd82c74641226e905fc96564d7321e32b516c200412660b1b0b8d87c6c11360c9b04058282c3c16150b05858272c179609ab05ed82d2c2ab61e6b1942823a47f06380f2932829cc16827e34bbe6c5bfc2d6e09970f5f9ef363d1a5bcd8b1485ef42a661ee3048e93bd4108e0a47041d878ec3cf616c70ee38229cde9a1ebb0b3489764163a1e3d043882a7415e21f4304f992932dd9b4a0d3f0682f3aed9b085d3a7a82c6c101632851de182a6c7d6a5da8b966c211c148e083b0f1d879ec3d76166912ec9f922e99b084f369a8c7e47af2724d29269ed343d7d48cd92ec9cdc2e19b0933266285bcc123678892fa6c202c87116f4d8b14879ec3e8e16690f1e821c43bd97b4d8b1487b8c29fe0c4f0b1f85bfc2d6e1cff04cb825fc2ebe091d2d4287a349dea08470523820ec3c761e7b0fa385b1c3b8e08a70f5d859a44bb20b1d0f1e821c4153a1ded05788554c16a64a4d8be285b8ae49b085d2f7a54936849a2d373a2650936911a0a13060982d8c2ac67888ba26c208ce719544d8bde854cc3a260b13051956136180216290bde85bd413ea0b170a9b87f7c187e1dcd0a8e8211c1076678d8f3d87d1c2cd2087135c6c78f413d94b8da4468ce5ae71b080105148f06417860a9b0b4d87a6c1336080b05058782c2a16168b0aa587b2c3b96082b0f55821ac16b61ddb0ac58252c19561fab0bb58306c12561eeb0b55820b4fb0a0ac90f4482604891a6c8d0fb492e12d91b1eb50f6a8cdcc2bba09e305b95123613261d5505ac98a143d69488d84008256c3c160a2b0a7c8a81c16721d3928189dc363eb20980ab86c24cc13ba09bd25868202c3a66430ca586c5e8cca19730da086853fc2ebe54f4a186c246c15360a3d1e0c8c614ea1b155b32388d822ca1b165b0eed8fe0c1426731504098f0647ade240926625043614ba1ebebf06c24bc2c5e7c0cb706c7d4cc4194e0d8bde854cc154616a30b1782dfc3b22091d18bc528367baa3074b906c7d4c476a620d97a58e92caee97c0d86078773c19ae16e72d425d036947222e905e65903610020a29049987bcc2de643f504058552c3b96082b04358596c3d6a0c130ab48595412aa3c19041182b242d364ce505058280412961d88a1fac200414521e4b054d8f0641826095b0aad8782c2a160b4b0515859ac29f21eb50ab482b2419421d88af7ac308cba6a7d38a77ac2474a27176f584238791c10760b3b0fed8289c2ff65774a57ac20446d0972f5861187de410560a2b04058782c3e3669f0a67ace3e4108d74f5842e94e92a9eb4a75057f873fc189e7375387a8265cc1e970f58600905d42f7960f591da85a7c3ea63a4b17a585adc60ea5775860085ef4184a26e92dbac2fe42f720bb91dea5cdd6f4ea45750f5f8265caaea0a153a3a85d5cc0ea0b0eaabac5b3c19ae6074a2bad65d4109e7474acbac2854102a0acea4bac5a9ce4d215a6a8bac79ec150e7e10a0bac5bd43dea0bdf0f8f8a1d43b9a1f53042388e8c2c8d7a758b478773c142a7474a53ac58a42f7a15330e8982c4c3e261e57053b970d4173d7475b95a8313c88e964758be285d1288eb1ebf060f858fc132e16b70e7f85a7cc0eb1f530b1490ed414667a99281a82e4c2f4e1fa70ec68e4ec14761e3b0b3482f1c138e164935a850ed62c5215330b538269c10761e3b0f3d85bec150e16c70ee382e9ca66a0b870b3482c7464120819049e824642c92327f04ce821cc3b1a0b8d0faa831e42f8a1774b95ac5494189e1ebf0bde820bc2d6e09970b1f873fc2d3e23b50fa99fd0418e615dd369a8c7e47af209bd0fee94cd410760847065385a9c146617930b418eb043b9a087f0f468f6fc12fd53358b14879ec606e16490b34574d663f26d358ff98302c2c161d0b04058282c3c160b0b058d8596c2a360acb0acd8f064ae897e358b0485954114a4e358564831943d695635849998b9413ca15350b9a87854142a0be5040a874ccafa942358adf87c8c145d5c35851985a9c986b083b0f3d82a1c2cd208351d015e0d610761e7b0ee3859a42c92099ca81ac5ef4172649c8a01ac30042f7a0859062c85c3c6fae1df8abeac313cadaa1f9d0af091752b7ab0ceb0fa65af562c521e7b047d854642cd163d584fd82fec1076153b05d38569c64120832aaeac7f6c10760cbaa2eac28a4e3aa1dbd20ea85da43ae171d5840090c542e02) (ReplayFast.packedGroup 6 0x59238b14854cce446155d046e833742f2e094f0faf827fc2ffe6e830ef28267c3ea60a490f4e8771cfd860bc6b911c5bfc180217bd21e1831642cb20ce7064782a3c3c9e1d4f374187f943bca1d0f0b8787d4c149216e5054385a1c3d0e083b051d82cec3f7616a704bd87b1c2f4e17c712df9ea6410520acd35a850f0e2c521533356185a542f2a1f950f0b8237c15be6e830ef282c7c3ea60a492b8182a1c2d0e7ec3841d828ec3f7616a7061d8589c777238211e3a820a2b587163f3561d960c1292774305cb87bfc5d220b1b0f8d8226c7af2080b0f058542c3fca1de5054d828ac19d6155b050f87a7c18265b8304df87d34f086174cbba1c2d7cdd061fe50ef29750c39fe099727818307ae687093305158782c3e36095b20f85750e145240430b2d8256c2ab6080b0f058542c11960ceb044d832a42b7a2b230b7487f74fa06174d0586873fc132e4c4321b887d4c149209990ace8771c178e083b051d87eec1876693904145310e2d3e097f04cc9910e3ea60a492bc15e10e10020bbd16a88310c2d420b7d0481823e280870933050999e0c1536080b058d8cfe2af077e032d0159e0e3d7e4783a74194ca43b795b83bac18eee48ab2382105138789c10761e3b0fdd855ec4b7e46fcbac1c74ec657e6698b2c1d5a0cfd061f77050a8fedc10d60a6b04058782c3fe65c02bf41dba0c142a09f6b741cf5e4e6714e8385de9540c860556838afb8ba44142a3d78bd41dc40c13ca0a150ff285adcce52548304fb50a0e144e0ba71c108c222d9070c33051985fcce94154838a7f85bfcd105448385ba896fc62060c32b441c2ef4189e175f0b1f873fc183e0997278191c0c3d7d4f03935f984248ab157038fa98292415c94703a9d282c6c1136550304058542c1536155b2181d4b2416f97d038a7f85a7c3d7e6b8504cc8f9daaa070bbd0f8d8226c3c16150b06758556cfc5171039ebc94e92a2071e7b05d39e564606d7e03b49c878443fb66151041d87eec2f916603849a991c4a6517a0392df92d42b40740d1314c5a80e3cd2567ca501d2d44704172038515833ac39f214f9200482002b807080105a5828ac2b9209c90e7c853e43d825e10ac01c28a42a960b1b123c5c00e3cd256350f3496272800708cb0405820ac39f256710a7c5dff63c6616330aa98e2d472757bfd8f34958d2b7fb4b5119a85aff696a23e9ea5fec7eec40e27dfca9fed2d44476a5b193efec5ef43f760a7b0b3d8b3bc1076153b059d82e9c17f61da719049c7f62ff20bf928e4858ca83fb0c01162485ef2bdfb091d153c5bbf617d215bca77ec20042e42168cab7ec200411820c0ca37ed10c418017afdb26482002b5fb0a5d334c9b96295fb17bd20be9f3f44dd26ec905fc5f3f613f61dfb041d878ec3cf61ebb1d21593f62c5215330fed858ec3a76083b0f1d82cec2b0e16a70abd87e9c2a4e166912ec8c8247d3e0835041996df62eea1d530faa821cae6fb0a5d048e87a34476a4ef53b7a90672dafb0a290bf4827a4e8e1557d938482002cafb080104e487d34154268e0b4bec55ec3c76163b0f139ece4ea21417d85138789cbcfb083b0f1d82aec2af63a42ab3ed627413860aff2d3e5e9f62a3a727cad3ec7afc109e707ca53ec28543ef1727d8600830943b22335105138789c2a4e083b0f1d82cec1576157b0e9d89764d0fb16f1159094972e0fb76cd208699ef4142a4994bfdec7c8c19ad5fbd8f9185b9adf7b0abb1aac820ec128e162cb3dec7c8c3c461d233ede820bad77b0c01041285bc415e20c310ed885502fb7b6d3518fc8f5e44ff241dd2cde85adc29fe0997315e566f62c5217bd0a9982e5410aa0a8f062f82b7c2bbe1f2f04af857f4104a09310513820ec140e08850b428796413463698b15ec30042f7a45dd0a8e992f4d5ba16f50f7a924f2c97b0c010b1485ef42a220c910b6682b34927a5fdd042c829643a9e160f0412824c4ca7a0a070b038241c10760a3b059d879ec128e16bb0ba3897642cd20cf10438858b4887a1f8eb29ec221477320c5504d19d4341425493d860085ef413ea15f50657824c4b87a0c3f3e1e820ec3a8e0bad0bd685b74134609bd05098596c911a080b32069ac42f87b678d0b14570f62c52524d0f8f87d4c887a78350ea3510f6175a17ad0b6e8268c137a0a13041e8596c10161d55218657f76180216290bde854cc2a820c3b0b1d874ec14761e3b059d82f1c2af615270b349577416261713054e85864133955dd8bde873fc2bf945dd8bde87f7c3cfe167f05c79ab742bfa33713fa050776a73a35991c0b88e5addbb151d04e68211c148e083b0f1d879ec3d763942b56ed5e74f8ba625d0a8e963742f8a08250a9787abc2ec6524d06098596c1016704921fa56376e1ba1f7f29269f572e1bb0c010b1485ef439fe15fd05138789c2a4e615d041d878ec167608cd0b0682aec108e157b0e9d998c45a421540beaec58a42f7a15330e8982c4c3e261faf05cf87454986a0abb0b538b72416ea0c32b0aec3004144e1e270a93820ec3c760b3b055d8211c2af61d3b04e689764171a16f1292ec28c42a81625d843f8b4dca7397c5d860085ef410b20c59052c87e3c2c1e524d041285c3c3a2a779d041d82aec140e5f9d26a482e3abf3b093116e4831d41109779da8ba858a2af3b091d0f468313cd73a5b9d8412826bad73b619d0b7f873fceb39539d84ee92e34137a640d051e93b44be9a091abacec58a470420a270f13820ec3c760abb0abd998c410e21668b0cedcb342c51419d860085ef4179a084705238591c3c8e083b0f1d854ec16761e7b0b7d8289c174e1ebb0ad385fec4bb22c7f190482bc417f2163305d082b0c2cf1589da2d6827942cea1e750ada957b42cc208d3064a87c543a2a410d041782004177a0933208e855f43c2609130a898247c3b3e16090b2a822943d5609ab04058282c3fe61e4b0ad58752c18560c6b1bdf9f2143d69411daf368f5e4da6a421d05ef856fc3e2e0b370bdf9aa14113e424d24468304c142670cd15c2508762a220c910a7f830042f7a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1606bb85c307c2a660b5536859ac6464120c73043998a6418f61e3b05c385a7c186a1774b685df80c1492169eba85c5ef42a661d130589873f4173e151f2b919120c14927e03314c5042eb81609990ac89682c39fe660b2781874bacc17082527819a54c3fdd5a0b8f3f87ebc2a3e09310a8e82094b0a216f0be05c2dfcc8155c0b860085ef42dea1ef53d79832bac8174f03040f87bbc3ea61e8d215982924ba2674b2b005c2a1c2d0e083b051d85a9ca6254ff385de824cc1426165b0f2d8256c10160a0b0f05859cc3fe616eb040d82a6c3b360a2b0675820b4b3e60b7d0ab185c3416d959f3840082ef4fde609030fac82d343e1a0980bf79c200411f215030ffa82934130208a10bb651bce147616babd79de1cc3fbd5af38400828a4177a09331ebc8efe4a9260ca90b74826bc82e665733439874ccc56609bd0bf4830f4c3a21e0b0b05828ac19d61e1b0f4d8336c3db61cf90a7c9af44128617390a9c82ce4130215c105ac8cb042fde0af70f8b82cdc2cbe089f0b8a9138acae72d372768820048712080b0ff985bac185a62b339d9505ce180217bd239985bd43dea0b170a9b8317ca8e658c9169b830fccb66669304128247439ee096f04cc8564418e250c904e6551ce3fbe68730e7b9e1ce104a1591376e5a1ce10020a2905de98acc137a15e90bf49ca4cb92661d10e7c853e415921e0b0f608582c2c961e9b23585cece137a78630bd18782cfa920a2b0e7c853e41582173904c0596cec56608010514826f42bd217e927689724c2f4661d121c482b2414261e0b04058796c145616eb0505873e4185a1e8b0f6087744fa9162b3be59824ca85670a95135f5f2ce12e61d7333018b824142574b38bde92d44704223b52d8c87eec14f6167b1677820ec2a760b3b05d38591c3b4e32090ee6858cc2d062b32a399c30042c521533041290d4c3c5a42330bca821543c2e0a37056f8577cc4660c6d048e99a4c2cde0c713d198541c3a0e083b051d82aec108e0c3b0b139fd0411e20c310aa085634aee17a338462991d412c6163906098ea6429f16233973f8757a846740330e7f85bfc2d6e5432a619c2664152a4090aa19c265c90661e993019824743d1a5cd2a419d80cc123a1e8d2369580ce5cfe097ea019c5ef42a6615910a88832442d6e09973fa09634c3fb61631046a820ec140e16ff2ee98328c3d461684aee9c2cf4fe8258d30fed874ec3d321631046a820ec167615bb0bbd87f1c2a4e38212d4287c543e120ae9063982f72ada7083b3369c2aec19e146d3ae69858c495a616f0b569c2bc495a70abb0f5d820ec3c760a27052395dc2b9a7619d3ace82f3299a71d130589830caa9a717bd0a9982a8c3d462a84ac69c300459021628a469c79ecfea6083b061882aec2de17f538600879ec2af6083b0f1d82aec2c760af10bd885502b6a70c7106775ad4e18021fdb0ee3855041892099ca1a9c5adc2dfe6d52aea9c7424f1416d538e7f8265ccaa57553a14185694111165538baf9254c2b22087f34a9c54748f254953843f824c42a3a162923c98544419227f410fed830ec2c76093b0e9d820ec14761e3b0a9d82cec2b76177b0bdd82f1c2af61fa70ae38549c4bb21669058e8e08411aa68538a9996a143e2a1d150f848792415d216dd0eee826f410e61fdd0aa987a728f275d9316e4897643cf6157b041d878ec108e163b0f139e64abb270abb0f5d820ec3c761fdb05138291cf327382116395664e39f269938a7c85d6416b22f28a8c9c31c415e20abb0f5d820ec3c760a2705238e0849de966938eea987449da21e0b0a9c828ac29f17293b649828aaa5277b190b1958a4e3dde1d590aac8bca2b9270b4b3649c782cc3a14c9384ac9984c39f1549384658202c2cb64c6305095624e18e20cf0b449c20942c620884b849c28a43c521e6933b182794142a1fe50ef29644aee271e7b0abd82dec10761e3b059d85a9c3c4e0867218954c4e2c4e17a72189ce084f5317d13a50197e42ba270bb512df825ec2af60a3b0f1d85a1c160e6d90ac89c53fc189e16b704fb85d7c2dfe5a130b1f873fc132e56130b4f5d84e2dd60c2cab09c7d4c9fc5661385158782c12b62e98ad09c265c2c7e1cff060f85a7c3b261f53052482664a02665e3041d87eec2f9262990f529a4e4ae060c3b051d85a1aa02716290a99820d4186a60c0aff1c5a9cdfc71d75061953f8e89062c5725f1820ec2d4e0c33053a82924f3c54be38600858a43fb61e7b054391bf42cd208350bc487b94e2e272e2b2f1c58a4a2061532bcf1c300458ae448304149c5c4b5c6083b0b53830cc2f6a1d7519048c08c3f4e1ee50f1d85684a1215ae3860087f6cef3a72e38ad085502a5c70a070b03820ec14761e7b0b5d9233299c717d104745d38e180215412aea85e4289c70abf055785afccee2156f05ef8787418e2099939b8988c415762b91349c5dd8e40125b38abb1ccb44157567639ebc824cca4c61e0b0b05828ac3d361cf90a7c9858c1426165b0f2d8556c10160a0b0a858232c2f5609cb0b35857743a661d5521845858e10020bbd04998280c16fa0a430b9c8304c13021e5b056087b04141609cb04b98ae4aa4c71d1b04ad8304c14264c6304059918a98c7093321c4874ccf1116463854d8c614b9897863851485fa4c3a16863840082ef4c7461d9905cc9cd0c11f17fa38f3d855ec10761e3b0fdd858ec77721fc8a3d1c20d42a317ba3846582b2c10161e0b0b2d87a6c8f0563a3bd419d68c13ca0a952b419268cdd0575a38b5b9468c3cba568324d19ba0c142a6728a4d1c5ccc126571a38631823caa3474b233b51855743c9e08df0a9f877fcd58576a385af9ba0c3fca1de50a7f830042f7a1ee327918250418b2165905478753c3e9e14fd0b7e8743c2e1e59230fa9829242dca0a870b43820ec14760b270b5385e9c11467a98a791c5bfc2ebe5ac2ab91c29ec2cf6153b059d85c9c3b4e4d70a591d5a0cca467523369196b0c3dbe79230ffb5b48e191e79230f3b5d48e2d2a7923047b5948e3ebe1df73c91c2854dd05) (ReplayFast.packedGroup 6 0x16290ec89acecf1761e5104a88215c2d2e091d052e87a3495a608f0bc5dc5ef42a664d3b065182a8c2d460b7f048e829743d1a39d919bc938342cfe0c710fee833bc510615bcb59dc5ef42a661d13058987dfc192a0a5d05198f4cc9de94d3b864a9596aea7716290a998237415ba17970edb827fc2ffe15b30ebf828bcc2da4235052e8764485594e3b8400828a416361f1b04058782c3fe608cb05a58ff641301523b9dc8927aac477483b058d8202c153633910bf19d0ee14e60bd2aa1dc549c82fa0b3b0e9d9ece2b07751db21ed953a290771dbd0ade87f7495b66fdb37558cf0c2a956fdb849982b2cd8a21e0b057987a6ce3b57bdb856d93384e2356bdb849987c6c3c161edb053988f0a87b709c528ed8f5e415361e9b04058782c2a960acb37555e76e3fb61ebb0aa0820c42de171db99c88774aa3b71e7904e28f064ed557edb84188947abdb7080104998d664105a09730fb68204c3e4216c50ae287ac295b70a2904999b5f42bd20c3d04e482d2c3c160a6b0f8d876f43dba1d7304b987ad42fc60ac50b6287b14138a15c504e19996c821a16b70a7f8265c2dfe6d5b05478317c139e1f2f0b378757c2cbe1d91064a831c46ca56d5b860085ef4189e515b0b7a87bd43b9e287505ef87f7cddba0caea8add05b4c2b76ecd04179596c2d7e0abf05578787480d1565bb9be825faccb71dbf052e93832f4b7080105de824cc11960ccb04058282c2a960b1b0bb5827243b7a0aa1054685e0c88b709730bf15e16e1002799b046582b2c10161e0b06258552c3d561f6b058d8582c2b9209c930cd876f46d0a439b304d87d342e9a09c10550826028737080105de876643f3209010499854243ae616730f925e66eca36619b04279ba6a933709c528f55c66e14521ee90f585866e10020bbd047a833d43a996e9b85de824ccc1361f4d0ba685f8c180633f9040082c6c2e361f1b04058282c3c161ff30ab582d2c2b92657d04e08303289370bbd304d87d342e9a7f1b0621855b4e635609b8fe18770ca9f17f1b85de824cc3e9a174d06219cc6c2de61f63062d8202c2a960b1b37555cc6e10020bbd0ade953a4e8e20b1b05be82a8410161ff510345946e19d60aeb0f058542cd2371f1b0ba591baae2371edb0aed8782c16161f1b0fa591baadc373421277a5386e180278691a898ffbc13f615fb0efd820ec14761e3b0fed87cec3ef60ac72c0d85504176215b90bb889e2c7ae2170510e85606e3db26370b40dc2004168208c10f965406e2af635130f1d8789c66a15feb84059600adfd7162905aa85b642eea09f9051a82514d1261668b5f5dfd04ac625a84b9f5d3fc4e3d553eb84fd858ec3c4e3351163f577aee6e209312d9c821c4140a58d31b7482354d1260a63061c527ae2f8a5892b8f5c3074a3d70a232755587ae2cb6095b0aad8202c3c16150b046582d2c113646ebb755856f2f5d7557d375556bae14464ff1390152bae3af20ae105e885412c5d70bf920fe85fe2f9d71fdb2f3e858ead9d7382104ae9c3aae9d708cb05658202c3c16154b0b058c7e42b9148eb84c685732e1d75d931728897643d32157b30ce878ec2c762c72bbb5c7f8c2cb6766b04ad51dae14521e29350156dae90b253fcb5b5c31c44f154b6b855d8ac4ca6d7083b05138fa7a86d70b410fe85f5ae177a1e3f1748935ae47d20b7cbab5c28a43b160b1b27fc515ae14520a9b0f4d8202c3c161d8b043582b2ca50a1eb50ef4832a2dcd745110400539ae10860b7cbb35c202c3c161ff32335cc7e4b8057a6b9fdb9daac10d64c9127f85c9ae66a233711ddf589ae180217bd05d38c0d43f4d6c6b8a9998f543b260873061a85dd42d4a0ce4ac35c30042f7a1e7b0abd820ec3c7609fb0b1d8789cb6ea17f8a7d5c5ef42ff20bf9143c877642f722b70add5c28142c761e3b04035ceae180a1744a9d5d7aac11fe0a5d0f5f972a4f746080b054d91e0c12b6155b11c18782c2a160b4b044d856f413ee41abb75582054c6515eab84a499ca2dd575339051453aae3cf276abb43182e7416be084f047f9c24c29fe0c4f2d7982794142a1fe50ef29732c403e09f70baf9dcac2d3d64ab8be4830a43f120c49349c87c44b1a61fdb049d85d541076153b0f8385c1c716d772b84cb9e8ac2d6e163f060f904ac16ea0bb512df879ec12f6083b051d82c9c2d4e16870bde87b8c14921f530f729120c2c66174305c98228aa25717bd0e7e935c2825716ff052487d4c12fe1cff206885f2416125a1327f15e8ae2d6e0c010bde9bb2cf3967bcb0f7a857d42e7e0cbf0b14829243ea66acb0ee382f1c2f8e083b051d82cec3f7616a704bd85e9c3d0e17c9190482c24186616690f52820d4ae057bcb8fa99d72cf8167e8b058e85b1c2b8e083b0a9d87eec12763bb911e45d72e2f7a15330b899fa2c3efd79cb85ba82ed44b7e1e7b04bd820ec147616a70b4382f1cad956ecb85f78547c3c3e640aab65c30042f7a72cb0f7a857d4d5970a490fa982672e5970a490fa995c0cff461ea506195732e14524b8b193c8c664195216e904fb85d7c132e16b704cc9392c2c7e0c1f3a8599d2c193e0abf0b3f9f92cc886097eb3a5c5a7ca2961dbf052487d4cc8867e03041485afc3f76087b162b830f410760a3b0ec9826f4cbc61f7b0b6e878c42eaa0b0905745452efc96097f0e7f9910afc970c3d04de87e8c9fe54e4b8ac89d12c180216290bde85bd43dea1fdf05f785474139a08470b23820ec2a761e7b053d9fe42e89717bd0a999ee2c3a260b130f3f82e7c2a3e38e90a8e96144109208290fdd859ec10760b3b0f3d8769cdfc62b20bdc5c73fc9e067d130f7752e2e145209333545832a411960ccb05658202c14161e0b058d8596c2a361e9b06098284c630a4cc519e25462eb672576304625062e5df20bbcbf45c29243d1a099d0ee382f1c10760a3b0fdd830ec77726298b545c5ba42ebe628ab945cb7242a3a5d92b145c5adc13ee09972085858fcea1609af0bde854cc133208253b858328c3d46167f0f0f824c416aa6d0b0b4298a644ef2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b04359d65c3c160acb23b5828a419526d9784ea9365e3caa1eb4bacbc582c3d364c96b2cbc256414aa1eb50f6a87e8c4e3149978aaa905a2e32f089504cc97bf2c32f0bbd0499829cc19263b510bf153a5e3b7231b6bb4bc5a4c41e156978aad8c7a456454697841783094189e16b70b1f821fc12fe543b0a8e9c3aaf92f21f91e0c5725e3fe60a9b264bcf0649e2d7497850a960ec9c1231f911948f062b12f0a151e0c82a6c1016086b33825825e3f3a7616a04bc2e74a7557f17a8bd825fabe2f543b1f4f5bc5e179e4f1798fc9daaaee2f557d20d555c5ed67617beb38bc253c3a7e0a2f0adf83094ea754b178a90826c2e62f15550fd19145cad9252853b649cc541716203b050582f6c7f054517947c83324c221591784059b2a2d22f0b1b0f8d8226c10161e0b0a8587fcc16961f8b147c96b1aec2f609b2a9088ca4aaf946178514824cc2bba5a48b50bc78b4c2414a1785038581c10760a3b0fed8289c2bf67b3934d65305ed2fa25d8ba0bc7b14f8d154179c0487be2c82f09330ff98202c1636165b222d876f2e02f080105de823d419ea154cbff3d08d42f7a1f23049182c8c3b7e0b3705ef85efc2b1e165f0f8b85afc157e15fd0612950eafbcf6d4704f2832d42a6a0a150f0a8205417ca4fa70ede856f485ce09c306098596c12b62b2304058782c16d60ceb3d73820bc8dcf1f230f5f5eb9e10020bbd0ba69866cdf4e17010f3e85a3285cf1cff2673820bab9cf1e8d0b0e9d03299cf50e70acc82a3c3d1e094f0fa79be9c2b1e0a5d116d900d2a1cf09970baf83094d2ce45670b5b99d9c2f7e15bf29b359d9ed6ce536705a787cfcdf4d6b678b27824fcdf4e15bea9b3c7afcbace23b53d9c9d59abacf0a3f04279826ca755756791da9c834dcb24e84a2b3c7dd42d1e6fa705ef5a59e189a1d913d339f99c3a7e0cbf2ae35f99eacce0b9f0a8f925d414ba544cab33c53fcff4e0a5d39065e99e180216290f2085fc43fe21fa9053b85f5c3bae17bd052e87d4cc0163a4b17a59b8a42dc97867861d858ec14761e3b0e838201ce7556067852e91a1280cf5fa705145fe9eb5fa4e84afd3c78a4e0056fa7b04d98ca29f4f0bbd058d87c6c1136080b0f058542c119608ab0b758206c15360ceb042d8556c1826081304e182ff4b34e167d30cd8588ab34f080105de92c9c2b320b990bcc8239c2eae088f0b478593c2a9e0b4f040782c3c2a1e0c450f0787f5413720bc530539ece43fb6163b041d878ec13f615870abd87e9c13f225d9190485dd42eaa09a5327e5829e2a664fab2c35827ec3bf625d9041d878ec150e0ba705c38c824b6fa6c6aa593c3004177a17bd304d82df42b0617830fc19cd1c858e1cff39138216419ce1f5705478253c181e22db0fc789ba4184a091d04fd877ec10761e3b0f3d87aec4bb225c9057889f64121d72278600858a4b38e48270bf88202419ae0cb71eea85f5c14ba1f530f4693bd47f7e099ca413daf1c139e092f0ee7828bc159e16cf0fe7829743ea65a85277a940d42c8e393536415af1e184a1d91359d9371c18be0b1f0eaf9dbd4db8f0a5d277a5371ecb8e1d3f2ae3c2974e1e965c7ba9d945ecb5fa081eace3c30042c520a410f288254410d20c690f2b85b9c2d2e0817061287644123a0a5d1eb9823c2b58f080105149f814a50a1d712b02832a2858f0bdf0bdf876fc2b1e165f059b856fc3e2e40b90bf78227c2d7e0c250fa985ef4d68e7b390fed858ec3a76083b0f1d82cec2d4e1fa70a938c824fb916b47a57e8db54157d734785149f51c187a700306545f51e16da363d04165b51ec3d6785b3ded995ec3d7e4a470acc82a3c3d1e094f0ea787d3cb0767e7b060788b6cd9f61f1b0f0582d2c13927efb052e832543e464034a523d8a1c13860c130bf182b142d8a09c50ae29411c11ce1757044785a3c2c9e154f05a79f5ecf4fa4806a823dae1cff0e6cfb3f3d5fe1e3eea1d17049b8217c127e0b3f0f9f8573cf4fa35990bef5ae1e10020bbd058d87c6c10161e0b04c585bac10360b4b04e49bdeccd0e1f75067a82bd43a2e0937042f824fc167e1f3f0ae7879bce4d61f6d19a89daec107d668784009f9ec2f46082d0fb6823b415420c3d271d58a1ed10e0a3f26439b3ec109e7e7aa643c2c6c10160a9b04278ce44fcf66bdb0bf15a21e2c521533388385e543f2a1e17051b8223c10be0c5f056f8577cb0767e7b04e79b3ec3b220c950f8d8782c169609c906449fbec163e1f53057282a1c2d0e083b051d827ec187616272bba5c41ef9f61e79061287644147e6e06af03c2474aef56e0785de9c01c11ce17570b478593c2a9e0b4f063e879f4a2da7c07367d945ec2f1d7c078f8d8782c10b61623060985f8c3d8a0a0f1a89897644ce648078bd18763ae00f7e7b06369b3ec16361f1b04058782c3fe608cb05a58572413920c8920869fbec29fe163f064a9f7ec39fe61fabefdc58a42f7a1533059e82c4c2e2609b32a26929d42d4e0aa9041d8771c104e264ab0fdc265c2d6e6efabf7dc5a243d124e3ab77dc8ed4dcb26e0d040092bec1512168904c0878243ddd4afb8514938ec19521e890b0487bbaf9f77d7b3bbd820bad9f71dbd0ade830f4650a080b0aa582724dd560ccb0b659e96c1416150b0ac58306c13d65edab7bdc20043e42719abbbdc28fcb075577b860087a3414ba4ef525699734c108e1e99041d92324fdb616f0bebdc2004177a1d9905cc8203c138a1778b2bdc20ac1456162b04058782c2a1608cb348d545ee192a0c250ec89cdf2fcf70c010bde960ece3767c7b042c83164181e22db0fc7832543e460a5d061293bd4691e1ef8be3dc2ef42f7a51bb0f0b828dc18be0adf0aef8273c3abe0c950f9182974184a1d91048e93bd4108e16470f239dbd41076153b059d87f6c2df60a270ad385fecd35a17f905fc8b1fc3e5e1ec5174c8204c17fa203b0ac1859e42bfa48c90f418c632e377623b0499546ee83760c250417506ee2c7e753b0b5b820bc3e464ababb5dc289c3c4e083b0f1d82aec2af625d912e452aee1802) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d3f0fef976bcf41e1cf6aed7c2524c35e0bdf0412824c42a3a71af143a87c8c2b9a4cf536fb5c6beb25e1dcea8d7c265cf95d61afaf57955f482ee1ff2af57db0bcca9d6eaf8bde823c415761ebb041d878ec3e8e0a270efd8fa7c17f236e3066185b0c2bd97caf84129b2bab95f4dcf2dbb5b2be177a410f04279173c3f7a772f04fb5e2be2f7a15330e8982c4c3cfe1f7f0b778940c5ca27cfd13c88d9329e5f25c90eb75dcbece5e569731c459cbea25e1cff0baf988bcf25e1e790a7f974baa65f0a290f14879a4b4fa4066ae97d8e244706410d3ff395c5cc2b609e527045e4be105e592fae4b8202c163674970ede544be12666c2f2abe87fcc18161d0b320b8202c14160b0b058d8596c14b6159b0ade8284c83165b70b117c59849d5653ab2c179b0beaa067ba30ede856f4a65241ab14bc8256ab05f1cff298787f3c179e092f0be7828bcfe821511064887f6c2c761d3b041d878ec16760abb0e7d8281c2af608070a9389764bbd638210f8a99a629b9f710f0ede9573e16364ce1348b5173e177a677723a7972a410161ff3054d82df4ae9e4acf0efb87fdc17ee16f704bb9a18c85ee1661057b93ca4d2a54acfa78b824bc2f9e162f051787f3c3c3a5f4f378b93d3c2cc27f413ef387f6c2c761d63041d878ec199e0abb0abd89764b6715f4fab27955f4a5914f4fb78b9dd3e14ba5156aba7c23dc9e2e09cea3a7c79e4d89e0adf0aef823dc12be0c9504989a5f49a9e1d5f0f0e9653a9a9f16610ec88597cca9f564f23c18fcc4b951594f85de92dac11e20c710bd8859bcf89e564f060994ca43ac64d6b0ede5593e1002165b04ad894b410161e0b050085b8415360ceb16a89f79af89f165f0f918d70ad89f5e8f0ede856f42dba690f21c794ca42cb6095b04058782c3fe608cb270482d2c13ca578f0efb9dc5cce2d578fbdc7827dcee2e530ebdc7ddc3cee2e1ff70b7b87bdca71f4b6b260b8b942871f17bd0a998328c2d4617b30b3f82dfc12621e1d0fd68751c168e083b051d87f6c3cf616bb3d9c952a2bd1f0bbd058d87c6c113665d704058782c2a161ff3054d833ac2ab60b7d06098310c3ac61cff3f8785ffc3bee0a7f0ebf823bcc2da6b0f04988787418e215bf0ec89023e96d608f0bf87d8c3c961e0c9535879dc3e10fe16ff25b59305cd2fa2e511ea15ac3eaafa174ca587c5984a592530f8ec887afac61f1ff70b7b87bdc3aee0c95260b950ecb6723e9f25b59ada42cc2174cb487c24ccad2e5af0b887c28a496ee610f8f149eff2821f084f3d075f83e86224e0eaf07d0c444b7e4e0f8f2e924daec1f0a290654822c4e36d460f84ae96e0af41f5eab35fb5683e13327636b507c58a42a6609b5046a833542cd208730a9e877cad81f0c010fed8541c2a8215b906625103e140e1607041d828ec144e15fb1f4f85fe2c01f0c010b1482fc42fe21f370b6b832dc13ae0999041296ce4dc621dc8b5fbc5adc132e53f6b9fbc2664520153f78baf853fcbbed43f784cc82094e5155df78b1f927dadbef16f10b5d828ec168e17ad05d68268c2dba23830509527de189e6cf72a7b85ef4e5ee0895061285bfc135e0c1f0e7f85b6413323331137487be42e86211eb97bc5bfc105e68f7217bc24cce7d659170ff95b3deceee54f7054a993daa9ef099120eb593dea1ee1fe5387b85bfcd1ef1ebf36eb821fae1ef7ef12df8543de2dfe082f0e7f83094135e087f04bf8266496d62e50b3bbc24cccbae569720f856ddefcee697725bbc28a41266097305098796c2ab61d5b1de18282c2a160b0b0f458226c10966efd38db5a5de14521e2930bb5c5de2cb6159b18c2585de650a41778405972a2fcef1dbd11c182c6c2e361f1b044d8326ccbae0a1306098202c14161e0b0a8582c2c3fe6098b046582aac2b5617ab054d8316c3d160a4b04e582f2c13560a2b05d587e2c3cd6418b3e5b976a410020a2905de824cc3a6615a30539855cc3ec60a4304219bea4a36e0ca938db82cc43bd21ee904c087ad4956e15e50b12832943e8267a8b8dbda2dc100151b78400828a43c5208e90ba88260411b272b72d5b87ad4154a35050bea56ade2a6a62b7255bc289472ed72b7840087484e48962b7be3c857942c497cb78400828a4c96e09810484825a4410964b7840082804198240b704b85a2de12e2436b0ab85c2de104a6952a85bc59849d566684a05bc2004130215b10ba0833043ae1773786098c614998967379f4f8af6a8e6f7b390e9d82cec2a4e3e9f183a5ccde986e1faea99bc7eeca6d64bfca19bcfa7c58fd7d37aaeb8284aba6f15330442826142eea0a050b318d38a8a6f089b0a858556c672d6937a188924ded7fa4bfd0414830a4180216290fc483124476a6950bb1bc5ef42a661ea30b3f82dfc19de09311728831c4157652e3041d85a142a0e09b52a69530de2f7a15330e8982c4c3cfe16ef0fbf8d12c12620c712d9c94b8c15761ebb041d878ec2a0e09a7061985ed414ea0cc50b7c82612d7af0c010b1485bc477820abb0aa0820ec3a122fbeb6ebc547439fe7156baebc8ed4b63155d7a0c58304acbaf0b1b044d8202c2a160a9b0aad8c612e3af1ebb121082732c3af0c21061c5075e2cc2159104179daac933617bf2b6bc270cd50966d78e8c82ad44b3208cb05658202c3c16082b058d8596c2c161e9b20ab8270c18260a1318c28ba6412c6418b3bab85984e8ae17cf0fe78233c199e1e1d0498948ecd2717757aaab85f3c2cfe1fbf0eb79d15c2f8a0c7127f882afc4b920abb041d8251c3e8e0a2d0f468f472aaaf795704179115c3d7d79578a8e873fc92ad6957852185d9292af16ff38abc26bca2af082523c95855ee8760932a0abd615c105e3c1906098284c5d32418b3a2b859849fe2087f060085dbc3d7e097f04d785f142a3a554924649f3ac5ab1745785de873e4eb1234b8a22bddfc49fe24848ac2bcee4c6309685785659215e98e23c18b82bc20ec2a7615a721415015e3f1258d2bfcbc74543e2a0c9f2dcb87fbaef2f084705239867410761e3b3ced56e5eb92e) (ReplayFast.packedGroup 6 0xb3018b14878745ca2767f0554878c54801830185de8580c1819bd01b43e83003ba032e990f2d8282c1656cd018fd1855543a09f501843fb64043c3a162904d785d7c12622e81520082aa4ecfdd90184d7825fc2ebe621f39f59a4dc105df101b10f825fb62031e1d1ce474406adfa154cc880c28a42fd238a4d080d8324672dc1018b1483135dc028e0104d495bfc3bedee018b1487aa4adfe08f6c700f680413edf6019c1095deb6c034b1704007580618020a270a93820ec167608470e9d8b5641399da018b1482664cdfe0aa90f34a300584020a957100bb004135de2018a8e821fb440308252c8f70806403e0a95660082dfc175e091d7600c20942c62a400e600da0fc95bd8c0185148c66419525bef062782a55c001a4018b7887aec3c760c7b0614820a418926bd6f400c3004184a53371f4f830a4105223b52ea9640063c622942f000c7afcdffe201f0e7f858fcadbe097eb7ffc73fcc7fe087f0f18854742dfe163f29ff85dbc2f8a5d930b7854ffe3baa5adeb1ffc21fc3c62151d0b7f858fcbb265aff0b78830a4184a0b09041787f94183d49ff841d87e1ae3ff165b0f2d8202c14161e2b05959bbfe100a7416a77fcc9cc145176ff8be289722adff0997337fc5adc8dff14ff207f5ebfe40121f46ad7fc7eec14f6083b0a9d87f6c144e16473cc95f3fe180216291282993fc2a8224d13cc9593fe3fb67583041d963fe2b761fbb0444830a2e1ff1fdb1de0820ecbfc540ff8baf830042c5217bd04cc9c5fc2dea1ef50afa82f7cf2fe09cd04238291c8a7e083b0f1d859d43cf61dc70f5d82bc42cd21e190fc485a72f2ff151d048e87f7c403e0c3eb8bfd20fc94fe1ebeb0bfc7c2c1916080b0f0582a6c12b63184bb3fc58a415761ebb041d878ec3cf60c7b1682529fe39fe643f3e3f85bfcd5be082ebe3fc79e49d566abf0ec6833343d1a0b8d0466936fc152a0c010bde92d448a7e15fd0f818740c5e0a08010ea0910fc2a420b21043f9b75c14622b8137de85bc42f8a7dbf0ff29797afb7f086f040f85d8c59094dbf8400879fc3efe66bf0ea0828c4887e1521054a914fc590a17630b7785f142de261310f5d9af5c3c762f12b35fc3004b6be15412a1f87f6ad57f0c010b1485ef42a66633f04f292d448a7e533f0a8e827342e06160d2daf820a43f760c7b041d878ec3fb608bb0f3d85bec3b8e1ebb0aa0859a456421db10be2829842e8615fd043c85c4cd595533f8f3f9280ac67f613f3d6f50cfe108e0a47041d878ec3fb61e7b0f5d9647aca7f71d70b78514fe2c5208470b23820ec2a761e7b053d8b412c27f08010bde854cc162617130f3f85474987e1d410b06910fc139a787305908591c3f5e153b2f2f829ec2a3e0a95314c530feb6be6b532a1fc2a545311643f900f9a0fa887f080104c08bcc43fc1683fa4ef825fa907f1cff0b7f82a5496a26fdf0f5f5ff7e10520bd92daf5bf7eb3be087f0bde85474b7be3ac1199982f32b7bf162904238291c2c8e2505041d878ec2a7638050f3d87aec14f61f711a3c859a28bbf77fd0a995e77e5ad61e32acefc807cf1bd69dfb26f942da93bf163f0627830042c5256df05f885fc414ee0b37348882f22adbf1ebf0b7f87a34f5bf0a953a5956b7e2aaa1eb4b56fc2254b7f94adfbc6f87afae5bf0c010aa09634c187608710f1e8a7cad9bf0c010bde821343f1a3b70b26fc59849d5642e8bc6fdae7ce1be1661275595a12e1bf0c4f0600858a48ebe1e5104a882d9c2d2e0999048e9b86c3ee1475f8baf85bfca6bd5b5f86249015ad6bf0a132ea48fbd42cb5535f84fb826649cbe163f06009697c12fe091d24649de5c9de9455f85148c6646d82086306548596c13ba15d104059d84cfa915e5fb309825643ef14e5f8600858a417e217f1065b9527c17915a5f8b3a82094993e08010417825fc135e4eab15028db0410c6165b0f2d8202c141616eb0ef5830b4d03609810490830049dea1e8d04238591cb79a083b0a9d87f6c14f615410e84830a2d73f31d50baf830042f7a6e9f042c8339c3eae1e770fc782254184a0999048e9e67e4dd209fb0efd82fec10761e3b0a9d879ec3d760a7b12e05ba7e18021629394f8254416ce1697061282664123a6e1b05785ca7e184a163f04fb8225413324c9f2f7e825fa993f0cb7157d9527e5ff24ef4b24fc5ef43dfa0a770ffb87dfc913f0c2538cb5c27e12926bef05ce87e74f03e1e790b7f9e47ccbae1cff0627853fc3d7e175f064a87c8c2c7e6ecd2a968265c476a5d1f8600830942d6e151d32969c834ea5a419cbc8fd9c5ce23d591f8b1485bc4d77a255cb88fc73fc189e0c95370f9c7bc3e46761eb70fc265cac3e761f8b2f9a87aac3f163f250685d7c2d6e0c252b2d5a87e8dce163f0b5b9fc5c3d7d621f8ff98742c10160b0b38bb5b07e144e17fb3a0fc30042f7a0bf930d685fe2f03f501f04175607ec21e0a28b40fc7ba4f60a1fd0b80fca05c3fe5501fae4b82854eb2e4f1704058782c3a160b1b0b2d82b2c3a360b0b3ba256fbe44f2166ab5f7d46a4d2de327918cc876f42b7a2a053ab7935bc39fe456f3c97879e42d6e0c2528f79c7bc3e4676eeb8f7d7ef43e2d51ef84cb99c5cedde1d91337782a3c18be54eebb77c2f7c2b1e54eeb377c30042f7a0c4f2a7785bd43dea1fdf061f878742b9a0a4730ce878ec3d321e311858553bece2e7f6f0aef8757c2cbe0c950ec887c8cdb8e76f531b782c7afedf436f0bdf82afc2d7e0c952a1d8fa7cd6de166129d591cdad6df7ceb3e7e95dd4113e636f85f29382286df1d910f919acec821a4696a6b7ca3e4ed91756faabe94ca4d85e564ea2b7c28a4187a532f06545a5bec35e4e6f3737964bc2dce08cf066b8303cf95d6e6f8612989ba9cdf0c010bde85bd43dea09f5058b854dc18be1d3f0fef976bc195d626f84d7830042f7a5faf042c8316414b20b8f0ac788b6c3e460c950498877e45bd61dfb063a878ec3d762dc8afd7c5adcef5d6faf99259f1629f5f7a0f0abb5debe180217bd28d785bd43dea09f5058b85a3c18be))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9f5670c24c56a82d5410b428268c1506f8e10a88832455182d0412c697e3862c5217bd30ce9234c82fa479346a0859a4704215fd05ce82aec10e2098d3bb5820ec2b9a09630fa385ab42bd9ef61860085ef5bac2619d53b085bd43dea09cd0fe9857334ec316292469859a410e2d021057882aec10761fdb0b7d8771c144e0a5d58d074d8611960acb04058782c1056160b15038c7e4d325dd618600854441922e9612c698550410e21fdb061d820ec14760abb0f7d8741ce6e299616810875bb32c3b7a1323a7a5862c5217bd047e87f7d6a820c395460873ed4a827370d0b0c20052f4216610a8883245d4c20caf05f787c7d3a8290414a50820ac2c56c4410b04a99861016150b0b6887fcc2e9609810f4482b23d4c30c0105149634c2a8216e90fed830ec10760a3b055d87bec3a0edfa14ea0820ac18560a2b0b158202c14161e0b0a858232c139609ab053585d2c1952770504aa87ad5a0c2081f054f825642c121725063282b23a0c308717bd0833c416a208e90b0487bbd4f02086eefd0c2cbc3a5e1eaf0438bde85a042152efbd0de19d6f4308c50671829e32f430c010bde85a7dd74216f50f7a830fcc33a0a5d04e67ae8727420a5d4b50a52842d5e1faf495087abb27439da10b5787ebc3d5e619d20be9f3ac14ba7992ced0c25554f020a5d7cd087efc3efeb5a185b79764c2de20af1051887ec4176258d2fcd0d86755342083b055d8ba049e5da9a18fed85bec3b8e0a2758d0ffa84b9a6799304c6856343ade0a7942a07fa86180217bd0a9982c4c2e261cfd0b77a150414f20c610fd0826732d43151f0ff7a4a84103dc6a18b1482aa43cd2410d43e0b60858442ab21715087c7c173e0a9f064fa4a86bb262e80f150f3c842de20abb0f5d820ec3c761fdb05138291da94294a1065785abc3f5e7992ea50c2fbdde4194a184008295412b290416850a75058882082b0615a188410160a0b04c587a2c516215b0e850cc7e415c21ff30b058202c3c16168b0e95824ac17a22218f790c547cf3261feee790c30043c6208310f3f85abc3fde1fbf0fefa41043ade0c7112e49ab4c1576158d15fc6ac862cc21511619082d443c6216af064f87fbd2082c440e190fd484187e0a9f0f579fd053a821fdb4310820ec3a6266d2fa90c28a542421f1f0f7782cbcfe820a554ea087f6c10560a2b041d8202c3c160abb0465829ac93d60ca90f5a8775418dda1218bdebd8841576083b0fed85bec2a0e7f41057ea488414f29440fb10c33c493d61d314310a750429f21e390a97618861452082b0b158202c2a1608cb0ae585d2c195298c10b4487cf413919221865782fbd2082096ee110c30042f7a68935ea08281c2c0e1511041d828ec3fb60bbb0ee38311cfe821e490b7a87bd42bea1ecd0be982673b04317bf055f85afc2fde089f05ef878c52042d0218f2aa9e03204317bd0a99855bc660649eb055d85aec10760a3b0a838289c174e0a6704628338c15c615fd04398564c3bba71a2c3e0c30043cb2c1c155e082afd4e820aaed5e0ed70507829001057885abc193e1fef0fdf831c5878390410eb760f062f7a16bb0f5d828ec3c760afb0523820e43a4609830be66d70618020a290b3082f0439f21fd90415828ac39f6080b0f05820ec11960a6b0fed832a4fe820caf05f787c7c13aa3cbee0e0c28a42c621ebf6e60b1b042cc21cf90415858ac1016150b046585d2c195209c90af4b36038d830c010bde85bc4157616bb0f5d820ec14761e3b051382bec2c0e0a471b7482a0c187217810b1085f342dfe3820ee60c7cf55982c0c104bf6b30618020a290b3082f0439f2082b04058232c2b960ca95460833c43a62169f4c60c27542d121fe8d460c5ef4157616bb041d828ec3fb60afb3fa0823f41871c0c1860085ef42de216bb051d82bec2c0e36e90541830e42c421e8d329f75d06187215fd0b10923ab4e8316bf0bf78227c3c6290410ab78cc0c93d60abb0b5d820ec147616fb0a8382bed288208c50fec8338c2b020a78dea0c58c465e216f0cea0c53e439f209593149735063c7214f8c6a0c78746b91f541840e8ce5b6a83d4416aa0c58a4140e52e352a0c20ec10e22fbec2a0c5f15b282200912e4765062c521e7b1d047a506100214f92488825949fe21d21221f7450610d60c6b05358202c14161e0b0ff9878ac15560b2b04d5828ac100209590fbc9b84439f209810ba082d05ee021e050b12878e41009da418400824cc12b20a550f5a821ac18d60a6b04058282c3c161ff30595826ac14561cf93708826042e820b410552829cc1609f441860e8a814e7d5d44184988221328830c71323a791062cc20b516220c256414aa1cf9041589864185598418b14824c4b6720abb1978820ec155221d0e820c21c4e6e190418f6a878e44531a04184cc87874184a799effc0cf064142a583b0acd8f4a463f1af81bd7f857b39f0377370ade63e06e02e1f6b26709946baf030c1d05f09266bcf0349eb0ab769e063c721ed514e461e06159640030f058582c63f19b818b148289c2c4e1e276b00905f410760a3b0f1d85ec42aea08470463855ec3ee209cd0f1887ab4d71a1668e6c0c28a50b0209e9065482b2ce9d61e0b0aa48582cb8058581f4c09d9ac12660a6b0f8d9d7e3d3030933043582c6cebf189818b149dc4c9472166912ec820ed200216a70eba92a63fd0317bd0a999d75ce9661fbb0b3d8b3bc3b1a083b059d857f4174e1da70ac989c4b8d038a8105ba896fc3cf60b7b041d82cec2d4e086722ef62a062f7a48990a996ca062a663a4b3cef8d2ebc5030c010bde9f7f4926e0c290414879ec12f6393b0624820ec1476177d0aa0827ec3df60c211a0c692062ebe4b511998b02041386a0810b7f873fc3d7e0a230417ba004926e53370bfc9ff7c7275a0818a8e8a9e3810308010514a7c0410a20a516e8067c06109e3199150282add6e018f019c108d9cbee0309590b926dc064b32e7010b7fb1c03ce0340ff0f34a30038e0373eb0e7f83004105ee801299b8fa7c185208290bfc83084b6bd) (ReplayFast.packedGroup 6 0x81d28d476ec618021629393e8cd443f7e0a270f138549c10761e3b059d82aec2af61d3b057885bc42f62087110447b6c6180236f10bde736c63ab20ba30fbc87f8c3b0a0904cad8c565c3d6e2e91058d87c6c1936080b0f0582c2c3fe60bab0f359cfacb6d1f1b1997c93aab63630bbd0eb187e142f0a0b7d0eac8241460521f78df58c232c101686b0cf58c7b543c7286b1040587fcc155615ab0512ba50414561e0b053596b7b0d63086b2d6f7eac62a660c730fd1821cc3fc61d5304b1877cb1563772932217cac6173a6442d958c7e957962081d50809c27cd3be4f29608087afb7963d9516198b62c43d7ec8b10bf687fb43f7e1f7f052e9a54cfe8281d10fedb4d8410760abb6028762c76162f7310fbf87fb59163709f34efbc2c6ee528e00d858c28a4155e16bf6a6887fb45d3209d5384f9a77c63325697065482bdc173a1e69237f7dcc75462ab313b94b04042fda1fed0fdf9764dbca216f148008257414627cfed598dc27c2fda1fed0fdf87abd294290410f34829756b41c3318636bc4c43cfe0abf048ea94c42d5e90410eb7831c554620af1055d820ec144ef600d298c28a42c0ac9310b7b9c27da6c2ff110b74878a5d921c9318ac8825749865f1318f0e85bfd1ba2709f69b0b08c534620aaf7ff08256414aa90414a508cc0c2ade1e690b04af14570220abb18fc820ec3fe621d10405858e410561f78cd18ea8c58f222e50d518c5984b326082b06158202c14161e2b0595a7b44135dc2318514858141262ff110b74878a413aa16895018be0c42cc27f412cc9a18843fb61d31041d82aece6e1f8318b14905f45ca2433f24698e0842d761669051d8235415f616076e48a85434063162943e8859845ca248d3055d85aec13761669041d828ec2a7608d50ffd82e9c3ef60afb0b03bb7430fa359934310828ac3a621e0b39b894b8c14d60abb0b5d826ec3d6a083b051d854ec18aa1e7b0ffd82e9c3ef60afb76e8c299c2f0e320965a8637471da216612cc9820ac1856080b0505878ac16569ed15768a074415ee69390f0887c443fb6163b041d878ec15761cfb05038201cbbd581d1bfa0856443fb620096f2867b4612b29041377f6bb462aee1591055763b4682fa2e513e7582aec2d761ebb04dd820ec14761e3b0a9d879ec11f616fb0ffd8541c174e16670edd87dec15f616070533831ec148e17871904a7d44180ae4d10bba85b55a9a21577367582abba9a30a5568a08f2fbc9a317bd04daa6344704279934780aa5442aed98d18600854cc15ee0aaf4820855bc660699610462991d42b020ae30fd0821cc3b920ad5044467d462c5215330498bd80415eecb5104da8335411aa08730b34821c42a7a715175a89b3c415c67e70f5a8c238c12a66a0ee5a8c5dd4ba6e16d50f2cb0d442ade1e391a4c9365b86a30c010b14854cc146a16350b34821cc3bba1663047982ba42b2661d6eaa8c59d412ea15b50fda87c543a2a0a954e28827dbb2a30c1d39f59fbc4b189a951c820875dc7086996104628563419c672510ae668546180217bd0b428221414c6d740ef28f594415ee0c1d38f59cfac2cc2621f172887bdbaca30c4d0a8eb49442aee2dc934ef8544419227f410ff687f6c3dee083b71c8bc94639f60a072ef57494612b290410ebbaf1443dee1fed38ff8ba6378a32e817220927ab38a3709f6bc085fb43fda081d0e7fa5f850f220c3f0fdf87dfc103e0a9f0b5fb4d85af22c051060287fec100e083b0f1d82974108e163b0f139fd04f325c05185148581412622dc97f88833c42cc21e2904ea874c50c42ba110e7c75e461576083b0fed9fd058f230a5d2ec961e47e622eb910f8f82e7de7220c9ef5c8e76442a3e0bef0ff7bce47c7220a050602b3244b671e3918ffd8201c10761e3b055d858ecfe822e80cec8f4d8563220c050ffd8201c10761e3b055d858ed73227f41174089725878216aedcc8c32bd244209594820a52844b9216090b30ab78363230c01051485ef42c0aff110b74878a413aa16896e4885bd413ea0cbf042082bf43fbe09315d48833c42de249eb0e9885985a222096edd48c58a42a660abb0b5d820ec14761e7b0ffd82e9c168e1669050282eb418e21ddd3f3882b8c10e5dc91c448879fdd923e4915c48b32461576083b0fed8289cfe8238212f03792462c62274306189fd4df12315112c696e24619e216f124f5874c42cc2d1110eb76224721222e812d9c96eacfe819091c8888c7e43fe6080b04359b65bfe230a290654858242caabb115c0882d642eb22f290a7c820ac1856080b05058ca143d1609cb26716ec4663f20ae10ff98202c2d161ecb0be8a1443e6230a290bdf82afc2fde089f05efb4d85ffc216050498be44463f20ae10ff98202c2d161ecb043585f44db2e0ca90b04859550a2315dd04747e4461452aa110f34832a413aa16894888833c43a6233036888e18859a819111855d820ec3ff60a050ac2ae84439f2082b0515858ad0c42080b0f058542c131615ab053585d2c2b621eb50564874e49909ba1185ac85d645e521e5514e46a846145216290bde854cdaa82e011055d820ec3cf61ffb051382e9c2cd20a050b74832a42c1216555c0887964130a0a630b31857f410e60ce30a9e8254cf091b8118e7c830ac1456162b05058782c2a1609ab053585d2c9c6a1724f008c58a419e25b3904388d743ffc30c05055787fec12b290414a50820ec2c120abb56f0859845d0197e1e350a3b842f7e0abf0b5f85fbc113e0bdf6af082abc12b290414a50855bc2c12ade10b308c7e45d021ff3055d8202c1076082b6ca0858e494f9ade18400873e58882082b5330858ababc30c010bde824c56a82d5410b4282a0c2cc6b1e105e09d38c187217b1057d91bcce6e1b1e18b14854cc5d0248d3055d859a4107608710a8382e9da04208730ab782b8c11898ee1d0b0a4b84187e1fbf0fbf8207c153e09315d70829748f25bae18a8883244fe8258d30fed820eda0420abb05b787ec419e192e18bdeaf385dec2151f05f7ab3843fddbce18bde87c7c173e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x156f0557a63242cc27bdb18ea600a63d2e0bbd0499825cc2fc697c90b3082644b462174d15498310dcd1197c9e5e4826bbcf930ae7046bb4d24179d87c98b4a8285c106e08df79a48597bd793ddc9626482f4b97930b5f0f4ba17243e960b0b0aed8774dbb920bd2e1e4c2ef416fa0c0d062185533bb930bbd0499b17241636089b04058542c1536155b05398324c9cd617e2e2e4ebb24126585c98400828a5499209f10af8877c4136e1e010580874dc3daea2890f6482254133282c9536482f4c1266cec9040582c6d5d9316730ede73b262b560a930aeb85b647ae2163904dc8d2fb4d930933056d87b6c13b6080b0f058542c18b61f1b04ad82a2c15d61dbd0ade85f857312174d0ab69116b05931dd3056d85b6c10160a0b0ad5826ac3aca0bd704dc8f5c43cb216d90b928575b49938b490f5f7132615b61edb04058782c18b6e148cc64c2ef412661dd3056d85b6c3db6080b05058782c155615ab062d82f2c13561f1b04ad876f42b7a2a930f6e85afc157e7cfd43a4859cdcd121fbd6544aaa230e930a250bf782c542db21ef90b1c826e42aca089ec5a4c23fde693b4490405b4d26177a0933054d8316d92921dd30b6d87b6c13b60a0b0f058542c2ad61f1b04ad82bac3b7a2a930f6e825cdcd1217e30fde8310da202174ccca4c300c2a9a4efd0fa672526177ae1490f0587b6c17a692096bf8785263e36095b0ede8aa4d7311fe498400955f4d61e15c932be87d3413828300c724c2004112a0b150a8aad12410161ff30465856ac18b692492abe857241392b2490f4f8287c3d12d448d924d946c89367de6c924c57dc7daa0b777a2487b6c3c161f1b04ad876f42b7a2a935cc4b2a25cd11f449854982f4b6893f8490499751263c120980ca24c24cc189ae849054d8202df0930b1b056d876f42ce60bd2f424f01c50e120adb0b6d87b6c2bb6080b05058782c16161ff30be582aac2b560c5b05e5826ac3e36095b0fa5876f42b7ae7890627a6e23cf1316612b4285644b4621d910f6782b9cf7b59b898417aa6242ebe0b5f0b1f826bc2dfe0ab75ac4a77c43dbadd8904b38765c3f2e98f0eec4c5ef42a662a930b5b853fd2fe2f58986519d8db6b130bb5063a85adc132e15337cc485ecd55e1f9898a7fbabc373130bbd0499825cd81e2e688d4c4c79d4112a0b150a8aa8a255d12fe890fcf87b7c2e5ea88905377fa26177a093304b985f8c1086d688d744f7224177ac7097d4487ef5ad131e971549b9a2612661d3304b987d8c2fc5fa8985de82df5d5121e9765447aa263ddeaa898b129b9ab95130a2905de824cc650a09730af49a55c2fc5a2898400828a413e215f10f648255bb9130801051482ef412661595060b87f5c13de1d1f0fbb855943aca1e8904c082ae43c121fbd0b92954442b91a889849987e4c15e6173305de824cc3dba09730bf18258c10861f6305be877f5ce122dc9055d820ec144e1cff0bde857f466a24e96f384c225c2e6e2a92e384c59cc126587098b1482ef42a661dd305e987e4c1126a9090bca87e54151e0c5f056f8577c139e166f0f97876459a120b150a8a857bced2e0b1ee684c2ef5741215ef0b4982df410a60b1f04dc83394150e1687041d828ec13f6162750786a426180217bd7d048216418b20a59067387d5c129e160f06078243c3b2296094f04c7be5dc1309fb0afd820ec1476d9410b0382354d125960985de82c542a2a1d0f3b4b85c3bf41316b769046e826d67216d90f838221c10760a3b0513857ec66a226e8e904f8824105d9209fa7882ef3c41314ff0bde854cd60121f13052b8795c10ee1edf0fd785bbc3b220a930a8f82c542db20b5505d287c1c110e083b051d879ec2d7625d912e48b7243efe9f710f3f6c0262c7ed1f14ef8befc439fe1d9105afbdfc43dced0f1044b8324c177a0b7d04218b20befe30bbd73f8b5fc619260b7ccbf8f43c410fde7f185de8210c5906e8f15a787efc6162a15157ef8bcfc527e20bbd04f79da5c3a3df3f185de82f9ced2e1fe6c9f8ed3c4177a084305be85a4c183dfdf185de8575ced2e0bd6cef8c30042c521e5104a88554410ae09e70ef3876442ee20abb0b5d820ec1476150705138581c66a2324b0ada87ed42e8a0af90442747c61802162905da831d43cea9af10fc8825442aa215670b0b8215c3bce1d915a7882ef412c60843046282df43a0e1693051d971642c4e3350cd78eabc599e1eaf1a80d8976355e317bd0a9982a8c3d460baf0677876444bb21e7b04bd8e78c10760a3b05038741c7a0216f90fa2733c63b22a4f112ec7d3c61086b4f18499859cc14e623830bf1693c63cf6157b280d820ec3c7653eb0a97663c7a1e20896f478c2b5da1e21736e478c20043e820b410f026c3c67fca0800e878de9f44ce590f18f058256c2fc5a0f199a88ef5b81e308430bf1603c6138a082effb8c590c2a99bf71861e87fa3bee309dd047467dc66b325697058d87c6c10161e0b054d87b6cc32e23c2f3b8ddb24540a7afce3b8c558c2e1a1f6cfdb8c31c43c3aaf8146a066dc6139a2cf90ed66adc62c7a1553054e62dc6152a4b5161b8820bc184a493734be826bb86e3080104319157d0ae216e904c082484105ecd71860083094a66ee8011f4f898c4185258d3061085fe30ae317f504e89ad7b72e315d7052abdc0332e316610ec89fa1411adc9719dcb82d2b12e30af705b38255c2aae1e770e7b9a77d8201c1718b4ca300302e349b904997f9c7bce20c230417779c610020bbd0499b01c5c8e215350b9a878542fca1615060a82b9c11ae09775dd89e83c7bf21dbd2e548202c3c5608ab0fad8ba643cb6095b05058782c17960b2b0f6d874cc2ce6097320d48274c100a1e530e828cf443f7a0ac1066c791c61266f0710edeba1c41016165b056d9d0ec1425e871849982a6c2ce62f192ed47c1c61636089b04058542c1536155b2ed4701c616660932c038c3004185220050fdd829ec2c1a083b0a9d87f6c2c8e15410ac682f332f63c7b112cc79ec63d8a09c5046771ec61196080b0b2dbd5037763) (ReplayFast.packedGroup 6 0x163f04cb8313c2dfef9598a7f826bc39fe7e0eccacc28a42c520bbd0499bb16544b20bf70efb873dc3fee1d770abb879dc2dee09570aab825dc16ce0c9534be92dacad2e25e30e9887ec42cd21e69452c8202c16361dbd0ade825cc187a17e37a4c832a314b30bbd0b758206c1536082d63b882df344b308010514824cd7d3216e1574cad165dfd1ec59841b823dd3532efe90b70ad166aafa080b0e859905c12d61f6b05858566d8791b8598b30b2164139e09915f4c823db90b317bd0a99a76643b9e162f049785b9c145e0cd7060785f3dcf620ccf0498b7664152a1e5d349c82664476a1fdb061d858ec10760a3b0f1d85dec140e15870fc38751c164e16a70e83855ec2a8e1fa70b168c82410e615532c84830cc16063212eeccefa6412ed9d9984c8a9a657d320bf70efb873dc2aee1e770aab82d9c192a697d3d9c9305c3fb6163b0e9d820ec3c760b3b04fd8281c2b0e1d470fe38329c2d4e15470fd38549d0d31be998400828a412669a99574cc27c42be2a2893734924841696156304b9a43c34d3308774d4c87fdb0d33da990b7b824c59531da99855ba6a66177ab2497a4c9f79b953317bd0a9982cf417ee1d77494ccc8242c5a08731f4f8554c2c6a6feb041985dd42f2608d5053185a0c73d1f4998ab19092369339f190b30a126411aef1e904a4bfc6309330991604cba2642aae0b676a747a26610020a297f8c857c42e52a2893a38828f42a96080b048d70266106e08f77f8cec925dfd25feb362867c662a66d3190b17824bc145e09cf0be7b9ec4199e1fcf0f0e824c418e208f1055d820ec174e16671904821cc2c6a0ae30b1e94303a6330c014774a54642c821e410bdb829dc3e6e16d704eb832dc192a1e1d0498831c4df5e47a9047865467d2320a8f062f82b7c2bbe095f0f97859bdaad21d5ef48cc30042f7aee19750c8216414b2094f0b0782e3c121e1f8f73f4824c418e20c75297182213dc330c010bde87bd413ea1d3f0fef832bc12de0c3f51748787412620c710f4c823c440127c3cf50cc32542c52e819054c87a65883216690f3d820ec1576dc1905bf87abc3efe4c16ee0cf30643cfe1faf643485bbb9833b4190b3f9a5f42d5db4198f0ebdfa412624c172da9823c3883309ff0bff876bc3afe0a7f4ab4823bbd033901904ff85ffc3b5e1d7f053fa39a411dd901984bfb7fa43cfe167f0eb785abcd2fab4e8eff4cb9442dfe8fe8f7f4c7fcc1196557d592463fa76fd2f7e985d7bd3a36fd317bd0a99bd62496d5e7e98600baba42f79c7e98400828a4177a1edd164185e8c3b7a0b1b0b8d87c6c10160a0b0f0587fcc155615ab054d87a2c179609ab0ef585d6c17b60ceb05be8d6dc16e60c430ab18210c1486174d0aa68c0642fea09930ee8824a4684e09810b12874842ec9f1e98ee785b9c19ae0c0f0be7825ddcf620ccf0fe79a4e412620999063887874ada61fdac774c30042c520c4105208794412a21d51042b8795c192e09e70b4b832558ad1eae9842c8316414b2094f0b0782e3c121e1f8f0638a610345d315330e9f85cfc197e1fdf04b7830fde4d2b1010571901241575f4e9eb34854bb69d30c717874753a613221ef70b7b82fdc3bee1cf70ffb875dc2aee1e773d9c832543fb64c173bb17c3a62c524b6b35b585dc42cd20c31051abbda413f65ba9041d82b8cd81def6986008ffbc7d3e092305918549ca82e0b3b0adc94a634ed30c0104db82edc10ee1ed7056b9386c86224b6b1f4f8248c16460a270a93820ec1676173b0bbd827ec198e1d3b2c0d8ab54a82ded698ecb87e5c14ae7e0f0f737d5a61322082edab4c26442aadd569864aa55a63c3a093106389023b8ad31e1d3757615a61946f668fcb4c200413020c0d044685533d2d31f9104b387d9c142e15170ecb87e5c14ae15e70f7382b9c112e0a97064a831c5acd24c1739b88ee44f6718e69a5b5ac403ecd35a0f05d76d9a61332dc68eb34d50ecf9fa7ceb219b699a63b921e5d299b619a63e3225990aab82b2c152a1e0b0f4d9062c630a600ef934c30042f7a1ef504fa87f7c195e096f061f87715f6e1bc69b84fae1a3b8d31e5d5980671a612661d33055b824cda8d20b190f4b90823a8d3e469229b8d663c8d31e97384f9382570d232790ede6e1a6f41e4faf0e7b879dc2aae51aee434c31c43c3a093104786c1a610020a294854a16a410a216510b00b6ea43ba60adb0b6d87b6c13b6080b05058782c2a160a9b0ab58256c15d60a13060985e8c2b46c3c8edd4e36a42cb61e5b04ad8202c14161e0b054d855ac3bd60ceb0f6d82f4c177a09330539859cc192608ad05be83035fee18da985de824cc14260c130421829cc2b462ca905e9616a725521dd305e9b01c5c8e20a29049982c642e3208b57954822a543520a730509686a61266165b0f2d8256c2ab6080b05058782c2a16091b054d855ac19d6089b0e9982ef41266167305398324c2d7a0b7d0b21828f42e9a154d379095bf3e5530b5f1de19855c142592a98514824cc15b616db0f6d8276c10160a0b0f058542c11960b6b054d855ac3e36095b05758284c1826e4716c548757416ba16bcec54c2d7c10020bbd0bd189664630a1e0161e487ef5329190a9856285b143d8a09c50ae285ad43a6a1f35065aa51250f92dd29469487bc412ce0c370adb82cdc19aeb44975e48202c3ba61ff3046587b6c2bb61e0b058587c6c3e961dbd0ade9ebac55268e490f6e8555c1322600eee94c7e442ace161705cbbcd243e2d8d29cb14a24a42b2e1eb70f27854fc2b5e0c2f1748826fd97920b1b04c88202c2bee1ff37894624a616bebe28f894c5c6c3e360a0b0f05855ac16960ceb0f6dbf92417a5be29cf1487a5dd7919e2985ab878dc11ae0ad765e482645bb925d395144658a6180217bd0ee982b6c3db609db0aed8202c3c16150b058587fcc11960c5b0f8d8256c15d61f4b1748876f42b7a163f74148216418b20a590fb382d5c191e094f0ac78583c121e2a930f6e9ebac3f1e0b8f0f3b831c413329840f414c2d7dcf9280290b8b856fc3a6e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32e9051372216155615ab051287593610b080104c087fcc10161f0b0aa59d703010b0c010bde85834141a3b70cf82c2e7460e9ef05aa1d9f3acf9fa970505fc85834141a2448cb82c30042f7a543b3e759f3f42ff2ab050ae6826342b1a3bd4d582c291cc33a1e3b0f4c87aed2001d305852e8c1d3260b1f23417ca1fe43c5ab60505ceae814dd0ab505055b827dc80ce517b3ca0825fb6a0b08630ed1a381411a6203b0ac1826bd7bf223b50fe2b84143b9a0b8d1fb8989ac2ff2320905fd8e4d56501e105cf0285fe4e83e1ed904ec8289c93fe1d0ccf02c5ef413f60bfb7b028d2eb1c0b0ab77a7c7d8162d067056db02ee014156eda05430279816177a0bfd0ffe82cb30c0b4f2904fbae8161722b3f8ed02cd6641636171b044d9573c10160a0b0a8585bac15361e8b0ef582f6c2ab6cc055e02c7b742f462bb70616831b4d42dcc0585de87b742f46731505be87ff42ffa3f8306569265c3aaa1dd0dc02c2add7761d8058400828a46332e7f9174c9db242cb61e5b0ead8202c14160b0b0f1582a6c1656084b6bfc87d443e8209710558832c4100a7e69065475fe6440a3f851b5179fe712e246ff0f34b05c30ff3a5f905c8aefe612bab3f8edfcc7eec14f6083b0a9d87f6c144e0bfb163f6cfe6b6d61575667c64fe6184a151d2ec98eb047276fdf992ecaf4037bf317bd0a998211c2c8eb6f9041d854ec3aea0a2705d38569cce321e32d2fcd819c14baa2f8c2fcc211c3c8e083b059d87f6cd83de9f9858d85c6c1136fef904058282c2a1608cb062d87a2c3f16760f0fb17fbe614520b1b044d8202c2a1608cb0fc5832a419622a32db7cc5ef4108e16470f23820ec2a760b3b05dd85b1c3b8e0a2705d38569c2ff60b1d1904878cc2ff20bf92cac9ae6345f323b52e8f821fb05f31d190f8c87645d9f209f6ce7cc5e8c9641ecf9bb9496dad99f31d7525a8bfa03e9f3709f04fb6d3e63cba391eea7cd2d45c50194f98514adde43a320b190b8c87c64113208b553bcbdde568f20801051487e4410a20a5104b387d9c142e1d971af78759cc5720c2565ac874143cba086352408225beef3977905146dde63b7afb790ade65de62a2e1e37065469de614520ae7046b832a3f6f31edd0f4b85774145216290a99bd1e42e520c3d304b9185c13ca672978bc829a42f2a1f950f0b828dc151e0c5f056f8577c139e095f047b8757cd4f209990f0e83094ac3215ef0af282c7c149257031bd082a1c10762020f8bcc30042c52163f7f3c859043f5217b7053ba49e3fcf316ff060085ef5ccf2085906738253c181e1e770fc782e3cd4f2a040f33cc54cde4f217b3042b85edc2cfe162f05bf82fdcd4f209990612b71a3e4f314ff04cba09e524f30cd75ab497da48c522afac13cc27dc105e6a79242c821fc12fe0c255980731e690b24b5166b87d1e61452b479855b832a3a8f390b9065a82ad42a6a17350f4b82adc126689b90599b4ee416be093371dc8c664540a32793d7e876f42b7a4eff2d78828a4177a165b0f2d8256c10160a0b0f058262c3c5608ab054d87b741656156b067582df4adfaf9690aa68250d91e20c4304028791417d2b600e9dce0ee49346e3b9de34914dd51721dbcc1dcca81464f21dbd299482004177a09330b2d8796c12b6080b05058782c15361edd0595855ac19d60b7d7cb487d342b8216c104b982c1313730a2905de824cc3f7ac6b92a818ba443b7ae8b905d1a02e414261d950f2d8256cad920a0b0f0587b743d160b2b0675b52e43e99c6b9e25c82e8c1426165b0f2d8256c2ab6080b05058782c2a161ff3046582dac3d160b2b06758226cf5fa2e910ede82d7c14520bbd277f87b749dfa154d6a5cc240c3fea0b050bb482f438973c8b90aad8542c11362e910edeba2e616bea8b98f6eaf1a391732b83585c622e63bca1fe54ad86c2e611fe0b5f5e34642e61266b069059982d7d9e7180b985de82e8c142633d104ad8240c3c165bd4e79cc2ef538d20ac50b6287b14138a15c50b5a874d43e6acad90fde877f42ebe082f7c9c82a55a672ad38f99cc5ef50ad21532e99cc30042f7a0859062c8296419ce1f5704a78583c121e09914f046b4e61802162904c882665cab21e4105f885fc43f5217b7053ba99a3f273d139789cb24e527b21cf70aaba84e3927309670a8ba84e3e2731ef10f1ba84e3a2731f6705aba4f643ceda139c71c827dc10020a290f4bb38e413e215f10f6e924839c73251d77f4638e6192a16295beca50e417ee1ff70ebb855dc16ce16f7260b9a5f41262e7d93d9c82245a9d21fdb0b1d831b410761e3b4fac8561c3f0e1d470aa385fcc19aa16630bba858b4146a150d0b348777410d99439d21c87a5d27b1a4398400828a4177a15f10ab382edc10ee0b01056ba8a24982e154b05a585d2dcfb2080b0f058542c2cc20b6b04ad82bac3e9a174d3a388300c2d1a156d0bf16df663b2e09b749ec877dbcfb3162955ec82fdc3fee1d770abb85bdcd2fa4b6b48ec6af67e7b20a57043ba4f63e7b39ed949ec82edd1bb193d9f7f4b576410160b1b0b2d876f412661d337344ba26414b65b112abe6376615ae697d25b5bc763abb30a292b4bbbfa4101615a30fb582c6c2fc61dbd0ade855b42bba0c3d11009ac3be3b316290f6b85cdd23b325e370ecf07643f624d08e0ecc30042c520bb10fd8aeb642cd19ed98600858a43f2e15e70f738225c1262697d25b585dc417621fb10b348235575b3ead90f6c8ebc5ded1ead9a207a4364d125cad98600858a412661d330639b1fa516b21f9104b387d9c142e15170ecb87e5c14ae15e70f7382b9dd2d20897064a9305cd2fa09310636a7d64f6724b6b0bb882ec43f6215410b3487b6411aa440f0442a43663a8a15450f7c877ecb7521e3b05f982e1cb2119f598bde854cc167a1fdb0b1d874ec10761e3b059d827ec140e15870ea387f1c194e16a70aa387e9c2a4e9298e5acc2645dad18b59da4c831b570b2995904a482a542ebe082f04cc830042c52e5590b208790417e217f10fd485edc14ee1dc9339494cdbcab3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8e58435829ac10161e0b054d8f0655989f0e5d7b2b839361cb17cd05e682835f109e0e5c072a2094ee9e1eaec072f7d942d5e08252f0377d96135e9f658412905f5ec01af65d3b2825fc2edef7658be29781b6ecb1fa33e34874142ab20bd0d3b2eae95ccca9e650f8c82854147e85650514821fc156eda41060fa0d9412aabeb10654829742dd2b7a4c1b2c2ef43d6a29c90435831ac14d6166b0a9c8202c14161e0b0a8582a6c16560a2b0aadb6b130acb09350eea82f543f460a29055b825fd0f020ca90f34b7994eed6acc50eb18782d90ca172b0535875650509de6585ce9ef333ccbce650b7bab99612bab664e732f89943dee77295b32c26651501d6658eba82dd45ca1e66585f182f0c1046d8657532822dc2e6edd2504ab7a99610fe926512cc82b2c3c161e9b051f8f06324cba2657132f749413eda26585de820fc3dee0b7d04ae9156413320a9b04cd96bfc103e080b0a85830a43fca0a5504aca41043d5616ab06048ce0bb0cb1f19050a82adc147ec86585de82df415361e9b04cd8566c10161e0b0a8582c2c2a961eab043582d6c3bb60acb0b558742c2aaad7a4dbd2d764d1301d7a58f5a87b543baa0a2918fc858941952770505b996b05ee020992d5d2c2004177a1d9905cc85e642e021d8f0bc7aea95ba4a1677050a929f4faf60be30af1b96941016098b045583114148a1dd504d8796962d161d2b04828255495d5f9a5840082ef41386382105138589c3c4e1527041d828ec3c760b3b055d87eec3cce157b0fd3874ec6412eaa50ecc82e642f3225d954e28283d754a1f79253e877942cee0b0f04ae91bf3754b0c2b050582cacf8d1eaa58514824cd864ad3254c5287a54132a1d950feb874a43cbe155f0fbb905f5538a1f19050a85f142e5e3fb714e4829bc10d60a6b0a9c8202c3c1633090ff9828ac2ab22a06cc52c2adde14a1ef70b7b9dca54649f0a58f8c828552149d0a5d8d887f8b214b25d954e2afc94173a097f5192821fb7e4bacc50f0582b2c14d61f1b04ad826bdb64aeb250aaa87ad42daa0a290eea832a42bbad4c57d5876c962d3eb3257592e2c943f7e76ff0eb762c977a0217c50bb76cc962aaaa780e992c5f7c107e0a5d5192c7a353701c32584ae9e80b064be6c50f5e88fa47831dd25860082574133282c57e629764cb5fe80710f188211c10521d090fb8820ec3b42251edc92c79e4192a1f230a7fa4494184a3673052e88ed56df293f8c892c3095c44a17ed7b1282bfc11fe1e9705af828fc109e9304d712c759c2bee1f777ce27d8963d8a15c5052e826bc96d685f911dab84143b9a1d8d05c68a80c7ee2286b0bfc822743e3a0c9d04fd820ec5169e22585afa3715df8a0aff441282975284a178f0ec7bd095704abfc56ce27d0962d8a1ec55278ac093284b0a5d7412aff15b38ad82543fcae09610c66404ec12c20fc152e9304f412c5b143d8aa4f14812620963fda081d0fdf6c0963c1ec025050764096135e176f25b5a0093804b78694012cffbc77a2a9c4dfe2d406c96d623b554e27bf16145209330eae82d742eba0a4f0aff855fc18fe1fed052eb6f143e3226790afb76f16137a0b1b0b8d8226c10160a0b0a858206c3bd6155b7ae2856bd0bf217cd05e6877d4161a0b2d05b68768c2ac67d6ac6e2eefe54b89f5c58f628218c6d82731573029f5ab4b8b0a5d0f46adbe41799f9c58a7b859ddd509d9c5845787b9c141eea84d4e2c97654401c9c5860085ef46a4236610aa087f6c107609fb0423963fc6c820bf905e685b0ddb61eec586008589c2a4e0a3b059d82f1c3a7678a10b4e79b163e32acc510f487af30d8b0899050e93dc41379dac5e6d882df3358b0a9b0f4d8566c10161e0b05858762c15961d0b372478b16ed56701f197c70b16ee1a0b7cc162d6f7df98b0bcd1d60be213b98b1d5905d185413d98b1715228c6b3162c16466ae662c54e43ac63ae943586d31618e29960ea62c7f743d7994c5b118821c42f62286935eb984c3f18b0abb0fdd8ba042cea0828f462c20951a81a8c5c820a7ac3918b16d905aa876944fae17f8e862f03146b321f1b3f7d8e5e3818b080105148d6641636171b0f8d8202c14161e0b0ff98232c2b9609cb05a5a6d142d1215490e90832a5610a1ed16fb866d1610020a290f6485d042c1209810654854857ee19345e6a287afc183ac14556a28fa7c2a4e0b3b0e9d8af5c13edad45da7c827db9a8bd145044c82875728a1ebeeaa2c96fc90b2157b15788fa7b8a8b4b511f4f88ed5c501b945e0a2b8114156ee945d8a2b9dc413ee894584d787f14bc1db14584a6911e3a28b814550a2b8516183a1ebed0a2c7afd828b1f9d702260516184aee4504fb82664fc1e09aef722c200414528f850f168207410c66405682294cddc88ae0457a228270caa42164d055b82a6c3d36159b04058782c161615eb056587bac3a160c2d059687cb413ba09d10654826042dd20921663c827dbe88b2a0504fb82664156e8b70f222c2bdc3a6e09991998830a41052e8454bd8b9fe3d08b0c0104e182fe42ff21fa106108ced3a08b0b9d3b94b8117a8f209c32a9082a6c3d36080b0f05874ac10d60b1b0565a53e31f0ba9850ff6a4e14138631991502985fdd70a3e9f0f13878ec2af625d979c27ae163a6eb0f112cc9025db009f385ea3c82e74926e09f6c9c2ee615bb0a16f704cc87974476a720d6a7c77617db0ac5856a3c7b616aa420a9b0f4d8202c3c161d2b043582c6c159694f962c2c2e7413ee099952406e61615ee0abf04cc9dca54901a985cf42bfa15830a0c1d6a3c82e7413ee3e9f04cc92d43830b0abf2f8b85afbfd0bba85060ebea15a8f19e8584e1aea14183a5521054d87a6c10161e0b0e95821ac16360acb4a7cbea16173a8278dd42c2bdc157eb6690b5f7aa16189a93050bf687fb4103a9c8519a89c9ac3c4e1e3b0abdaf213050b1eb50bc282413790b0c2512ecb6ec3390b0c250ec8821fd890a097ec642c27ec3bf6083b0f1d87f6c3cf61ebb7efc712161802ef050bde7e2162f7a098d0ac6857f5010a) (ReplayFast.packedGroup 6 0x15df0600858a42f7a15330f7182a55b16a0b95042a82b7c3d66165f04e787cbc2cde095d0f918266487ee3fef1b299285db7f20c2904fd857ec1762083b051d8e26c3fb61f270bbe855043cc62f98ec5aea2d43b7ee8b58adfb6cd3516b14ff585ab6cd43e46162ed85ac2a55ee6a163f0600858a51e6a0bf10bf885edc19ae0b3704cc82574a66e1dc8c79ac73fdb669f7358bde854cc3dfa0b13053b824bc2f7e095d1a257ecd6189a0a236a3c76cd7926a0a3f759afccd4189ad4790511820bbe66b80f17f38b4cd73a6a1ebf719ae935413ca16750f3a87c54152a1d156fea674d62cc2082f3b558f065be2a09c3054d87a6ca9d2080b0f05821ac16360acb0ede9dca4adae5a8504f29185b926b1e797f1aac4d3e26b0c4d70226c4d6192a81350f91af0d4777e0a5d11da604d6147e9344ff1ac2b142d8a1ec5065a83255386abc35691aa18d521721dc304e18778cc12e31835d1a618d6155ee2350ab76e8d7346a09997cac668d62aee1d770b7b92dac73c64c176e1a8978ba46b08af0f37b88d6d2fa4c17611ad2dad046bb4e96e1aac0d3786b0c4d5c92770d7c3b21628ce1ac5985286a5a7904a49f79c3b221de347c08777b286bb8350626a42e4c13609c333949a9e3706b1ebf3935b4c13306bd545741ad383c3cba4b5162a28fa7cb0d5b0358f7182cf415e2177112f1830c43a3a31eb77b46ff57724a098eefeaf8f542bee097705bb8cbbc2eee1f7704ab853dc3ace09c565eab1f563ce2d55104e18f0641536acd50405a1e542aedcbd58bf687fb4103a1ef70b7b9dca509a9e3d58514824cdebaa85d50eae82d742b2e1eb70f1f857fc185e09c541927d756182e1fd70bcf85b7c3d9e09c56c728fedb0bab0aff0f4bbbb542d8a09c50ae2874d43e6ae7b106678573c11ae0acf0b6782975a5aa70b70be7b43143f9e091d28c97bb561002b2d50b408235c2baea28905eb829742a961d4b04058282c3c560a9b0595a7b4478320ad7385b85cdc103ac970d96ae0b54105dd2d58bf687fb4103a1fcf426a85f3b05ab0a3f6f8a85fb43fda081d052ea535359ab0a9b0f4d8202c3c161d2b0495a7b4329ab097f426a821fb49ab08ff6c6a820bb09abab053e75905f4f325d8d584e282bfdd1abcde5444a8213df6aa1f19486ab74543eed90d5a794b03553a2a1d66e06af3d542c6e08af0a7bbb4544b3243f71fcb85f7b9eabd7554daa89664d0ae97b0ebaaf1d54cdae0ad721fb85cdb8eab1577385b85bdbf6abd59545ca82addd6a99b55ce8a8255bd6ab1e97051f828a5b2aa09496f8a9725ceb2e709f05ce8202c3c1609c30411825ac2bd60b1b056587bac80ce0ca97caa8b4dd22020c2d2c4b85e8d780a2274fcaac26bce16e087eecaae3e54ee52a15548aaa74542aee1ef70b7bae95502a99155f162a6b147831a15596999887de36181558bde854cc2c3a1e8d58728211c2c8e083b0a9d85b1c3b8e0a2705d38569c163a32092141aadc4a525ba558a998270c3a461e231c1093aadc58a0a270b138789c124e32f90b7b820ec14761e3b0a9d87fcc3a16621f04238319c118e0bc70fd38571c10160b0b0f7b82c74a09232090b2d8566c2c3a1e8d0b06a021418260a133e9baadc412c609a30ebb821cc3b8a1671066a8df64155a1ead04798764c8fa18f95d5ca855dde162082504e18f0641536080b43cac2c6cee5269530b7b8b4dcbc0e1ef6d5cac2575da2af0b0c5cac305c3fae179f0b978fedc10d6166b04058542c15365c970aad8f0643eee165d261990fdc2abe27510f2f75656142a1de50ff2bcf95cfcaebe54cca87ddd912a09eecccae06541386382105138789c2a4e083b0f1d82cec3f76157b0e9da4f93032bca95774aab9942aee77297d4a7ba579d2ae2c52e5773a5678320b79169982a6c2d3654e904058282cead6151b40b87ea5712e23c1904129a54c1536251d0b7b72a56173ac68105bb855ddc92ac2951e0c8fbe5d929c295a755b8b1465f216f7310f9739c3dedec959e0c82a6c2b36080b05858762c3a166e49309c7925712e23c1904129a54cbc0e0a9b0b7b825fc10160b1b19037225612bac214c44ac213d7fca831504a487c653e2a0c170feb85e7c7f6e29192e4b77c57ff02709ecf8ac2adc3d2e0a29051f8b0e5002a81152e4b9d65ce13e080b0f058270c7832168b0435824ac2b3640670585832a43a16d1150aaa87ad522021dd50402add93062b0b5f568a853ddba2b095d4e8ad84258d01ed1584e1b1a035a2b8015580aa0455ca2a09573634b0855a429e515d48a9dca5722a1d67610a82f9b722b25996df28a815642a3bf8d48ac295412b291153b94af85413edd115997c8e2e3222b080105148214414a21e04c08ac74ad202a0b2adf0ae3055142a09c31e0c82a6c3d36099b04058782c2a161d2b049585aad3da216257b809a344181208931677830a416ea5a98c50aca8149926b215997cb9fe3a42b08010514827c43be2b970e10ad1564eb06382105138789c10761e3b0fdd855ec92718c158400828a43a3208b512cc827c43be2f7010aeb99664eb06382105138789c10761e3b0fdd855ed3bc9b0158f55826ad202b080b050582a6c3cb62038c00ac2b2c90ae3198dff2c2ad4142a1de50ff2bcf95d7cae7e57df28747c3eee460f04f779f96b8d21d670ff396e0c17cdfbe58f38bc2c5b7cb09c35732827dbd7cb09570aeb82f5cd8d25b82f9f2c53dc3bde460f0b8f64f963ce225d95b72a7795e16214f70ef782575d9899de584ab8575cd8d2ecc4e6f2c2004145217ed0ff682074143af8e504408320410a20c5105288225c152e8ae504e18e084144e1e270a93905f410761e3b059d855d4104a17c50fdd855ec3a761ee70af3b9b94142a1fe55b72d71a43aceecc505f379b9705ca1f19045a971a43aceecc5237e82f9c3fce09590f1c8e0a315cbdd254fb28759c3dce1f19050aa0b95eeca15e6c172e73941536080b0e95b340339cb3c195a72824d43f461d051ee8b429369cb0bbd666282df5b98a0b2b0505831acb5bdf8e5fcd282d7de1c9))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165b0acdb3734186e0c77059b8555cee52f48d50aa82a54c3922afb32e487cdb9b9b0aff0b14854cc78320c1305098258c1346aecd0fae8237419ba0add0faf856fc3bee77297a46a855414fe1d7f0b0e87a343dda9b710fa3858341076eec504238e08576e9aecddb668297c7f6e09e5526a6db362a6677297a46a85545d321ebf526a82a542aee1ef70b7bae9543d1a71390423820ec2d8e1dc705d382c7556e20c73043960b37c19a15e10b149ebf43fe61d0b040582c2c2cb6159b546687ea418ee0cd72a90bb1d4192a7d37174c82e7473aae8cda99b8abeb519b0aff2a90bb1d429fe082f05af83255d289e0cddfa6831dc117e0bbf5e1a878bb7e9b163f0b5b82d7c105e0c9567a6ee4942b7e9c4cfba6c7e75d8e9b74d85af82addf29a0a3f79a683254152adb4d6ea6825dbb69b0a292c0f832a41596082f45a6c782ceb2df34d84cb85bfc2ebe0c4f0b1f853fdba9a16b70e7faf537389a082eeea6c28a4a3b6a155054d85a6c3d36080b05058782c3b160b1b0a8d82b2c8b721d70fca6c28a43c520a3f04cb85bfc189e163f0bafbf934173a756b040582a6ca3b6f135052eb79d3fc9bee4d04f2a7933bc9bea8566466793611a6aa4cf726c234c2d6e14ff0e7fa99352c9a1e7949a2659363d7e71eb041769936189ada4d0f3c93aad349ad8d4ed26faa14105d9a4d84e196a13d49b5a85526a6a936147e1cff062785adc2c7e09970b7f853fc2ebedb357626a9e34105e0c954e26faa152689ec4dba48aaa343d6afb8d0fce82004145209333a48aaa354b1a1eb50ec582e2c2f161f8b04258795410160a0b0f058542c16161d3348c685f2c3c5608ab054d8316c3eb60a4b05a58226c3ab609bd0af4830f52d1a0ac90500854234f1b093328ed875cc8ad5fb8d8499874cc2ae615557ec685e2c3f16084b0f058542c16161e1b044d8756c3b7ad98d05097f636145215713548a663417d2447904dea1b141136150b0aad9cc55d3f20812d2c6c28a42ae26a9105f4aca352319d98da23c83173331b0a290499855c417d209bd044d8542c2ab66ed0c8c6c28a43dd20be904de85c6c3e36089b05058782c2a160a4b05a587e2c15921d713d82854232d1b093328ed855cce62e7315040987fe418a61f63644292543551b0a290ef485fa45a3e5284d946c28a4e92209bd0f5a85c6c11360a5505058542c3d161f8b38db9a07c3ae1cc8d85e78325565e9f48d8f3ca4553691b1d19058c85c643e320899045a82ad4147e988cdc46c3095d069d88dd2068777b311b16290a99b10343cf2fb0d728685e5410aa083712cc8232c1596801504058782c3e5e165b0f4d82094783231854bd88b80cfa6e1d5f04af8258c2cde0c7128c57ec362c5215330fae82b74136e2599046582b2d002a080b0f05876bc2cb61e9b04128f064630a97b105099f4dc3afe0a7f04d1823bc3c3a09310fd698024b671e50dc0868795c10ee0a770ffb8966411960acb04058782c1056165b0b0587a6c783297b105099d15c9fe2e40cc086c30042c520ab712cc8232c1596801504058782c1056165b0b0587a6c783231854bd88b80c14267d3704b18268ce8ae166127f8873fde81a1e5104a8855443e2e1de70b4b8279c3b8a25c9055d85aec10760a3b0a838581c48a9f40dc334b903415ee4f2963aa79036ee5266d6d206c5645b1a9c40de80687bc42ace083704db82edc10ee08d704ab822541322ea8540a2740362c522599046582b2c10161e0b0b2d87a6dc7ea1e17051b82b7c2bbe1ea904e7823dc112a0c2504c8aafd4138655210b2f9d7a412ba9cf96dba8757b57eb97b118c28c66412be1d5f0f9792dadd189e3f5eafa85e5c3b6e09ff0bff877dc145e0c2504c882255786a15bf2a908c665f2b1d5f5c67abf3d485d20c010b148234c152ae1f54f7a82fc42fe217b7066b82cdc3b921f2306128257497f9e1f58f2b824bc2f7e1f2304ae923a539f2649ecf7ac30042c52c6f50f288254410ae1d810b5487c5c2dce095d4fba71bd725ea1e2d4bd8a73e41386b2f504aebcbd42c5e489f05bf7cbd7224aa4d4d97ac76fd268a0bcec97ac73fd85ea095d682270bd6cdaebc35407a7f3d616ce15570ffb82fdc12ee0af7064aab89319eb0c4d789a95484173a97b106098284cfa6e318518cc8258c134609f7054aa83d5e1ea16e7336b7c3d6184a09914774bcce4e66ecd44d07ac335c13228668c07ae4d14cdadff7585119c07ce7d5df758fe28e08b3eeb0c2504cc85dc4a66e0abb0b5d87aec51020c29041d828ec3c761dbb04d39d54b76eb161d587276dd6123ac9c4cdbac2cdc17bedc74d5bac30042f7a0ac50b6287b14138a15c552ba8216418b20a59067387d5c151e094f04878303c2c1eee0972ba88b6c1322e6750f3b795d6192a1ef8d2bae11d54cea163f04cb85d7d42e9d975860087c8c6ca64a171ff782ec413f6083b0fed855043db22f08d0baf01d558eae6756f3a832553ce9de75859bb71d33ceb17bd0a9987c8dacea0b13053b829746895d6758b5b873fd7249e675b04bbb1d34ceb16615a3aa29d524ea16e705b387644fbce1f170ef1bb1d314eb1dcf0e7b8a1d4c136ec74c93af01d5c4ebac753ef38778dd8ea3dd50ec8b71d63b7e17bf745a7b1d6189ad478d63ac7fdc2aae0bf70efbb24d368eb09cf047b87644fbce165f0ef1b51e308eb094974da83135a8f21dc304e18778c152a31834ada858fd00eaa07504c88273b40eb0991603ac24bd876980758600858a42a668bb551da82e5410aa0a37056f856a4139e1f2f0b378d94c12be2cb31cf19eea44e860bb104fd8b7ac10761ed9128f62ed62f7a15330589829dc125e1e5d1a2568ed77b6ac3b58b178335c145eeb34dedac30042c5209997cac82fc42fe21fa90bdb8797497fa1dc8cadac3004148208570f2b85b9c3bce09e704c88c92ce7ede9b5860090ba5c36a0a410f2b87c5c2dce09994ef8786d6152ae6b5475abbad5b16a092f0bdf87c8dee69eeb58e9f8773d2d6a0bdec75ac58a43f520cd7059ba5ad63e46b0b4f35ac28dc18be) (ReplayFast.packedGroup 6 0xa9504e6a09762c8eab050a9d875d42b4e0c32f62ec73fd88ba7f410fed874ec10760b3b04238549c70421ecce22ec73fdd1aa1675426a6e176104a7370ec2ec53fc2dfe885d3fa0a3e75ec39885d8e7f87f6c2c761d3b041d878ec167616a70abd8549c4bb238216aa88b1d3df3b1e3d0438859248f458f9d8f3ab5543ef3b080105de824e42a72c2c4f3cec30042f7a0ac50b6287b14138a0cb576ce8216418b20a59067387d5c129e0c0f04878583ddc129d9d0ac783075595a0895699c676763b22e574f6cec30042c52e19d0f2087bc4175209670bab830dc126e0a77066bba6743b220c95052eb9873d33b0b37060eab2b556ea0949044a82644173accecf0cec2d7c109e0a3f04cbaea742a2e1d97052b82b9c2bce1ee75b4e83255ad39b69d8e7fa6ab3ad3b1cff0b8b83075915a697d260b826458469ba9dcd4e859857a599a9d8469905b42f7a15334a4e87bf416260bb3043b824bc3f5eac9d0bdf8307556ead8ed05ceacbb46895ac9dedd687c8c173aab750ff682074f15d949d8b1f873fd513a09b70517bbbb5786ac6ed05ce8307556e9a89d8e7fb02757e3a08d70e9b82b5c982ea769060eb22b3813b1cff0626af0d549a9bf1d8417873fdddda863505ce83075cdd98f1d8b1f85d7d4e3a1f170bdf856fd65e9a71d860eb9bb4173a09970b7fabbb4105d9b1d84e2b0c74173ab31d0b2f83075f669b31df0a2b4c77d15a1f170b8b874dd36e9c31d8f4b858fc156e175f0a7fad4743d7e0c1d38f5ba2b4129af440da8ec73fdbc3a1ebf060e9c7add15a094d27f8bfdd5595a1ff30e858266410160b0b04cb8596c2b367d375f0e875bc2d5e1e7f0ee2bd4037c3b5b9d5980778763d7e0c1d38f5ba2b4129af10127f87d876189a16b70e7f853fd49a9e61d8600858a43cf2eeed0f7882fc43fe217a90fd48259c2eae0c370adb82e043f0208d3410eb63b4184accecc10ec5ef439fe17ed0ff682074183a0cb70f9b82cdcff7a0c2559f6bc074108e16470f23820ec2a760b3b051382e9c2b4e17fb19049c7f48505f01d8bde854cc39fe0bcd1d60826342bfa0a270b138789c10760a3b0f1d873ec13f616a70f7d8741c100e1fa705fc85fe4180a3209051c878cc2c661d930439857cc3aa609f316cc859e367db17bd0a99873fc1262c8c537d7ba7b4179a3ac104c68db8c2bfae8c505138789c16ea0c75041d878ec140e0ca70b538201c3c660a050bc985dcc2d09e9ed8bde873fc108e16470f23820ec2a760b3b051382e9c2b4e17fb190482fe5beea253b0b197bbb62ebeaeed8e7faf0d58dda0c1d71568309429fea6ecf376eadd5c089a6ed8e7fa60d38ddb1cff0adfaff542e2e09bf052f8777c184a93450b6287b150c69b2ed8bde854cdd9da1d13058982ecc3cae0a770ffb824bc8906e558f676f33b4132ed4ece676c58a439fe1fa974668335ba9db082f0e7faf0d509da4235431a613b639fee2ad0a7fa2513b1db09495336879e4138a0a150baf828a5c55a0a3f6f8a9d65cb92e709f1e0c82e743c16080b04e18566c15960a6b0f7582fac3e360c4b0aa59019c16160ca90e8585ba463f2b74d77368313c2c7eed6d0b7f853fc3d7e09970b5b873fdd49a1f150e8a873fdf2aa169f32cb8307bdadb16ff0b5bad5b43e2e15bf35426d5b62a220c910a7f8265c39feea4d3fa09634c3cea1fb53fcb87f6c1876163b049d8a1a410760a3b0f1d854ec2b76177b0bdd82f1c3f4e15c7058e9a14bdcdb0a29488087ad4b12e09bd0af482b243caabc050a84699b7c4da0a3f0baf820bc192a926d0ae2add342cc20c4f0b1f85bfc39fe099763e6649b74f9aa26cf136c5d7dc559a26d861285d7da8da0b9d062785adc132e16ff0e7fbd1b42c7ecf4cfa36c5b143d8a946cea36c313d0759946d8bdeae1b5d0da1efd04feb6eb42f7db86d8600831041482b7acf436f21b429fefface436c58a42a661cff05ca82154151e0c5f0b2f87cbdb2ea166effd6c30042f7a163f5bd68216418b20a590b07a7824121db7ad8b5b873fd775a1f170bdf856fca61e0c95431a6eeb7675adbad8bde854cc16261e570ec8832543e46344ad9d6c73fc192a1f2361d68265d7869c3ad8e7fa7c13075b1e970514afab43cf209c50b1fa46b5d35a172904ab828554512154b05a58202c3c16091b054d87c6c12b63c1967c07a6b639fedf15046982d9c3fee15570efbb4cd3235b1cff0e8b858dc126e093f0f9fb6cd37d5b1cff6b5687dd43a2e1637049b824fc3e7ec9350ae775ab639feeaad55ba87bc42ace1e37043b8235c3a6e9aad8ec8af0d3d55b163f04cba4ab429fe1cff0b5b85bfd626992ad846bb01d3c55b0c4d565668ab63e3216b50eb3873dc2cee1f770afb879dd6919acadc456bf4b5d15af8ad6456825dc2b9e080f046b82b9c3d9ee674fc56c56643ece0c8f0f47accb3d15b0a3f0427becd3915b1e794856622b6149e1e3f263cbdd342bed90ad8612bf4b416be08010e7fa2cb411020c810fc88259c2a2e1d97052bbb1d5e26a0c9504e185b143d8a0cb50af387b9cd2fa4c17559685985c259ab2d8e7f9e1a504698b2d8427828fd665bec75789a8770c3f860cb555ba9b9a412adfd2d8fce827db7a5ba7cd062683075725ae12d0acc87d9c16ae0c8f0f478793c2e9e0c0f55ba826443f3a1e76dc96c5a54142e083704478217c11be09df04e7aadd413221f9d047b784b6105e0911044882645545aee2d045f82ffd8459ee2dd31687dd42a2e1e370b4787e7c2a7e1cf70fcea29d34c5bc22d0aae8765c136e164f0faf824fde85a1df6d516c7e442ace08e70b0b8745c172e165705b387e7556e9c22dc016ad0b43de209670bab830dc126e15b7063b8555de85b1f9d493a6d0b6180215410fed874ec10760b3b0b538549def9a0b9d5be682bfc126617330f4b8200439fe084f649a85a0545127a05763a600b62c260a57043b82d3c3dbe1f3f0eff87fdc3f3ae274fbe6c73fcce6db7cd8527878fc2bfe4c79763a69f36a61e082ee3e6e0b343cf209e10ef08cbe43fe61d0b040582c2c10d6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa150405821ac7f6d9d03fa81b540c156ed8ed35c282bdbea0708776c7687fdbaa070ab70e7fb63b415ee1df7677eb0275786a95bd04f2859d43e2a1d1505bbb1f542eedb103ec76853dba2071ef104b3830dc2b6ed8ed0aab6040e129216b7046982a542dfe1e7104cc853fdec058e038b5ab9e73ec07c35d7301820bc39fef7dcf301c2ef439fe1e7904e2aa00c16321719045a82ad4be72a2030ebe8245c2f3e1e3f6c46830756919a203840082ef411fef4030ecc82e642ece1d570f8787de4cf122598fa01c7a5db00617ed0ff682074183a0a5f055f85afd0bba99dcec01c2d7d311998038636878759bf9a803e0018565c149e1e3f04dfbe0f4183a15350b9aa22e38007084f53fe828fc3d2e0b5f4d8e9a4e5dbfa1d3769fe85fb43fda081d0b5fb07f4157da7fd8f4ba0ff414be1ddf0e9ba6c74d272d3fd0bf687fb4103a16bf60de82afba7fb1cff699a9a77c173a09c311da60ff6183a0a23051fbb7f43fae7a6af6fee6c742cc2c33ce6fec78b53efa09e5055a823fdcbf995fddb4e830bbcbfb0b5f051f87a5c15fe084f0469b07f412920a1578deb657439fee17d604eb7934fe825975052e9d60b83fb8efd677ea7bf5b87af5695a1e67bf6189ac35d34caabd739dfbf1bd7e7a63bf639fe1e790ef287f9539fa0c4d4d7e87fdc16eec09d3fa09dca4eb059afd8bde854cc1332159161ae8257416261f131c7482e7c109294c57c62876d410760a870572673f7363a1661747e82664d2720c3b051d853ed31fad31d060e8227c2fde17bf0e7fbbe75156198fd85ceaa3f3d1fbf1bd057b6a3f6d2721fdb061d820ec14760b270b53853eca256c33d0e7f8227c2fdeef9d795867df7bfba08d368debe6f4189a1e976dbe82dd43cea25d94ade879ec107616a7052ea69f3b6fb0bbd0499873fde2fa157d0b098784c2a26b69d0f17a89f439fe16750ada87c543a2ae3917f3ea79f4123e1d9f0b309fd042a220c050bd782564d1a20c3b04d5828ec14161efb0e83830ad698a17790f1c82bbbe2fb0a3f0427b59f502fae17d849787c8c3b226b3ac0beeda74105dfe7d8e7fa1354173ae334cf3ec73fc19227f410a8887f6c10760abb7928759f63cf2f27d0b3aab1f411fe0ab7052eaa9f42dfec09ccd3ec5ef499a61532d53ec73fdb0ba16ff4d267c9f7c72208ff4a3e85bfc39fea27de04e9fd043a760b3b0a938e08414ba1cff2d426b1f639fe1edf0fbbbd755813a0b9d35f5651f63e2a1d15403e87f5c3dbe3fb70fbb8747c13def5d50435829ac173a080b0f05b117415360a2b0b308f064b325807d8b7f873fd577ad5511e0ca3ef4173ab7bd719a63ef639fec45d5bdec3244fe8215110fed820ec15761cfb0503977ac2d3e09af566a8307b577b1cff05eb8575c14bac45d06489fd042a2299710fed8552c3a96083b04058282c15761cfb0503878ac16565deb4f6882b5b2b7b1e750f4c82a65813a0c917c487e6f615fef1bd04df82bdc2e2e0a5f04c7874dd6379f1bd860eb8ab3637be1456c76746f612920999054a82bfd837b1e970bde854cdf07a98bd0ac88257586ba1d130589821dc169e1edf0f9f9c3fd04badabd04e187c8d957a092eed5ec3005a1ba0bcd0b0699c43957b1cff565e82aec3d76083b0f1d879ec18f609a7237e9146418660b9f0a8f875d56561acbdf462b5994edfe1faf061985bbc2d4e1da75462820ec16760b9f0f3d859ec8df998bd8514b08f43cf2084f405e87f5c2f3e1d290f948297cbe720c1d3d35602f6147e1cff4d8e859843e221e11349c87f6c1876163b049d820ec14761e3b0a9d82aec3f76177b0e7d8281c164e16a705e3855ec100e1fa70ae3bb8f4a2563209419eb0cf6156e71eac19ec74ddcc7a953d0f5a85b55ea7aea3d0f3496d7ce5bdf53d8b748775450d2e780ca9ec54cc39fece3d751e85ba4b1a62869409e94464c2a235e90eee82c7410e617bd0e7fa2ac4c956ab7105819b37b027b1cff0bf782954155e08252ef57b8f6173af9dd698e738f62c521e6904aa859a4155e08715c2e798f610d60a6b04058782c3fe60a9b05158f0653cb9ea3d8514832a4be7208cb05658202c3c16082b0b0587a6d3cb9c23d842782d7dd87a0a3f6e1ef6574183ad044f61ec73fd687a09910ae7824bd7a99b43dd21eb987410ee1f3f478e690f6179e15cf046ba9c73f07b0a2904998757416ba1eb70527878fc3bfec35d04df83074137a4c793f78bb1d4185e0b9d04c8b9873bfbb1d19058c85c643e3208b5047fadf73efbb09915c466df7616be0bbd0499873fd33ba0b9d42ee825f42afa16130f098544c18ae1fb70bfb8dd8411960acb04058782c3d56160b197782574177e0c1d2d75878bcdd720c252a1d8fa7cf9d68c850bfc98bac3cb21f25048f617763cbab9dcfceec3074ee51b9ddd156830749e5199dd857f8234d43baa2ad0b3b8759c183adedd7e7ab7d7556b9a1dd8f4bb7b7556ba09c3686eadd73bdbb0801051482ef555ba1d9905cc8755c169e1677065482a541196c35d040585a2c10561d2b4cae97ce43ef1aaddda46830743d7e160d04fb8200418020a290bde854cc2b220a95604e8744c162608770f9fa0974e1fe0ca90aa08232c159609210bd88563410161e0b05e6820ac2c1609c30f9182604125e49110b1c8fea3a1bb17bd0a9982a542b22c35d0be68744c1626825cefaec28a412ae14f73e4b6bd7673de56857e7a923a58139b75d8e7f97ce473de1e976dae82d3c101e1677325cae233b6bbb48d060e8777db2b9ab5d8400a0d741502087704abad234152a0c1d0e9bb0d762b22c09cc1aec28a4195208cb040585a2c10561d2b051fb457473de995d5a4683075f9ea42e96caeb0274125e1f232474765762f7eb2f4ccaec73fc169e69690407992e4141e0c2529c77457610020bbd0f3cbf9743b320b990fbc7f977691a0c1d5d2e87afb3cbb1cff0b3087844d27214f90e7c87f6c2c72f79d041d855bc66060abb0be2b697374bb1e8d652e76976b672786724f5828d450d1ca5d8bde854cdd8ba1d13058987fdc2b22) (ReplayFast.packedGroup 2 0xbaf8313c132e163f057fa040d210609c50b5aa380de37a15b70effa57f4137d9083cf8187fb4103a0a1d0b5b853fc10fe980304bf67c0f455af1bd0427b6c0c2b2e1eb70adb878fc3bfe09bf1748857dd6d3a1f1b45a6830bbb6071e970469b440de60616370bcfac40be6079d030feb87b7c3eee0a5f5b4e87b3cb92e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 97, 106, 113, 125, 128, 145, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h97, h106, h113, h125, h128, h145, h193, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b72 b96 b106 b107 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x11b801ba0f5d03ae0daec16b806ba1d5c0d5dc0ab832ba095d0f2e072ec0cb834ba1c5c0c5de045c185d042e801707e760f9c079d0dce0ecee0d9c059d0cce04cec03383d3a0e9c069df0d4e054e872740938313b044e0f8e83c701c770d8e058e80c743a381a3b028e0c8e804703877818702874383a081c001d87fb06fb417d807db877b037b40bd813db00f60f7683bb01bb7e1aec0aed0176873b033b604ec18ed04760fb6e0f6c1b6d0eb6835b015b6196c1e6d07360d36f05360136871b430d810db003605d680eb076b706d602d6866b026b60eac06ad0d560556f80ab072b4195a08ac00ad87cb03cb40e58365b82cb00cb43a581a5b02960496878b038b7818b068b4045a1c2c0c2d810b060b41058005b87f303f340f98379b01e60ee6837301737f04e600e687b341d980d9b0d66056680b30733706660266863341198019b0fa607a681d306d3782d300d343a9a0d4c054d8253005343c981c9b8193069340498389b06260226821307e37c0f18371a0b8d01c60ec6c1b180b1a018c0e8dc0d18351a028d0e460646c09183b7a0dbc05bde19bc09bd00de87af03af606bc1abd055e015ee1cbc0cbd025e0c5ec1178017a1f3c0f3df81cf06cf4167a188c008d87c301c343618161b80c3074341a1a050c090d8783038340c18141bc0418381a0c0d04060006c1fe837ea0df419f5c13e83dea0ef406f586bd00bd406783a7be04f418f5047a803d07dd60f7407750dba01bae1d7405750cba0f3ac1ce81a7a06741a75e0a7402750e3a831d011d6053c0875003a0fdae0fb41bb505da01dac3b681b6a05b409b5fe0eb406b50d5a80ad072d60cb418b5045a005ae0f3407350d9a80cd074d605341935049a071af031a051a870d41868086b0c1a041a81f5064f705ea01ea83750675609d401d50f6a076af82b50735419aa0f54075586d500d543aa81aab81550655412aa01541e5583950195434a814abc04a808aa0f9503ca05cac07283b2a0d940595c1278332a0994019587a503a540d28152bf014a0e4a832540928312b044a004a87c503c57038a0d8a82c5406283a2b068a028a8645024578045038540c2a1a140a158085030540828302b8205000541fc80fcb0df205f280f907797c1bc80bca19e504f200f2c3dc81dca06e41ae5c15c805ca1ce40ce5804f0639411c801cbc3ec81eca1b6501b206b2c0ac832ca09640165c3cc81cca06641a6582990319408c830cbf8219001941f4a07a41ba582e900e943b481b4b816906694134a01a40ea586a902a940548394bc1948094a18a504520052c3e481e4a07241b25c16483a4a0d2405258649078940c48344be0a2402250e128309010961824082500120de2e05c419c504e287b103b161e3c06c50d620562f01620e62833140988318b071e03a286d102d1701a20ea28351015161944094500a20f22fc1c880c8a0a4501220e22c30880c7a08440045c3f081f0a078501c20ec2c0b08330a09841e85e0e841a85054280a1002161f041a3d03820d82e0a3c0b0501820e82c1a080a0a1904023df04820f02838143408140b01020e028301010170402000286fe02fe603f81df906fc02fcf0cfc04fc807e43df01df30e1e037c86be02be7017c0e7c833e013e618f808f9007c0fbcff86de075e41af205780979805e079e41cf00cf3869e029e404f20c3c0c79811e01ee407703b73c1b700b7219b904dc00dcc3d701d7206b81ab9c0570397218b81f3983ce01ce436701673e03381d39069c814e064e6093801390f1c071ce06381a39051c808e070e60c380839001c0fecf03ec05ec80f6408783bb306ec02ec8676007670f6c076c81b606b660ad802d90e6c066cfc09b031b208d9006c0facc1eb00eb21b580b59c06b03ab20d5902ac00acc3cb01cb206581a59e0c58183d041e87e603e6607981b9905cc01cce0598199904cc074cc0d3035320a980299f0e4c024c86264113001330f8c078c81c600c67001e0e8c81460246601181e19030c0d0cf050c0fee8086438301833020c040c800607fa707f403f486fa02fa603e80fdd02f403eefe01e81ee9077481ba06ba60ae802e90e740deee04e80bdd0474803a07da60f6807690db405b4f01b40eb4835a40ad002d30f340d34829a009a70e340634811a061a6086800690fd403d4f82ea00ea43b520da805a9866a026a40350355380aa032a4095200a81f2983ca01ca436501653c3a501a52192904940f14c1c500c521a280a29c0450185204281829820a000a41f900f93f01e40ee4837240b90339304e400e487b203b2703640d6482b240590199302640c6482320032787d203d240e920b4803498752035240a9032938052079240c90349305240124871203127c0890109200490fc407c4c0f10371203880d89c0b1003120e880a8987220322431101113c011036120b0901840284c121002121e080e09c0c1034120a0802098702010240fe037e3fc17e007e21df101ee0cf8c03e03de20ef006f1c35e015e21ddd02780c78c01e03ee207700b71e03701d7106b8865c025c606701a7105380138e0c701871003806eec176007621db00db1f02d80cd8826c403603d630758035886ac02ac701580e58832c4096031630f9802ee82cc00cc7874c034c40a6219300931804c078c433b81463808c070c4086030630418001883f401f47e1bd00bd104ee83740674609d001d10f680768e06d01ad10e6880770234600d01f5107a803a8f0da805a8875441aa00aa304a800a887940394703280d2882940114618501f910f6e01c8f876403b740dba059019918264006443d201d2381a406a44152005230e48064882240024787c403c440e221b100b1180c4074441a200a2382440044435b83c2307080308868402847f01080e08830440820102300080ff081f802f87056e01f0877841bc00bc30cf000f087b803b8781b806b8415c202e01ce183380138431c006c387580358432c004c30e30063080b701187c39b830c2086100300fd0c1f400f421ba00cddc174003421ea00ea181a806a84054009bbc1940094218a104500050c3e4006421d200d21c0a40324218dc012186880288404403043f0410001080f04138003830f60076081b006b070560016087304198009830c600460803007d0783d001d0436820d4019418250005043c801c83819006904148004830e200620811006107c108007021d8106c002c0c3300130201801e81c1d000d021a800a8180a00720419000903c3a001a0205010c800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175d06e68213255530b490705834742eba099d06e6820a4109a0aa90fd5820cc7e531fb3062d4bca610020b49066e8382c1d860da3064d826cc11160d2b0bd5834742eba08dd07268267419ea09bd041485f941352322984e082cd244530eab0635837ac191a2c089214c200416920cdd0475833ac15d60eeb0559826cc17661fb306598382c1d560c6b06f58216c12360ef3074d8323462820f31160482504184609a30fc082e0c12420ebd061682674105232710554820ca41930801066e82c0c19060e3d06f58206c15660c730479821cc16620f3104a08a52614c21f8098a4c3374184609a3071e826f41a3a0e4c9d24c382c549308291924c267444930d1d0bae4f12616920cdd04ce8373410520d0b05d985fac1c7a09bd068e821324f130b4912c48267410520e0b1ec4c2acc5b13089b1ac4c3b0c1b4525898bae87e34171a0da307168d1c411352e8985f2839e26d130ea905548f02275130cdd06d182af41c7a08fd14448dac41d663e0906d94a22610a633090535826cc12163b091384c2f4c2eb93b0985a4826746211330985a4828b4125a0c8d04ce836ac3f660b0b1884c20a41d523b109f04c26cc17660a6b04d58ac4274130b4904148c9c42fca3c0996788237258132b71066e4d02611fa0e3c9204c200416920cdd06598382c1d560c6b1b5887e04191a39710490830b419360a9b05168267413660bb306118c9c41052085b06b5838f411ba17e50461820cc1ac608ec9678c337413460833058983af4170530f1840082d2413a20bd114184ddc63f9a0f1d0bae4edc660420c7a95b8c28b41b4608fd055e838f25ae309f306398266c72e30cdd05d185e8c184633809f38c3d241bd20da906a4499c6169208dd06548312264e30b4907058f1c61e3a08289638ca1c4116134718559831aa48e30d8504e24e1c665220cb29438c3084166130718400832cc3f023c9106108b6c24f63329112a84eec617a608dc95d8c25d4148133b193308200247632c010bf54f6c61446338096d8c2cc413360c7304f94e6c610020c610bb087e024363080706ad837ea5d6331c105204dac610020b61043087e02556309e906f4834a245630c01052d8341c110e0a410fd68282412ea0a6c9058c21ec1ab60eba9798c23ac15660deb19888df4256630bb305054ccc6100208eb077582acc3f660cb307798cb4252630b0d17088301a42630eeb1f18c7ecc1d363c909b18c23cc13e60ab30639837ac133620509e18c30042f720bb90fcc830e4148128318414826443f0120318600828443fc20a409be8c337415d60eeb05d987ecc17160e9b1f684b74619ba0af304f982ecc18e60b8b04cd8fb4615720eb90bd182e8c13fa17bd071e4cb461e6208b105688b3461b221f809a68c27cc46a124d184fe832e271a3080105a4837ac2fd6081b055982ecc18e608f30685821cc46a30f310458836442f222d1092a8c200419ba0cb306f58f24415360bb305c583ae415720f19044c87e0411b20e3c9628c23ac1dd60ab30fd9837ac1d36205199888f2427f230a7507964be46196a0a409bc8c2d2411360c9b0559826cc1c16088b1b48820a414a209a89cc8c33e43eaa1f7898c8c2e642f7121918559823cc11612e91868e823726d230b490474833a410512a9187058ca461566089b1e48c270c2f452c91857282c6412aa1fcb061582acc17660deb05c58cc4411712711855987f2a762308ed046e4ac46191a0a2c9988c33741e0638e09e88c26cc2f552d11841482b443f01251190d0837aa722308eb1f5083baa62231fb307754844617660aea9f08c3c345c230e5b04fd4d8467fc229210fc98338c15dd32118659821cc15660c73044d8206c4381381184a485e843fb60e5b04ed4ff8618a629210fc985e4c3ec6081306694cf86103623e18639821ca7bc3175b06e38a4826bc30add066d8bb8415b60c47045e4878616e2177115004bb8618a60a5b05ad8e2841cb6175b040983d1c1b8e0cd30fb187e4a71c30a83071e4a3865cc21fdb061d8396c15b60ec705638a4841c26179299b0c3d2412920d490ff8835c41a51256187658272c156609b3044d82fac43812e61870482bb4129126618730823843f012a619430822e41b160b8b055982ecc1bd60a9b10e04a186100233a110e0837ac10360ab306398362c10e629a099d0c200411360a9b055982ecc19660b8b14d0c7e0416820ab890d0c2acc11d53ea1855987ecc1bd60e9b10e04ea8613660b4a9550c21643f3222a1845e8f2861c720a409650c28ac2f461fb3074d4e28614b60b5b072d85d6c1e8e0dc71b90ca4842f252721949087e4a76430cdd06a5837ac1c7a177d1690c33f42ff1352184b0833843f01392184ea8a48618a608b307998334a7c430a9904224b886113617a29b10c300415ba0b990bcc8c88614822221845e8f08619b60adb06234d0861cb60b869210c38f470430ab306f54a08615760bb89810c396c15752021873c85e8c149609b3064d49f061e920a3b063d834a41d2a0a049ee0c2e1c1cb61fda9ae0c2e8c2ff2089b05598352a638317f10694487065a820cdc9f60c38e411792ec1856e8390c108608bc9d60c200419ba1ff50bfa8e3041dfa1f81069a838f271830cdd0659821cc15660c7304558226c103617f505d185e8c1dfa0bbd071e4b506174617a306118330c1c7929418fec82ee262830cdd06818220c1c792e4185a48214c17da17ed0bae4a90616920cdd042982e8c2f46278105de838f410460c23079a85e342eba17ed05ce49e0619ba0bf5077e8ce0611860e3c91c0c3374110a0ba30bd18aa041dba0bbd0bde88c041d720cb9049287ed412460bd89540c33741c7a09fd065c82ae4164a09989240c2d2410a60b530ba9820a241030b49055f87e7c10513701856e8310c2f0608bc9580c2ab41b8617a29180c3ab41b060bf49680c290c3f0608bc9280c236c1b753901856e8296c19b60e5b056d82aec188e17b90521822f254030a41069482d6c2eb6093a9600c2ecc1a153401840082d2419660e0b0fc0820fc1051) (ReplayFast.packedGroup 6 0xd39140a8b1d41dd217951b488245c1c16090b05858248c5ceb0ab304d987ecc11360b4b04258d8e43f722d20963ac200418020b4907a483374122622350475833ac1dd60ab304d987ecc19660e0b0bc5837ac11160ef3074d87ee44a6a09230be8830c410620da3041487e04157a0b290720838f476420d2905be828541c2a0b1707098242419da38a1122a829042f320c390bdc8309465720aba929ac20041692091704e882f4461e208b10fc0820a41a823271191ac5f941351223584008300416920f49184a8274417a217d106768d55415660cb30705837ac3f0208291878839041652377106948cb5448aa1799045a85ee472020bbb052082b6c12ea3454996ac300419ba0b7d071e82af41b46099b06398304c13e63ea51c50822c41daa0a411b58838e41aea0d770bf88e0426aab0c01050d8226c452a0da3061182e0c197a245506098fa947142292107638396c157632a49a2ac5fec1a192455860082b74117a243905c387e1c1cb6175b055d87eec13f60b4707a385eec1b8e17b905dc831e452420d9905d087e4c1a1a0b0d05a683d341dc60c15047c48a5619ba0add062982af417060b7d056989d92612b0cdd04298245c12460831148a82acc1436089b06d182af45a2b0b8305be82b4c17a620e4948ac2cac1d560c6b06468a69415ba0d6d1e0a82b4c41ca093d1bd24f05619ba0a5d120c820b41dba17b4940acb294628229e5044d82acc1c16178b06a582cac1d560c6b1b4887ee4191a2df91bdc8245a53cb0cdd04298c594122e092306d18f1a4157a0e3d05be833f415a60bd3107285e546d220c051d508242a41cb0add0629823741ada276594b2822f456cb17990bdc82aec1b760e5b046d83b1c198e344494b2ce19418a53165866e83ba4540a0ab311148308c1c7a0ad3065e82b7418a60ced1bd2822f470cb0b870fc38396c2eb60f4706e38d1126f4b0c131f528a4841d8e0e5b055d82d1c1e8e17b905c9836641dc529a58fae82374133a32709f52c30042f2638a106638236c1b7632a58bdc82ee417323ca09652c200416920deb05f585fac10360ab304d982ecc18e60d730479823ac14361f9b05a583cac14d60d0b0fc5826ac10e636910fdc832346f720917079882cc412820b510fc082aa41d520921046e828b418462cf09012c337419060b03071e837ac17d617eb040d82acc13660bb30639823cc11d6089b05358342c135608731b4883234798a20c914b48248c122d3cc585a483d2410a60c5312748245c12460c3106d18b3a410520a9d059482b4c17a60d29046e835b42eda1fe70404827a412921fdb061d8396c15b60f3b076382b1c2ed22921066982ccc2f25344594908911619a61fe30bc94a11615ba0a3b049d88ae41cb6175b055d87e1c2f720bb90bcc8fb027b0b30f104584b6161cb61fd9141049616182617929cc2c248c1746089b055985e2c1a960b2b0755831ac3f720c8d1bdc48a164b7208bc9e42c38f4590b0ad3065e8c2143fb20839121c4c21618a60bb9055d8396c18f60ec704828265419a53305866e8ff641b46084d0611826f41c79390584d98216a520b08f305d5823ac16621f9113c48308c13463c489502c200416920d730479839ac11d60a1b0fcd83cc41662094105a882aa475120ea906118f02257f30e5b046d83b1c198e372096fcc20041692089b064d82a6c1d36099b0559826cc17661fb30639832cc1c160eab063582dcc10b60973048d83bac13e60c8d079882cc46d62094105a882f841192092105168308c74113579840083ba41e620b3104a08c9e472e22e79844d83a6c15661fb307758902264f30b4910e08e4443f22089b05598e92270f317e504194a1e610020cdd04d4839343f7a32289bdcc200467720cdc9ddcc7d74133a26b899dcc248c3ff20a2d05fe832842f6925b98bcc85ee273730b7b0bbd8396c1ab608fb04e38e4826d732c0905d149ae611363b3905598c9c265730e5b05bd48ae618020a3b049d8396c2eb60abb05ad8ba6261730cdd04618b7642f452f39868e8ece26e7336910fae49ce6198621389d9cc226c1d360ab30fd98382c1dd63691046e494e62f160d4b0fdc8201262732619051d484e6190617a29f1cc2acc10152e399e0c8ba426c730cdd072a8da441b460ba3068582af4176617eb071e490e615ba3621045e85ee460420b869fecc23ac1136175d06e68368a77b30cdd06d18308c1a3a0e3d16ecc3af4106535d9866e823ac19d60ab304d9837ac2f560e3d0661829324db317b905dc820e46c4132d998a08220c1bd60ab3049582eac166a084c946cc3b542f2530d985ad8336c2eb60adb1d2c4dd66149a3d1106754ed6618020e97044b87e5c14ae0c2707088204472b30a4114acc296c16b60cdb072d85d6c15b60f471d2cc371c188e3458992ccc5043eda0deb10d08237268b30add06298e28452420c130ff187e4c5f3308bd1bccc7d8c19a52799846d8331a77330c01056e8314c18c60a63063782e4c1e8e0cc7072d8236c14b60dbb174ccc64414813699872d85d6c15760b5b0fc385ee479330a41062c822f269330c01056e83a8c18ba0e97070b82a5c14ae36210bdc8e404157609bb05dd829041cb6175b056d82e1c120e17fb045e82eb4156a0f0c9b0cc2e1c11792619872d83d1a74330e8504c282aba64330e97110cc24443fcd3c19877587ecc1d363588920cc337418d60deb1a04820b240330801066e85d74179a0ec306d18326c13660d2b0bd582134149a09bd1cf4c2b04166929e98fca836541b8921e9866e82c0c19060e3d06f582acc11d6089b1ac48268c6b512ce98fae823d4105924e984008274461e21f810fb0822c27ed30a5b04ad8396c1ab61fbb053d823e41aaa0e049eb4c2004116209a907448350417c1296984298368c145a08f51dd84b9a619ba0eab0635837ac191a0e3d047e828b278d308eb077582acc3f660e9b11144a1a62eba099d06e682934175617ab0fd582acc13661fb307058386c18b63a089ad4c337419060e3d06f582acc17560d1d046e833d44d53)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb107248255a5a2735e304de83af44b060ab305d5834744d513e13841c82ee25c270add055d8848c1cb60c131b0c4c84e180608bc9109c2b741476093b069d8396c2eb60adb07a387e1c178e2d8297f1c2004144a0da50be78245415e20dc504b482c8413b135e3866e838f417060deb05598286a43c71f9d06944fb8e6dc63d891f614db8e1a3a175d046e826741ada32a310418938c125d34e38bbd8309249c7216304328dd8c2fce0a97060b823fc76b1376399b18233c159e0dcf17314cd8e15ba0c53047f8f98c1e7a0a6306f3821dc53062e2290b1c26141c2d3e638fbf8b98e18020add06298d68c14320919048782e3c564617b90ff182aec1d760dbb072d8356c11b60ec7043d8331c19a62921060a87e4c186617789ad1c2d9c734525a387a387e4a734708b71a114a68e3ec61fe306694868e180221231c5085ee417720b9906d08290265470b4906e18368c11360ab30705820a414a22f289851c2e1c52ca0e5b045983d1c2f25272385e382b6c1a752b23860082b7414320e1905c78233c159e0dcf06dc8219442470abb15fc836ea5c470add06298318c77320cef05c987f64198e250105dc4d08e10020b49066e8b8e41ada2d890559832cc1c163ec3068e85d74133a2f29041482aa418a22dbd0fc0838f410420b7d1a4c4fb0e16920e0b068e85d74133a2f290fc8820a24587080105a483374184609a31e21823ac19d60eeb0559826cc3f660cb307058322c1bd617ab042d83bcc1d360e3d18a483474172230f10fc88c2e43f020f3104148f1241b2a0a2104b44f10e19ba3783071e826f41d7a2583055982eac11360d1d19824de0e1bd617eb055982ecc1a16293d1482889225b0708bd1490896124b072aa9068e8a1a253070b49066e8347471060ab3070585e2c1a9608290fdc880642fca1ff916de833f41c79388385d58226c1d8633049041cf6241bd53f0384c68f6341df23a4d157e87da411d20ae9077485e5414aa369107058242c1a160b0b0559826cc17661fb3044d87dcc13960a6b0bf5836ac66220c8d074b8285c10020cdd044b87e5c3fce09ed14fe8d8e46d720cfd0fbe828c41a420dc5147082c5a53fb0cdd0fe18308c79093efd8475886f411b936fd8fae82374133a3c70957ec3d2418a6347d175e82074183a0a1d070e83afc3f2e22bd0597833b46efb0c01133e8deb4178608b50bcc85ee472020ebb05dd8356c15b608070bfd82b341a1a0f5115d8499f610720c13073a82ee418da0abb072d8221a68fb0f49062982d942eca08e5044b88af4105e2bbd1bd6820e467192bbd85e185e642f7220b10bbc4b6f619ba0abd075e8368c10663905064d486f610a6089b1d064baf657ba2abd05cb49af6182608bc9d5ec39d411792abd915e824ba657b331d130648af6662223f506f585fac10360ab305d9831cc11e60d0b0439897d26e7b2429059849cf615ba0c5304fd82fec1cb608db05c383b1c198e313d045e4a4f6507a0b48989ec334c524217e30bc94b8f616920deb0bf582acc17660d730479823ac14361f9b0685880f4507b0bd11bb8820a2407b080105a483cc4166209411b4482d4257bb0d3917768244c5bda331d1e4e82acc19660e0b066e82b7418a60ad3126e83b74197a3eed1bd68200c1e460bb913c68334a49bb0801060082d241e920cdd056e8314c1d460c5d071e8b9a416fa0bd104e88deb410521f8105e185e6416520e410bdc8e4041a520a41055d83aec13760dbb074a87f641cb60d5b0bad8236c610a27c104ed87fec1a8e0ec7040383a1c15f60907066382a8c1a660e8d149085e4c13260e7d064e82334159a17ad05bc8203413aa0d690bd04f27619ba08530629823ac11360da3055e82f4c1c7a0ad3046e82df41ada2b651bd64cc7616920cdd0429837ac17d617eb040d82acc13660bb30639839cc11e60f0b04758286c11360a6b0685826ac10e60da3064682af417a617d305c185d7411ba08fd04ce828b4105223ed84e88c3c47ad12ded8fe18308c7dda0deb05598286c590a0b829f76cf21419b92eed87a48337418a60c5d074b8acb43f860c2304d18ceb41c7a0cbd1bd6820e417723085055d83aec3ea60c15045985f0c1cb60d5b063d87fec130e0bdb059d821ec100e1fc7048283a3416aa0e95069482174113a08d105d48333414660af905668238c17320a0d1158823c26f5b0add045e890e45b0a0b8699d6c30041bd60ab30fcd82b4c610a08390fec89b6448723621055d83aec178608b5072d8356c14b61ffb043d8201c148e0a410746835f41ea20acd04b182be4123a0ce504194acb619ba091315e68226c1d360ab30fd982cac1d560c6b06f583bac191a3bb906b6880b41dba0cbd05698c0b464e20a5d0716820b43fa217b49816cde9441c9202d866e838f448320b7d052e82b4c41c92bcd84008300416920cdd04298368c157a2e4d055985dcc1c160eab06f5888a4191a0e3d120c82df4133a32710414828c415a617d310728208414020ceb136c890e46c4209b3075d822d472020b7304458356c14820d51076d83d443f82087104d44b93610a608eb050d8b452749b0cdd064182c0c1c7a0deb0bf58206c15660bb30639823cc1a1608731b488ae34172d278d855d8396c1d8d2b8d927488322671b0bb91db8828127b1b270d1dfa839bc124620f515468c5046622268d044b4ba3619060b03071e49a362fa220c91f064aa3617d617eb04d982ecc16960f2b053587e2c13561fb906468225c2fa220c91bdc49c363ede0923107a8a8344a1a0b2f06c1888346621250d869c87e5c2fa220c916528f8364c1a0ab316fc888a24c1b089b15024e83617a60da29506c3a0c6282220d85f585fac13660bb305a583cac14d61f8b04d587ee4191a37b90be887e5a77eb2025065f8add45be923f599888cf8473612df584898e7d42edd25f59ec283cc273eb0923107a8dbd415660deb1988824ba6deb08f30735823ac11360b970be883cc416623a89040d8b29418e608731cd8483d619ba17951b488382c12162e7505854add619ba) (ReplayFast.packedGroup 6 0xc2f04818a81a408f080105a48ae1c1e222d6b16038c86a570f0cff072f83cdc520d3d87856e8314c490e34871d438396c1d8e2921066987f8c42463ea511424ea1e15ba0abb07a385ee417261799135e4d21e5a020adc9243c314c170e1f87072d85d6c1e8e0dc714908f01c19a53b0784008226c13360ab30639832cc13e61f8104e883cc2520f3607074d87ecc1dd62e4114034d81e43d217a29303c3bcc6222175c9503ca564455532078bac835641e293c078ff18364a580f2739071a8326c7a220e4c9403c801c4e3637aa9003c320c7ff739111bd54bfee528226d89bfdc393c40360903174d8abec5bf60c65067b4b7ee73f60c650432839da73f70a831d7d89c6c5c820c65072b8389c3eee2b929d7dc3194101d2afb867f8fdea65f7091504aa48bee3fb60c3b072d82b6c1d8e0ac713904a3ee73620f30987dc379414a209789fbdca1ec1a06098304418e5ec4e360cdd190d838f464d60deb150d8adaa72f70801066e82f542f4e083705cf820fc51d60bab0bd582acc13660ceb064d823741b460b1312c14a1ee4db62e410bae82374153a0e9d04ce835b455762ebb147585eac1366096b0476496ee13f60f4705e3834345242086d0bc94baee66220deb0559839ac11d92abb866e89cec6a762f6b0415828ac13661fb30bd583a6c1b4639ab0611826f46bc5273b866e827742fba28eb05c185eac13660e1a9a9dcd8ec74763e3b1bd58389c122208a69f1dc395c12221f569b1dc319c146e2b929d1dc3cdc10020cdd1bd58289c3f4e1f6704f383c041c4e2d6b05d585eac3f56321b0559826cc3f660edd04de8a6ac2fe60ecb05cd8326c18b609e30753827c478d629e9185c49b6e19ba08eb067582bac1dd609eb0559826cc17661fb3063985fcc1c160c8b04c583d2c1d960b9b05b985eac10b60973077983a6c1c562d6b14758368c5ed6271b04918388c18460a8304de821341c9a088d0be68373461720d950bf28279417ca339b04008394445860f31044082f826737080105a482804120209d90414836144336096898cdc2444142d219b84f182b141be12e9b8fca8826c136617ab05f58216c51d60cff066e8b76419ba0e3d138d8a5ac11b9209b84b5833ac11ba0893047649c6e19ba08eb077582acc3f660deb074d8a06a6a373e1b042685eac13660ceb17208aa4a7c37088d15c9833ac1366085b04194a86e15663fd8990dc3374175617ab0559826cc1bd60c9b140dc38f418460da2900dc5e8c19360a9b074d826cc17661fb30bd58216c1ad6179b051583bac5c8208dd16b58a3ac65d61f9513754dbae178a0ea49375c23b41e2608329575c2edc490132eb97b58337410a608ed1eb587e8c10c60a929475c200419ba0bd50fea821325ed70b4904298399412ca095495b5c2004109a0ac105264f5ae1e6e34aa96b5c200416920f1105488293252d70c2306818368c11da0a9b05d9835aa4cd70a8304d98326c2f45326b866e8908460d53c6b86d18e6ac12460bab04ec82acc1315306b849582eac11360b351cd54deae5d2234ab07278ae4a57570ea3062e827ec1c0e0bad05864d6ae142635e092d5c3b0c735726a906d14a6ae1c120e131d558396c3fb60f47146c8b98275570d07044387eb41cd922ab8600830442fc20a409a55c962c6d962ecb10558393c659520ab840082d2419ba1f9507278958464223bf310e083294114a0b25064d82a6c13660bb30445834ac2f560d9b042d82aac1ad60ec3068e85d741066099d04148fd4c3f022bcb059c8236419420e3d0fde88c0411d92bcb866e85d8c11da087d06b0832e26b971fdb061d8396c15b60ec705638a4841b252ecb9cc58382a6d970b8b1365c2ecc15362acb876185e8a6597080105a4833744ac232111df98870411360c9b054d82acc13660bb307058222c1a5617ab042d82e2c1ad6378b1625838f464920829058e83b0c2fca08331fa987e0411b20ab919d88358411d92c4b85a48330c54920cdd058e8d14c2fca3b53043e820ca6f170b6d16c58330c7b160b1d06b18e1e27b172a4905a44b62e19ba318b071e4962e1bd6398b855983b0c5c41318b85a48337418460ba3044d8326c15360e9b0559826cc17661fb3070582f2c18d60c1b069585eac10b60b8b0bcd828ac4c162a610fac837f416b20a93152482d2410a608c9058e85d741d3a0f1506e9825524c17080105a48280411b20bb5059a85ff415720d130610824b41d860d1d04ce8393410660aa904144efce10020b49066e89d4c1d860d1d0bd185d7411360c9b054d83a6c133a0ab304d982ecc3f660a7307058262c2f160d4b07a582f2c18d60deb060d82e6c11160e8b0565834ac2f560d9b042d8282c1b960aab06b5828ac105217e504198fd4c3f02293305ca8facc1dba0c2305da8e1cc1a2617fd066c82b641e29387394d982b642ffa0cc504628e6cc2ec608ed16d983934149a0af505e682a825b670b49052883ca47c4139b396a985d8a53670be3078a833642ff93eb3840082d2419ba0e3d05b18358c3f7a0d8504f1839344d52084d052883ca4139a0bcd0fdc8f4cc17ea08ed05c483bc41e421ff9078a4f4ce10020a21071087fe4138a0f149499c200419ba095507898b74c1c7a09e305b187ef41b0a0e4d13548213414a209cd05e687ee4100a2bd30752823b417ea0a21071082f1257a70d89069282a241db20aa096e9c33741dba0c2305da88b4c6da617fd05f1838942ec536d384008388417ea17630792823b245a708010bb1838943f0a0be304d485ff41b1a0b2105164fd4e18a20e4d049a8a1e24ea70a5304294ed4e10020eb9045c8388415c21f8096a9c20041692099d052e820a413ca0a7104aa8de4413520c510fc082a64176a0ad90422823142ff9345385a4833741a3a175d04ce820a42fca0833043e823b467620eb895c9c2004120621e915498cc4415060deb0559824ac1756208304d1834747fb226a91cf48293255270cdd1f718308c13462d1304008c5041bd60ab305d58347450d23fd9135482b0465b13b13860083d241b62))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb305c58867e1d723faf055c4ba7e10ea0dad070649a7e10a636911cb88294c17a6221f1f574b27e118617a29a4fc33741b16089b055c827f41745209f866e8214c118617d305e9838f41bd60beb0bf58206c156609b305d9831cc1e160d8b0fe585f2c1a160873075c82ae46d22321f913782552443f3def0bae4f07e6e021f871d9785d6c12762ea6940fc2d2410a60bd30fe985e8c1d3626b90fd9828ac1dd622af04aa4f7be735e0b4896f7cda444d720e0b04858342c2f460ab304d982ecc17a608eb0bb585fac1aba397105ce4f3be776217a29677c2f4c2f4534ef8475895bc5e6138ef85b782a141b5d30ef8429886f47edf0a5306914bdbe10a60deb05f582acc136621bd058d838cc1a452d6f84798e0845ba1256f8559832cc7361296f86008252417820a489f37c3784172d2e6f86d683c326cdf0e5b0fdd499be17a608529d37c2ecc2fd52a6f842489edc3eb9226f840082d242eba0e6904148c81c3f020ec10660826a27f5f0801045883cc41982234e9dd7c200416920ab1075882e241cad2daf84a48cd8418120a409cd7c39a4173929af865d87eec1cb20af89f57c214c18560a9b04aa8eabe2fa617a29557c2c6415ca0c449157c39a43eb93caf856e87f6c445e35cb072d829f41a0e088705c3822f416ea272f8fd6825b2765f0c0107a482e1c3f0e0c47072d85d6c15b61fdb049d8336c425f0d4904a4820241412262f91e7834a2745f0dd905fc4a8be180221e107a4488be15ba1fdb061d8396c15b60b87076382b1c524217931ff08284c117927cf86a482524141235cf11e7c35c414813dcf85fd82c325b9f0ce3045e4d73e18020f490404828241a523f4f05204fb3e124617d10798823cc156625389567c382c1a160ab305d9823cc1b6624cf8400822c41e6209d116684833e2f0a1fc49fa7c28ec1a762213072d82b6c156a25ba99a7caa9c1179234f859087e027a9f080105a48f29c1e620a69056885d743f0208eb0559832ca6c9f0b490515838ac3f660c730779827ac1e62344f853485d72489f0b5b05204e13e10020dc104cc4c13e13660eb29027c23cc11360f310fe682e8a4f1f093b0bad82d6c3f0e22ab1a438a1125b1f3dc11b804d63e12d20ab306454e63e12aa271106594c63e6f4e0d2890c7c3c843f013e8f903b823a419d20ee9042a8d43c2f46089b05598382c711e0ee715754e23e10023f0f07408260475ed3f0f9d878355c1d1e0d4f1b484ec3e10023af7041b82e7c16020a811a004d43e1cbe0801066e8f7dc2f021fe9060c8349c1aae0d4f0680837746d220e0b0559835cc1896092b05d5823ac11360e7906d1839441a3a0a4d0726837341aba0cf5059a4f7de100236f70bd3820dc16020a811a0082acc17560d1d14754dbde19fe3af6937bc2acc1c153af7872f89ddc12ba17971bbb85e8c193609b30bd58b5ac4ced30f786a4825242ee22f778504829026eef3977133b49dde4aee0b49066e8214c17da17ed0ff6890dc1ab9257786b3899da72ef0cdd16b587eac64361fb3075e8316c10652677879b82d2410520e0b06858bb2c15660bb3044d87e6c2fd63bd8983bcba3419b9207790d3833fc1e6e3bb69bdbc23744f6f211105054eede10020b49066e8c4dc15920ec904e482c74416e178106ee8deac19d609b30bf28222c1b36085b04198244c616e09a90fc88205a496f178906248349417e130b7853885d8a416f36371bd589cdc12063910939bc33746f562807138d8e444137a0ebd054185f946a353937869489c8c19a5313798cb898dc173e083f1b1bced9c7d4d263785a48337410a62fd705f687fb41a9e2e41121bce44419d6271b04d9826f42f56084c97ebc393c1cbe27d7840082d2419ba2b9714038deac11d60ceb057589c6c72220ab304d982ecc1dba09bd075e8240c15060d1d07058322c1bd60b730bd58282c6a363c190414821341c9a1f9506ca82f94124622c31e2485f341ca2096904a08230415e20c4906b6824bc42c60b17054b8215c182e17e7056e8314c76b2285705318379c5c4528578fcb8ed641c260917070b8225c184e21a314fe4ae5e10020b49078882a447d4e0cdd138d83b741a3a35d898cbc2004144a2c97074082604552e086504534aa5e1a3a2d6b0bd5899ac64352c97940b8e05c60ce0ab307058322c13160ecb06f582e6c5a2e3517074782c7c48ce09a50fe74b45e1b4a099e9a8bc2d241052099d1bd583bac3f660e9b0bd18368c12460e2306118f05c1b4a0c8e9e0bcc50466220de304328bf8a702f0da5044f4a05e10020b49043285e9443ce178107478353c1e1e30671bd582acc13d60e0b06398279410520e2b197d4879e59ce30671eb382acc12060cb306f58b19c1a5e1fcf1ffd4b39e10020b9f058082a0476ce0d1d147585d741756099d13b3c2acc68013b678675826cc1a3a17ab14754f59e19ba30670559832cc1bd62c67069787f3c179e37ab140389c6c72220d1d04f282d8c137a351a9633ccec450ce246797b58cc445941286797988be9a60cf1fcb04758bdac5f4f2e411bd54de9e1c260c95048483092574f0c01056e83a142f720bb9041c87f64793139a786008384410220a4090d3c3474564d3ea786b389a9a5d4f2ab107a44da9e13da0cbe9353c5f7c1e6e37aa9553c314c158e0bc7189e4f29e172208b09653c80c419b629591c53c2b6c188e37009853c389415ca09549f93c8aac19b62959056d8311c690d2b279bfd8e49c6a4e179f061f8c49a6a4f0cdd17138cd1a724f3afb063288d1a624f0cdd1313820f45c4f0c3d07738ae1a4c4f0b49066e88d1c668e0dd5051e85e9c10ce0837061b85e3c173e083f049f82cfc51d60bab0bd587eac10d60ab304d987ecc18e60e0b0bc5833ac19360c5b04a585d7411ba17a306d1826741ada0d83077a8248c10520c2f14a3821e412de0ad30bf28c3ec1d0a083307578258c7b0d334787278811a468f0c77072b8389c3eee17f7067b8a01a528f0801066e8375417aa17d50433830dc2f1e28eb0bd5826cc19560df5118082fd41ada) (ReplayFast.packedGroup 6 0x9b305d985fcc1c166d118595978429a230b49047582bac1dd60ab305d987ecc2fe60a0b0779822c41e5224b6a088cf77c3eb97e1187298214abc230bf306958282c15566fe0ab08c315c104e0817065f83ab419060b030bb69e98417ce0f170bef9704660ee0deb05f585faca4020ab304d982ecc1be6080b0495822ac11d61ff307958342c11ba6fe1840082d2487c208c9058e832a44ce21789069282fc4140208a1079a837d287c3080105a4820a410d2099d042485e241e4a09710500827043f6a0df4a4f0d1b841c5e08af0fe7834bc114e1f570507830bc1d5a0b0330308285a8dc352e104e782b7c3ffe080f0fd28a81aa5c364e13170c7f9c18020c110bf087e94182e0857044b8e562c9c3080105a4826b481c20e8104c083c4418ce60e1902f8c1da81c367610fbb85fdc18ee0cf7072b909841ded67618fd292d8416ae17d704db8a81a96c36d610bf48263c199e2a06a1b0c2d241e520aa905225b586f4c2726105328363c173e175f0fcf88aac60ee0b5b06f585d6ce30238a105598371c1dde1fcb14908bdac1c4a35ab058f5e986107e0abf17208944460ed7261be3085e3c109e4261858198182f8c322ab052d8396c1e8e686104df8217c52b144618bae9e18612aa093305ce5a186160660610bcf824fc61b1606185a48214c4192307706f582fac2fd6081b0559826cc17660c730479823ac1136176b058d8342c10e608b115c69668414d20dd10bae899bc7ede0da2acd0c2d24d3430853041483aa42eba61a1852982e72834308e9067482ba41dd24ca1040b8315c104e0be7315085fac17660d0b0bcb83c5c6d2162a1ae508c864192e3076ae50c38bc185e3076a650c2a0c1e060d8306df8319c3f1e0a3715cf5a286503e08dca450c21244ce2086904145828619c60a5905e1835f2be432ea72e805bc861b5a087505865dc8618025e21071383bdc11ee09f71b488a564c2424d21072d827ec1e1a0b0d065a8aec29a430add05c383b1c5242728106638236c17f60f0d0586822d47579612186d6837dc457a1fe6af10db20411fe0add06299a08415ae0aa70bf78387c13de1fef1b488a564b8424f011d979e202b8432ea7068b828ec442622bd072d822d4103e09fb17375a0861e920c5339e0830741c3a1f67055b831fc1d7e36910fcb8a3ec457a0cd104bf836b410ea293105965cf061e920c5332a0955041b4e0a2904698317c10be36913da082b7495820e5b052d8341c110e098705c3998043f5a083b046d82fecde8208bd045a8225c1e1a22bd06d68297a95830add0fed827ec1e8e094933008256c3eb60cdb06ad8236c15b60c8706c383c1c188e1fad37a0822f4116a0ce30686821b417256f41862e8304c1cea0c6d0586836b410b97b41876a8225c457a0a5f06d6821d4161a09fb05fd8396c11b60b8706639ca02aa835f81056e595062fae7381076a93a02b28321e306695a5061e920add0609838e414060a390636825b416d20b08a720c300415ba52412f408a48411660ec714b28396c15765a00a920c300415ba0f4737008331ab8830add076a833545d4e0a3b049d8396c2eb60abb07a387e1c2f720bb90bc98bb7c3f257f8184be822f2bf037381076a8ba9c1476093b069d8396c2eb60adb07a387e1cc2017381bb808a4848a025301056e87f6c1e8e5d010fc9824ec1a760ce3047185d6c15b61f8719a75c60616b63de122805860652425280a0c0c7e4c62722ea6af40c7e4c7dbe7280a740cba9c44260a3b06718396c4b457a8184a48352410120a0915175ca0682020adca940c314c2f261f930ff18238c19a56c8187a4838a412524c00aa40cecbc52b24f013c40c7f6c187622fb072d82b6c1d8e0ac714909fc062f261fe33780c304c5f314f0193e783002ee030ec706e382f1c1cb6175b056d87f6c16b60d3b2e8054c061cb60a3b05c392804ba030c0107a4825241a92177105b88bac28a030add052d8336c1cb60adb07a38311cc203373f0fc9504062f261f9306098b73adc030e5b046d82e1c1b765a00b300cc3dc18014601990c8c66c1c5d5a018bdc8aa8417714a01861d82b6c7e7d520186f585fac15660bb304758342c6e714c0186db83b5c76261fdb061d8396c15b60b871f9f5200613860832b800c37942f220a78b000c200416920cdd06c082e0415620eb1071e87e2447ff3e3906f54f7fe1cb608db052d836ec786139ff84e18ba2253ff09ed07134c7fe196a0a330520825341a623f90937fc27b41cad3aff84008e6c455020cb91e7fc330411612cff84008a3ec73623b3f1a774a3fe7c2637ac987fc337410a617a305d182f4c11860ed3046e838f415d60afd05d9885fa6aff0ec3179c85e8a72ff085314bfc23ac11363cee90bfc5e6c19253e7f86d782dbc153e17ef07178e3bc112a17d90ff283664120a0af91b37831ea50ff36a705fb4c1fe1dda0ced077b4fefe1dda0bf697dfc200416920991079487e041a42178891dfc2d2410a60e33053482e724b7f2cef04294e6fe10020b49042982f4c1e3a17a3064d82a6c4d7209b305d9821a417e60a0b055585e243fea09c104b84c2fe3fea0bbd0bd14fcfe15ba22fb1b9fc238c19c6334e9d9fc32e4124a0b2105ec48cfe1e4a08a5076b8235c3fca0943109f4a4fe15660e0b0414484fe18ba0f09069283c94114a0dd7076b8235c1b32098506a2825ec1af60e5b06ad83b1c11760ebb067d8231c52420be904dc85e4c2f8a09d49eefc29a41e612ddf846087e026bbf0b3706d6820ec10ea08db1ee74877e117a3edf84718a5925dbf097d19094db7e3f420de11d898b63c1c6d32df9e4888b7e10020b49044d8266c15660c7306598382c69a120df866e8214c2f460ba3077e85fd417a60aab1088823727abf1f6114a44b57e10020b49044d8266c15660c7306598382c13e608b1162f83cc274bf080105a488fd451f608b1162fcf29c3f222d10922fc2d2414d20dd1187785d7240bf08b106f582acc11e5379f841487f4c1cd2095495cfc33741dbe208111d8838f25b3f089b054d82acc1766)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fc305118308c7cfe0b9d0bb5826cc1d661f810410916a4cb5309430497516a6125e3a1938d482d9c116e46a8b8d4c38fc1a7e08bf04d782fbc193e0d6f06cc8384c2fb2212304dc51aa615ba0c53385482bfc734e0a5b05ad8336c1cb6175b056d83d1c1b8e0c472c5482d0c10de3f690477562a615ba08bd0fbf8d842e1533b99047f83d2418a65729040e828741c3a4209063f55ca652b24e41060f51ca619ba0da30bbe85e8ad65308eb077582acc3f660cb307798dac4b1a15d29867f83374f3920ddd2094823ac19d60eeb0559826cc3f663271042d83a6c61714129b5c482d241b125829331483aa443223270b314c5d745b7a0ba3044d8326c1536099b0559826cc17660c7306598382c16d6088b04b9827cc173a23ed38e8560a616920cdd31e48268c1d7a57c90559823cc14361f9b045883aa459e157c985b58c9c42eba083305ce8216c6ee209b306799c742c79345c9055982dac1bd632710bae82e745ae237711abc5172611362c9ebce4c33741c9e0e3d1af1837ac17d6081b078e82acc13660c73047585dac10e6175d1b588813c17395ac987279f322d59317f906a582acc1436089b05c182e8af99374c93c64833fcd1920cbeba64c23acc4e264c98559832cc6d6178c98bb682784ff6168c9866e94e246d620ee105b0832cc1d660db30bd9821cc156609b305d987ecc18e608f305458312c19961fcb049582eac11d6089b0fcd8272c2f96176b068587e2c135608cb040d92e24dee2578906d182af41c7a0b35067e87df4d4927c490fc882c74189a25ab05465a92610a60a71077283b4c13860a9907225f1261b0a0e992c2485e441bca700105988255413f20878ac24c214c1e3a3efd0bae8322414a617e504e282e7412aa0f150be88caf2af130cdd0bbe8d78c1e3a17e5185c5ae261e3a08dca5c4c7db4628230fea9c4c200418020b49056e989c480e20d6d0fb69bbc412067809065983acc1b6608730559826cc17660c7304798202c15160ccb0fe58226c3f361ff30bb58342c103608b138e88cc441d2209910bc883ca415520ea9066882e2495a209550bae833c41a420b9d054e82fc4617217d1149e83d1415320da3042283d0c9a124e09041a830d4145e0bef04d7829b474320d990ff28221c6cde0af8a684c300415ba0a19070c824641e4e175705c78233c1c1e090f05878e64474321fbb072d89f029c130b672e04824bc175e176f045b87dfc15fe095f047f8219474323c9ca104c7ebc6efa1f6eae04c22dc15fe092f0fbf8257c11fe086525585e02610020b49066e8214c96e26cf10479833cc15e60ef304f982acc13660bb30fd9831cc2f160d4b05e582cac1d560c6b05b5837ac11160d2b0bd58216c12360a2b04cd8cc4464e2175d3f7882e2411520c7104aa93dc43f017ef1844485f94d2e16ef1b27892dc4d9e208f304f982acc18e60b6b06f58266c72e20ba33178df3c464e2175cbe78c214c1c660b9cb678c2d2411625a71079482e22c9e30cb30759836cc10e60ab304d982ecc18e6089b0bb58342cbee3081b37b8c9a7c2f454f71849982e74617209d105c182cd42efa25ab111452dc61692085304058282c15660bb3070582dac15e60c2b04589c74415520ea9187891182d2e3095504008214c1352175d04c885e443f2209330fc087ee4191a0b9d069083bc4d9a15a718400822c4e3a20991069087e02c4e3080105a4823ac15d60eeb055982ecc3f660cb3050583bcc116271d104c883ca43f020d2105c4501c699a27fb185a4823744ce20ea90505822c417660af2a3d8c20041692331106f582fac156609b3047987f2c11d6176b05cb826b4e3a208b1044899ac4457a08c9055483aa42eba4eb105928229417ee0c1f38c0880c29d63786104295dac61cae08a51dd759ac6e56208eb0559837ac66224a30a558ca564734d72b1a918928c2a5630d25079282bba856308010424831241a422ddea658c200416920cdd0429821a414d20d9d04ce82974e3a208f3067982bcc13e60bd30559826cc17660c7304c585e2c1a960d1b05f98292c1416099b0bc48368c12e2177d0691828041d8208c106ec82fe41af21fb8ac98dc74410922b3105795c4c610020b4904aa87f2c14560ab30fd9832cc1de671d1045885ea415a25ed10fc05a8c664320e76a518ca564734e092ea918c2d241e06331106f582fac2fd60ab304d982ecc11e6080b0fe582c6c1a16082927e89ff442eba403184d682e5affa30b492fe8c29a4dfa371d105cb53f469ba209ad072e92f44164a08a536e89c6041a2d4bd185a49774412aa1fa904248a564dba15dd18fe98214adba320310ff353746172e0853115e9c744437a0dd11fb756746834251d106c1832fae3a309ad07985474693c2561104d697d44197d5ed184008214c11820b89050582ecc18560aeb04aa87f4c2eb94ad1840082e2412aa0d21068a82fc2f9a31f9504c4826a2d9a337b9078a5334611d60eeb055987ecc19660ef32c68c2d241e6208b117df83aa46f6d60d18bd482b445bbe1788afa8c200416920c83058185db496a20e8104c083c441dce60e0a5a8c200416927e113428995441b020b81055883ac42f1223ff183b59546eca24850a2a8c3004424609b90be0829041d420c2505bd85decfca30e5b06ad83d1c138e3720bb28c200416920cdd05ea85f54147a0b9f058082a041bea08ab055582acc17660af3057583cc411621f5d046e829a41d523400b428c353cf4c14851aa489064411d60ceb057583bac156609b305d987ecc19660b2b06f582fcc14160aab077983cc4116269912ec883a3c60ed5d91840082d24105243e10bd48a9bc2f120f250460825c2d323080105a483b249e220c8117df5064610020b490fae823748d220ec9278883204c0c1469184298354cd5215a9187668fa3ad5230b490414829a41e6208f3067982bcc156609b305d985fccda21549187058242c156609b30479823ac1136176b079887d7411ba266f06d187f34477d4f1185a4823249a221f5d046e83aa4116208f3067982bcc1566) (ReplayFast.packedGroup 6 0xbf5047651e165e622d6f25c256e161d9a37aab5c2c3194594d4b85a74282e5ae70b0add1d978dc0452b24f010fed820ec187622fb072d8236c15b60ec705fd82b1c52420d0d0bc9839f44d79418585e89c742fd0b6f010bc957a1616324f05075c53a1616924d9916cf9c744105261790bd156a16169208c905949abe4144a08a5059282494ce095c85856e8314c170e0ec7045e82b8c19a544858bc38271c6e026180b442c2d545d4e0e3b049d8356c2eb6177b073d8833ade0b32df05cb53c1617160bb3054d8f242ce0b1f7f045b83a7c129e095f0fef82fdc15fe5a0505b39f41615ba0ea3047f8307c19c608e327ac838241c2667f9072d8376c3fb609472b02978141daa7ff8af02c25241492296f04a29efe2ac0b0f49062983254152a3936ad02c2d9c1c267204a502c25ec16897205847f94816c4b235cb2a028396c1e8e0d93046a83824abf15405860083d2414b60a3b05bd91c641a520c950ff88309452de5af8bffccba9c9d020e3b06a18356c3ffa34e2b3fcc3d24fb320c52bdfcc2b74e0b2177b0fbd8356c15b60b070bc382a1c1a221fad045e85dd412d955f986008d72cc4b2094914b799be41cb60f4706c985d5415aa29211cdc8371c184a175b04d08913acdf30c01052d93864b5f309a105205abe65e6208532ebc82ecc1b660b8b0bf583ae415726f790bd18226c19360e9b0559826cc3f660e0b05e58222c14560f1d052985f94643d6f7984008337410a617bd071e827f411b20ba30fc08326c19820ec104d98222c17a63234aebcc7dac15360ba30bd1915e415666978a2bcc214c693e0a53104f5a5e61bd6397131785c5e6169271d130bcc99bc689d4179840083374e4f21fe9040c97b6419715679851d824ec1cb6175b0fed82d6c40620e48b93cdb964d8f20a25063290564b0f27158b63cc22dcd0f20eed20ac961e4e2b208a51fdf561e61aa60852b43cdbae4bf720ded07a782d7c147e0bff2fec57ee61cbe71590592824943efe0c01056e83a8cfd720c41070c83464171e0acf06e7834f4167a088f05479f2e41c260e09041282dec2ef60e5b06ad8251c1e8e09c706a198602fd730aff04af9ff62dd734159295c92ae4b5727fd9066f90ae4181d5ab986c790ae414ed4ab9853290ae411ed52b986af87fdc857308a538ac5f2e61e920c53279c837b4183a0a1d06738233c1abe09ff0bff9c564124a0d9f0709838241cda0887221c8321a9e730aff060082b74cc720e19068c83c9c1b1e0b8f07a782b3ce2b20b2504928223c151e0e1307048209416f6177b0fbd8396c1ab60adb0fed83d1c1c760b0704e382a1c5d4e618104a4830344e5d663987a48314cbfb20a650bb287d94174e0b5f0faf9c564124a0f1f070983824e0b20b7b0bbd910e61cb60d5b0fed83d1c12b6178710188dc0451b20948bfecc7f7cbfb37d5934ec8239c1dfe2e41047582bac1dd62f31055982ecc3f660b250492837ac17160aab074d8287c133e0ba327ac82afc3fea4cd90bfa5a7661cbe7159059299b6411fe0b67342c8307abdb3085305c582ecc15d60a9b1e7759b66169268d9044d83a6c13360ab30fd9831cc1c160eeb04f9820a4bfa21f5ca66cc200419ba3ac1077e832841c7a0c7d065c5a36610a617a33fac837ac156608eb1dd85fd66197e515912df823729eb363591018955046e020b870fc38396c2eb61fdb049d8ba9c8e316359866d8e29ce3017d59a0ac9a5643eee08a517b587f2c18560ab305d9832ccc3316959b8ac8229417ed715997989a282a2b30cdd3dcc99e6282b317f71720822945e616e59a1cc82894114a0b25045b8fefce4b20bf6ad2cc2e1c1d8e370113905c9663efe0aff2e2c589661daa2ea7189c8364ab8b30cdd04a78257c3fbe08ff060f82d9cd0b26059065f5a166594e3c1f2aa05c1661c260e090fe258166d71208eb07759ee6415661fb306f583a6ccf3320df071e51e661bd63970bdccc337415d60eeb05d987ecc15560e9b185f50e665e626b88beccc28ec1d8e59411d55536661c160d0b055982ecc1b667198bcccc226c409e17a3133785d72e33308f306c58867ac3330801050582e2c18920849075c82ae41d82218eb34cc2ca4b0320b96bd4cc7e4c2f261fe31bcc8884ae5330b292c0c54a66765e3486b14cc7f6c68424c98be4ccecbc52b24f01264cc2b743fb6083b061d88bec1cb608db056d83b1c1b760ac7149085ee417722edf0bc95bc6614d21f5ca78cc200412421fb4ab8cc20041e820f34a38ccb6bc18017b199eaf82002b6330ced38c09390296330b49228c820a41c160d0b055982ecc11e6080b06d9822c4856271d0a28cc2d2482321f5d153783bac2f521fb307799c74282330b490434829a4b2616e199a90820029c33521907a45d86610ca0a16ab0cc5e64173222a0a30cc33b4197d7a198bf38ed62b4334d21170882c3294330f471eff8331aa4330a3b05bd8c63a84330c01056e820d4186a0d3f064f8384c18da08873f288321ab03308532d6482894172a1f950552822941a4a0f25052995fa29fd30add06718877aafd3094f3f7485db413c26de8adf4c2aac3fe96be9856e82aec1d760e5b06ad82e1c148e60a1045e5b7a6169245e9046e9a7a41d5208b0a2f4c2004d6520c8126885a7a611e60ef3055987ecc1dd63271046e5fba612be0801066e974a417ba1fdd05be83c74aed208eb067583bacd6520ab304d987ecc1ada0d8906598222c1de60e9b3e689c7448e520e9104c885e4419a20f430fc083b44f2d2090305d187f0ccb523e7eabb4c23742eba0d6d06c482a7492d20ab305b5837ac173a0c232cb48fb3cf2d2090305d1955a65ae23b0704c8822c2f2d30aff2534565a6138622df06d1525a611e6089b04589c7441d2209910bc887e4419a2472907a19aea417460903057f9dea494d3092f1d0c9c6a416ce08ff060083d24197e586906d885ec412520c29119f8335ab0d31f7f28349c604734e5728a834d4ac414de08950bec8384c52b245512b945dea6100217d1076882e743f02304f0bb55aea61002)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f00bfdadcf1417455fb5847583bac15661fb306f583a6c72e147b5848196742f76b0ee905cb56ed674de3310b5dac396c11b60cc72d2c54ed61b6617eb32da50ed617ca4800bedaca5945c262ba6b6dac3a6c62223bb8badac32cc1bd665b599889e6d28b6b176d3faa5e6d667627864acdac30841c6169b584298294c1ca60b970bef82d24c62a50b5041485dbc1ba20b15215a8214c14ba1fd3245a9c4c4e3a20a891ac7823ca856b0baf3e5ac2f94138648b5116f9c74465be472906798d78c1366085b185c522d66d620d891cc7542d61c16090b068582acc13660bb304798226c16360db31b589c74411627d3505578270c499e596923948348afa6b0801076887e041b220baeba9ac7dfc19fe423505cb9c8d41d5e69358429984d41c160ab314bf584d610a645d5046e82f4c2f46089b054d8266c15660bb30639832cc141609f33f6a5c8d62fbe5235996f8e1c46d6142358bef8337410a67f5531ea8382c12160d0b0559826cc176608f30625823ac16360db30bf587d7462820b971b58965541e62177d071987f346bc60d2306de837e4f2aa0baeb1ead0354172a1f95055283c941a4a0ad305cb97b54175d45d5847582bac1dd60ab305d987ecc19660a0b07799fb566d627de4af6ac2d24138678d5046e87d741e3a0d1d0414932c4133a46190fd08dac419660ab3044d91ca46bc60cbd139e832fcc9ab1fbf3790829faf1ab0b4904759aca41566082906598dac4666140d5adaa82e5afeab4755327257d5664b2314106f59480415661fcb3aaa51d5660ee33e1370c56d56d5ca36b10659836cc15660bb30fe5823ac1a1608dd0fae9d55616920853078e8de7a8aab098d1ddb5e5561e0a39feacaadc794144a0c5505ca87e54114a0aa5079283494a82a08dd0fae82a74d0aa090305d18226c15363bb9055982ecc16560aab262a824bc12860cbea62ac200419ba17f536729085419021fdd0fda5a15611fe605504975c15610ea0dad2d0c58156ef2a17e90bc798c54182e7b15370a5de5616ce095f060083d24fd2a084106d882ec42f621fb10494830dc10ee0dd7076b948541c6e0ced070996d141cda08250fe28221c14720d55072d93fa494097e95a18a87dd4172e17df318a82d24b52a0ecf398a9b852b52b7295071f833b484317295840083374b12a6e1506768206418320b4f064783c3c6b824a6507428343ab12b0b49384a82d3ce6297095a04a96c54c12b0ced25185025610020cdd07429ec5410320c1906ee87f74d5920d0ebd8adcc5416915b1585a496c641e1e7315a65892b9410516315a08a82d22862b4c15290a87e3c1d2e09df05df83afc2fde0a9f370a8384cbc2a7e153b3282614b2d20daea08ac2324cd317e15a30c8848abc2b46192ce85b8561746089b054d8266ca9220ab305d9831cc19660a0b04f99f792a42b7c15040b90856c9ca39bebe0ace6fc16060c832e7253056192e7651076f5505619ba08eb057583bac15660bb30fd9832cc1c160a0b05558246c1de60e9b05d18368c157a5be50bee9b39417055be5866e94f943fba7ce505c154f96fbca0b96b1f2c3a7c94ca0c1ebef2c2004169258d138e8822c4c1a20828b2f2c2d24d3ca7fb12a48820a2d3cb08eb268889d9ae3cb17df07279ab94172d41e5b97294804110a72e51798837ac2fd60ab305d98202c1a166464b572c3214f2c94ae5864295242e5cb0d3904428cc44f0c942e5864282e5af9cb08172e72c321490a16ce584008337417aa17d506fa5939619060b032e085e396127628450bad87e1c5d8170e5855d82d6c3f0e2ec115d35fd961d5a0d8322325bd96b8827c98a7b2c396c170e3486abb2c250416a16765866e820fc5c822511071e5ad96169208f3047590442a6cb0b4906f585fac15660bb3047987f2c1a1671d104aa831a410517965a03892c62b2cb33b130cc5a5961dd22f6b3c32895bc3f95616597608f084734d7e65860082b741d8e369906e35d99615ba17b905dc8f0c410b20a3911105a99613da5540a532d8d64734e3c31250c82aec42460e5b04098284cb90a5a58aa32c2bb4197d6465a45082d2288cb0d393c32d05e41ada0e5f072785dfca0cb5a850fbf8253c8f0a0a250fca83294114a0b25049296094131a722505fb8257c1d3e0b672152822dc3fbe0c1f335283b5416aa2ea7051d838ec1cb60d5b04a383d1c2ef60add0751838241c260c25312c85e4c3ffa0ce306a159a9615fe0e090709829fc11fe3caf052482dc4fa0a5204a152c22dc18020add2d1290494864a0835061a834fc117e0f4907048384cd84a0887064382a1c1cb60d5b056d87f6c1e8e0e3b04e387dec1492292105b88364c1a520945064a9c162864b0e13249296714a78a1fad068383c1c1cb608db0fed87d6c40622e60a492c2b7418a60e6329e282dfa824b0ed505aa8ba9c14760e3b072d8356c1e8e177b064394892b44b0bef068f8247c818972259c8896e12a44b0c01056e9d094106a0c353612c38241c26096cba12c38241c2670592b3c825141b255825b78282d2410a645c504148382c12160d0b0559826cc176608eb044d85dac2fd60ba30bd18e5c4f9e22708b9e2cf6c419b953c58704821d412da088706438396c1ab61fdb04ad880c4f50145c5a5229a714172d59c586bf90312d38b46452c62907142f46434504765071610a676c5077987ecc1dd62708bb62c200419ba71d1045882b441ba2266f0bae823ac15d60eeb055982ecc3f660cb304c582e2c1d361f8105d183304c68958c586b582ecc15e60aeb054d9c5e42f4540c5b42c8207c15de0e13043a9ae141c12688539c251d161a120939061256d1616f6177b072d8356c1e8e4484b1a2c934459fd434584008337411360c9b054d8266c156609b305d9831cc16560b7305c582aac13e671d1045882b4416a20ac1066082fd419720bfd0fda5191617a271d104798e0845ae14a4585a48297414d26fd1066e823cc19e60af304f982acc13660bb30639837ac1d16085b05c582aac1ad6099b05d18c2e41c7a09fd077e832e4709e) (ReplayFast.packedGroup 6 0x5b8d3ace5ae7613f617fb072d82b6c14b66f8ca1cec7efc175e0a7f04c294fb4de41759d84298294c15a61fd30be982f948e520da31af1832f4dd3a175d314e89cf4c9a96e9d8475833ac1dd677ed0559826cc3f660e0b068d82dcc1de66e0d069158a7616922e3d04ce87f34105226f715025d27662820deb0bf582acc17660d730479823ac1a1608530fe982f942fca5dcd0bae5bc76d63a31410bf582ecc1a160bf7055287db4bea96b1d85cb9f4741d0a098505fb9a6d4ea697d1d85fb82d24b71a5eed0fdf8a564b6320c1f079294fb4de420a7f3bf69c87410520e0b068582acc176608f306d98dac41e622acf066885f44e05a3f0305d75c87610a60bd104ce85d74a03a0ab306b9823cc1996677538e882f4c13a60e89239483914193235e2a80ec88a41846092305698d78c2ede0cbd3eda5dfb6169208eb077582acc3f660e0b0779820a417a2373ca9f6c2b7413f60bfb0bfd8396c11b60adb0bed8341c110e0b8707638331c17761fad149087e4c2f720bb934a09fe02bddb5b55079283494c7c976ed8fb482ba41dd2221905fb8c1fcdeca4aed856a8ecbc8d9952edb8a682fdac5db538d3ccc82acc1bd6556923cc533b61dda2a06ba76deed411ba1f5d06b383c74169260ed06e4829a441920b96b076c2d241e6e0828bfb6d0cb418aa0a5505ca87e541ace0f37042994eb412a67c6d072f8214cd8da2a911c38884c4f63208dd0fae9953459de0b49066e8226c19360a9b0559826cc176617730bc58352c1bd60d1d0525834ac15560e3d2b8c9d8b413ea0bfd37e683bf410f20c05053492d32f8db546d2c3c9b1b6f45a4c75259682372a8db38711098823744b7e0801066e8214c11360c9b054d82acc13660bb306f58347414960d2b0555838f4ec5a1ff506e082b0417a60d78a9d6c2d2419ba0853076e9dab4f7322e41046e9acb415866d2d0bd18359419360a9b116f826cc17660d1d05b98292c15567f2d0ffa5dab6ee5a0ac30bd18226c19360a9b074d82acc13660bb30fd9832cc1c160b2b05b98292c15560eeb3d8c8b90411ba0e5f05a483374ca9a0d1d278c827d4fe5b0c7d069a835e41d520950bb96dccb41d361fb307758b90411ba6b2d872f92cb61a3a7a2cb996c9ce42efe0e5f3d1650cb610a60953072f964b2da5b0cdd056185e8c40420a9b063e82eccb7d1592da172968b2d25b17e7061382a5c3f2e0857052b8385c1dda460d1f9398432ec5b08010fc083cd41b6a09f4bd16dc534cc195a2d84298294c1e6e08533e16823a41ace2deebe16db0b498ea2e90b616c359ce29a281f3306884c411b9442d840082d2415620eb10fc48395ae05b0a3b049d9e3941cb6175b387282abadf9b080105a08250414f157cd8442824bacf9b0943068651f3665be38713d8c56f361c1a21b1046652f362f3a1fe3063654f3615ae0ae527a650f364d960a0abee6d868410a55dcd85a49243410514dcd840082d241e22089105985173618ea0b0cbce6c2ab46afd59cd9cd891192d39b0ead04d683a5ae39b0b192aa68385412b22c90bf66ccc44114a41e5040d88f84676156cda93a87d72cd9b0ee1228c51b3615ba0c53203a9ce143fb60c3b117d839d41cb60adb045e83b1c158e1f63122255336c19a0ed51753828ec1a760e5b056d83d1c178e454cb066c2b74a9020c52bfa6c314c4246794d170953d3616320844bba6c26cc149609c323a6c2f9412f17b4d870a8c29ab69b0b49073488922969b59b504005cd3618020b8706238396c15b609fb066d8be441c19754d872d83beaaa9b08793caa595366dfa0b48a2a6dea6418a5794d94d187e4ab29b66750fd0911948c01714da746835b42eda7b8d05cb948d4db1a5b8d212682bfc11fe095f0fbf82d9c10ca094f0fef822dcc89a1fbea126d7ed4a71a36b13626c32cc10e60ab306399c032c89b0baf065f829fc130a094314ac8e69cde4209fb0bfd8396c15b66f8d85c382eecef1b0c01056e82ee4ac3217b8bdc6d9634125d5b8db48682d22d71b0b51045852e361ae608f333ba54e3616924645149f9e662fb1b17a92f6882d42db1b558d1b589d63673160cb2aac6cb57c5595658dbada82294a76a79b5055982ecc10e608eb044d8342c3ed60c732fb85ba367c620a2aa746cd5fcb51a387105cb8dac465bd7a8dbd8696832b51b710d07279cc32951b0c0106298365c132e7619048b836b46f5a28ff041c831d415760ebb05dd8396c1ab60adb052d8301c1c8e0ec70fe385fec1c0629210669824341d260c1518ff5ec36f21a08dd3586c23ac4dee45d4b986df43411ba0b973c8682fdafa1b0853077587ecc1d3617a305e982e5cd26a6bf4bc86c2d24941a690d84649ca62921b0a6933ba5c4361e120e4f3306584364f1e5e0ca086c9e3c5d4e5e0d8776991d2dc1b0b49041483744cee9560d84f693d62cc1b5a0d05cb518365d4e278f070b56836d7ea680d2506c2d2410a60bd30bd18326c1d36099b135c826cc3f660c7305b983bac13e66f1933ba5a036169208c930065c0361136081b1cb85803664e20ab31cbf5ffd618020add052d82e1c1c8e0a41045e8bb041aea0e3907015afd611ba3b390475833ac15d60eeb04f597ed42f460ba30559826cc17661fb30639832cc2ee60e0b07a583b2c17960deb068d82dcc17e6088b074582b2c17160dcb0779838ace78a6975187f8200416920cdd04298294c11860ed30be98348c13fa0afd1d7f91dd4105267750568831a42f521f8104aa955d41c4a0b85052282d0479fd6775bb3a820028eeb080105a482324135209910fc082a64caea4d7504aa8391448e20f14a6bac2e54f2ea557586c28dbaacaeb08010510969c2f2eb4361071282e12d2eb080105a49f9d43f020e7107948b1c2fceb0801050082304f4ea0b30bb3ac2cc4aeca0f30b33ac7e8488ca6a30bd3ac20043f02093106a0823041161527585d18e5c4f9e142758fed93d94c5315c75bfda85e8ad8eb17d11cc2531d61dd61fb3074d8ab2ac8eb5299314c825241a920c0107a482024141229591317501d652b2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62a305535c18e6d2277a304818cc4410360c73043992e8cff8577a39c389288c4f6167a3857282c64e746307f36d182fda974739b11c685ce8e10020b4907888324414f17da3862592c8c14956da3a2519ea8c1206331106f585fac3fd60ab305d987ecc18961f8b04659c734170a4f4d1557821c412c622fb06a483b5483017aa39c389288cbd096aa3840082d24156209b129e658a8eaa8263591b8082e1c3f0e0e5b0bad87f6c12765f20a251c200416921f69042a8da44156209b127a682b5ce70263591b8082e1c3f0e0e5b0bad87f6c12764222ad91c332c15964b238559826cc1bd60c9b102850c8e1a165bb515485748e14aa08a5049282c94e4467e2338919d88c163e1f772b0683bbae24729ff071383a9c9eb20aa6bf11c395c15ae09d7137f93d62ec475a2304818cc441e7238d13fe15688e70e244652511ce6c4172d7223867b837bcac1a089ea111c395c15ae26ff3e015b08e3f960c2b055982ecc1bd633112e015e08e1e1a0b0d045a967f29047382119885c08e138639ff04bc83c6412a17fc38ff39a9941a2d6fc3b08182d744a223310abe1c34e410ca09430fbf9ad0c131a177f040082d24fd8661c3068282614d3860f1106488209c194e0ee926e69dd3419e569c3872f833fc1c9e17df22fe5870e1ace50432ca15fb0e18a608ad0656826b418ae08272da183414160a0f0506cb8245c1c2e530331ae8bfec13da0abb075d8396c1ab60e47076383b6c17b6087b2fa187d4c2f8678fd045a8deb411464a8cafa1c314c19a666fd065182f0c6f5a17e3063a9fff2b6870e5f3e815ad0ee8860d0504c29e90cba860aad04d68265aba87794307748315c102e0c97041383c5c96f97943a4a19650e1cbe0cff24215250e10020b4907888224419220e6706538209c16620dc30679826cc1496474cbd21c2d2410a60bed0ff6821fc2f2e17af055683ba41b8608511bac8b902e8874b8304569410c19fe177f06b38397c908717df072792df2a0870b05078283214122e0e1717fd82aec1b760e5b046d83b1c198e292106769fd3297070e5f3b819ba0cc3060cff38c190b94ab0669833a019160aab070a4f3a018313a8b070ddf0733824dcde79698385ef8259c96f97183865682ab42f7d6183877483954104e0c573e815ba0e1692085305f685fb43fda0d4f06ff839fc10fe0cad067690a0c1dd21796a141c5d7411d60ceb077582acc13661fb3063585eac1d3657030bd79ae741e1a0b0d051a826d4109a082d06618308ccec97703a2ae9ac0aae070f0506e18ac048e5249bd33b25ac0e19da087529f682c32a6070917368198d748b997d03864b8205c8bf96d03870b8245cd73a5bbd07865940e1802178706238356c15b60c87066d8bddc14d9610385749700c42220b5caf01c3ba4135a34ef0bae5d80e135a6964ab01c37ac2fd6081b055982ecc18e608f30685821cc74bd6203bc329d63473617c0385d297402b8070db32cb25b00e110a0c85050b5d00e1d865a90aa01d7ff4197e0ead31fe9000c690e0c47056d8336c45560bf6a001d33b417ed7ffd841c8380abffb0b970774826b4197e63fd21fe83cdcf7fb53fd23e682fdc175e0985208654ff61dea4260b1fec5db487fb7f6d183b837ac2fd60ab305d9823ac1a1674eca2fec7dd480624b7cacfec2b7418ea0a75045e9bbf47c220b86a0fec3d2c1d960d8507625bbf618020add065a822d4644166fd856e8314c15760ebb072d8356c170e0ec7076d82f6c10f60cd33c7e832d4116a08bd059185f8cffe978fd848697df418ea0b9907a89afa415f21fc1040a87dc2befb0c01055d82eec1cb60adb052d85fec14820a7504865adf619da3b58a5bec250cedda5f3d04c69e6f41ada7ebd2558929f41e6e091305fb9c534c62a495d14ac9d9f49cfa087533e682e5cc0fa0baf068e999f29cfb27d7053f5d9f61d0a098534da599f6fb7a35e323948226cc9922d5ea53ec370c19866bbd04898d78c16fa0baf24ae8a564130a607d0686825d46c427e650bdc8a4841b7627993fa6581f6af7a17b93bc682e642f320b873aa683ad2af7b0add055d836ec877a2e12added2ef415b96bbd879b94bb2977b2ffb1bd682aec1b7643bd873e9aed2fb7b0cdd06de83af410a20be506bc90ed47e520e4abcdedfcf41e6e5ebd30de526f619ba0abd04de82132c37b287f05fb9faf61222795caf5ecba4411d60ceb07759ac34156609b30fd983aac1bd60b730bd58216c1d3654bd068e83b0c56d60a8d076691552a97b0cdd068e83b0c8e520e3d04de83af461720e4d21da85f941ca17f3d879b9e732be7b0f37379ed5574e29a46dd076697ed4d89a56dd06b694cf43f4262ed2ca654cf697ba5bdd271e827dc12ee2959249e82aec1b760e5b046d83b1c198e29213fa6524f615ba17b905dc8bfecef1a1799122a8300c61454e3db31e8ba9cf1ca0baeb31ec3d24765e0baf14229ae749fba0a5b05ad8396c2eb61fdb055d87eec2f7609490bdc8bfec10120a091b10831e41a520e75040a8f9c4161a0d0d15d582d3411f14fdd860083d24ef1a0dbb046d820ec425d5bdd90b19b1d474314bdd840082d2455220b971e488cb7c11360c9b04cd82acc13660c730bc5837ac149609f3276e8364416820b310be882f4410f27001041453b7660e230f1173c55b76f45a6db51e4851b76b5ba78dd05cb56b76f45a0d6d05fb82444175e1fbf053f826141b5a6b9d078682c34116a0c75053a890e2f1bb32df374687e84a1ba546505fb5437617ee735d326a827ec17f60e5b046d8296c1476083b175391c64ba020e9f3da68307ae6bb64d50bb798d7613f617fb072d82b6c14b60b8705dd8ae9aaabb465d04889157613da795db7b28335495d9695d922f92e3292bb0add0629827ec17f653ed072d8236c15aa0b8707638331cfe021f92a32ed825419da579d044d82a6c1d36099b055982ecc3f660c7306598382c1bd60d6b0775827cc6282605d05cb82fdc6d6222df21ce5817677720b97047682d24b71a36b120c2820a2af3b6f1d05fb82e5ce93a) (ReplayFast.packedGroup 6 0xc53198882e8c2f461fc307a19e52c103a0c1d050e838741abe0ebf0ffb8c1fcce666193063f825fc1b5a0875069696f34180e0cb5072d9940c13f6370123995e52ee2961f9f17b582894a4a5714b86298c1fcce6661931e48832fca4a60c6504bb837dc13ee6c93043a9bc8413f60e5b06838221c1d8e1fad25e682b4c19a56c4bb2c5827849095744b85a49212c19621fc9055b82edcb8160e56a425c3d24f6320cb3043982acc18e6089b040d90e2c12521fb7046b8c1dcfeda08652e3a8f2441ada3a19213a8ec4a87170cff183b9fdb43efe092f072f82194f7f9658ba4c587edc1e7e0dbf2ee9822ba93171fdf045b8397c125e08652be183afc9ee56e8b85a4832dc1d6e0a3f077f82ffc139217c91720823ac15660cb307059ec64736220812be1834ba9917177f2a455d22e2eda7f6caa45c20041692520b07408260416220a2705938369c3f4e1f67057383b9c13ce0e01078082f249b9a08f3067982bcc1de609f30559826cc17661fb306398262c16560b6b06f583a2c1a560b8b055583bac13364e0b06339d82c19da08a7043295f0cc2ca4ab0a705cc1dc5481760b9b188cc4447022d6f063382894114a0b2504929c48aa4170cff07279082e1cbe0f3726055702e3eae1fa527b95302ef3e617df3ff98219418ca680b35f9839dad0170b492dc6820a41a16092f05d994ed2ffe70b67057f8257c129e1fdf0fbf9afcc116e08ff27b9824bad7e70b4939729864c1bd60beb0bf582acc13660bb30479823ac2ed60d0b34d0822c2f3e70b49046485f7c16ce0aff04a787f7c12be76f306b690ff419da7332bb79d1bcc144a09132a7951bce116e1f7f047f98bcca8060cbf3fb2824bac5e71f752679834e488ca74f32129533ce8bfa092eba79c240ccd6154f38bef823fc129e08b70fef82d9c15fe1f7f04af944cceee652730497821949ee745fd2a015ddce6c9e54b304aa9f1cc2eda080105a48214c6c9e54b329d98255411e60cf3057983bcc13e609e50559826cc17661fb306398294c9366098b0bc58352c1bd60d1b05cd82fcc14160eeb04cd85d7410d2099d255982e2414020970a939c214ce5ca1fd329b25f1ce10a60a530be982f94ff660af30779827cc17661fb30639835ac1dd6099b046e9b6cc2f457fb385a483cc47a9e4db30534909842eba5e03077587ecc1d364729374e8368aa7670b4907988f53c14d258b324d95b6ce84c208eca6d9c2d2410a60f31053485d741dd61fb3074d8eaba93670b490bd4829a42eba0ceb057583bac13660bb30fd982fcc14160ef305c4822c4bda20970a559c214ce5ca17d33e5a91ca41b461fb904f18348c83fa3a2eaa59c2d2418d20e6913039c742b1670b491b2785d7412aa0ceb077582b9413661fb305b983bccceea7d8d045859cce1a727192a399c36b4f0457b33871b8277caa656b3386428305cc6657333871b954caa66745b53fb658cce112e0a97061385f9c3f2e0857052b944caaa6709bf05df924ca8a670caf07978235c165e4132a499c3afca265713386c19fdb2a26750330bef904cedc667f6d06c1824badc6757cd2719da8cc197e5253051285e9418ca0da524e95a8ce3f42092f3c328cc44b6c6090306f585faca4020ab305d987f2c11d60d0b046e8c1fc8f6a47b105129d552a06757d33019c2194efa609432ee98e69c19da2958bbe9c5f7ca80557d3868283c14190a0c5504329b74cbba60c97074b90cb48b6a692d0ff35774e3eea57c2b6e9c7e84192e59d321969939412063fbf31705674e197e616535be5274ee1a617f7073b82ddc75f617770fbb8395c19ee0e2704429234c3fce34ef38c99864c3eba08dd346983c0c66220deb0bf59194c15660bb317b7835cc11e60d0b35c49b832d1a777a32d065234e135a1fe6b869c2d2410a67b5321a982fb42fda1767065b820fc1bfe0d2f04429bf0af6a709a705eb82e7c11be1fcf04429b08c5ed54353867f8359cd806080105cb826b4e2a60837058082a04185e66cd077099792e2a7080105a496d5412020cc90fab910b496c6785304059208c8799465386f585fac15660bb3062587e2ce39952538bbf824bc84a70885067f900c481c60e4f3dda9704cf4260f372fc95e14e1cae0ee13b588302c141609b305d982dcc15e66b8cafc9c359c2fbe0b4926c99d6d4a76a714d055982ecc1e0608eb068583c6cc62a082905cb9864ce326695ca6c9c2e5c60fe619338c99098c12ee0df704fb9b24cfd257193b1019580c66216193915e9b134b3997e93856e8314c1b5a08753c11827ec17f60e5b046d8341c110e0b8707638331c3f5a29212d2c92f34fd096c9386298240c188617831b8091194c4060b870bc387e1c108e39b104fb8396c1ab6175b046d832cc10e66c4d04fd85f1c140e0c8706e383c1c15660c7306fb87eb45d3e2921044d8206c1b5a0875065a9bbf4174617a32e3a92f343f860f4306bb8334c150a0d31060a8fe44129a0d4d05198238c535d7a1384d382f5c173e2f6b0fe582acc1bd633113b0183c5ab82708a5049282c94e44671233f119a04c3eee60e307775a04e93c609031b80911942f0e0d5b0bbd9e78ca3c662031cd8835b419660873362682acc18e640c5044d8206c2eee09f706fb971d41b5a0d77044a8384c10ea474539a65e78e1a2e1fe72b0682c5a93c75ae305cb9478e83c662033d465078e66220f39115e837ac17d652010559826ccd6ca176b3ee656b8e1ada54cd05bb82e5cf9c6331111d89938af9c7446531018e6c413ee6c4d382a837dac9c7331106f58206c15660c730479821cc74be7720b071c27b4c54540e387279748c94c60ae935b18269c17ae0b9f17b589c44eb695b63bf669c532d6c70f372eb152d8e10160a0b055982ecc1bd60a9b10285758e1ace0b490bef8b14486467da33ada94ed4e29a0ab305d98cc441ae61fcb0fc58206cc62a0c730414821cc97460be504aa96d34162a087938115298e1cbe7c63067b827b484c73c1f2a665f18e86465b233ed19118c1cae26ff31519aa8a88c767a3183f9c18c1c4e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8ff05cb83214135a4c8b24358393c1ace17df3ae5521ae2ece0d4f041f9ba2ac0d70f092dd5822142fbe714d19888206c18e6087319d89082c172d5babbf5585f7c12be46ab06b6824bc10ca59ab06429082c3f42094f0fef82bfc11fe0b672f65566ae129e08ff20d582a5cf4320943074b506ae116e5eaabf55c257c92555eab847f82a5c1d2e0a5706138305cbba546ab84a78359c16925b2b069c822143fbe4f2b2855837241cae08a522168202c14160ab305d982dac1bd60aeb054d8cc44ad9950ab847f96d8c124e0c0f04ab87fdc9c654f2b847f8219c106e0c37061f82cfca2655b2b847f9b4ac1baa0867041b830dc187e0b3f2819830bada5757cb0fef82d9cd2561f7f047f822dc15fe6032b495c7d5c8a65492b8fba948acf0564a2b2315960ac1cee0c2f050787d5c114e1fcf2999518ae2fd20b2706c785e3cb8554a2b8bef8393ce265522b86a7820fcf4c2748b0bfb570aefeda43fd05818320c18aa6b3330008395af057176d05fb560ae1cbe502b0bb68249c8f95502b8bef820049f960e8104138321487f94fcb872790ff4af970c8505f39acca8f9708ff0bb68389c181e0af7063b833dc3eee09570ffb87f9c10ca0c852a015d72e3fbe5ecb065882adc9396658b04f09d12a93970d390770837841cae0a3706329494abd976c4b069c83b841bc239b10659821cc15660c730fe58226c103658cb0feb87edc1c6e0957183f99cccc3260c651b6f8ec4c6bbe0d36ac65c33fc1e92) (ReplayFast.packedGroup 3 0x71eba0f5915ac2f6e60eaa0f5c7f9c17ce606aaf75c32c4144e1fd7075b981ac12ad66eb845b8319415fe42e5072792dac2fbe4ceb0bcb83ba4135a4c8b0fd0921aa99d740312c758209c1dd24c8b0fd0971aab1d760eb078b943acead60a16a875c34e481d560eb87749b5aa81d77bb53db5979acdcd61fa106b69322c8f6a0be728325edae11fe09ed35c2985aa96d70ded0fb3830fc3f2e42e50774826b4dad7420b0fd0909aaead708ff072f93dcacad70ead2495515ae11fe09ad0fef9082cc0d61fa1060797b2ac2d708ff0fba9774ca4a55e6b8442999aadcd74a2b05338319c146e7b32b335c359c1e6e095f34e6989ac14ce0bbf213583a5ac4d73e6f3fb2509ae11fe75cb2105571ae12be)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x83705cf820fcc0d60cf6adf5c5e5c1e2e082720f55cfaebdd65deb2cf585e5c90d64c8aaef5c23fc13ce082707138319c99165dd307708229ab3d771eb066f909ac1e2d) (ReplayFast.packedGroup 0 0x95f04a782d9c3fbe0cff337590b9480627bb532b58393cb7d64c8b0fd09cfac2f4e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 97, 106, 113, 125, 128, 144, 193, 212, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| pos 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 144 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h97, h106, h113, h125, h128, h144, h193, h212, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b72 b96 b106 b107 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1ffc0ffd03fe86ff02ff61f5c0f5d03ae80ff00d770eae06ae8157432b83bfb04ae0f2e839706977837f0297404ba1c5c045d8617017f410b800bb87e703e740f3a1b9c0b9d80e7067f413f83b3be0d9c059d0cce8267006761e9c0e9d034e86a702a77014e0e4e832740938313b044e00fe87bf0027787c703c74363a0b1c031d8747034740a38323b8047038740c3a1a1c0a1d8087070741df8183bf000e0ff681fb437d83bdb06f6037e817b43dd81ddb81bb06bb415da0cec04ed863b06bf411d83edbc36d816da036d0eb606b6c32d812da1e6c0afdc1cd834da026d0e360636c08d830da086c1fadf07d605d680bf407583b5b06d602d6866b026b700d60f5683ab40d58355b05560156872b032b7812b062b439fa0cfc00ad87cb01cb43658165b80cb074b41a5a052c192d824b004b43c581c5bf818b068b4145a022c1c2d830b010b4305a082c002dc3f981f9a07cd0de605e6c07983b9a04fc0dcde05cc19cd04e6807307b360ecc06cd0d660566e02cc1ccd066681330633608cc00cd0fa607a6f81d3063f411fa1b4c0b4d80d3075340a98129b8053079341c9a064c1a4d8293009343898189bc0898309a084d00260fc6c1f180f1a1b8c0b8dc3b180b1a198d04c600c6c3d181d1a068c1a8df82a300a34391a0c8c048d803f076f41b7a05bc19bdc1378037a06bd0d5e055ec0578397a04bc18bde08bc00bd0f9e83cf01cf61b3c0b3d0fbe07bee188c088d004687c303c36070c0b0d01860e86f834301434321a1e0c0e0d8183068341418041b870303034081a080c000d83fd01fd437e817ebc07e83bea0df502fa0cfac13e803ea1ef40ef5c0de835ea0af5017a019ec3a7819ea0f74077dfe19741b7d00ba82df079d60e740675053a809d071d70fda05da80ed43b681b6b02da0cda826d006d783ad01ad4356a0ab402b5872d032d40e68366b80cd074d4326a09340135838d018d41468046be1c340c35021a860d020d607d403d50cea04eae01d40ed5036a86b502b5604d408d5006a0faaf01be03aa86d5406a83aab06aa0caa8255005570f2a072a8195434a814ab012a0e2a831501157e18540855002a87e503e5607940b9501ca87650365702ca049e866541328032b0f4a074a81a506a5782a500a54392a0c94049586250225401283e2b83c501c54362a0b1403158745034540a28322be01140e15030a86850285602141c15060a0c0ae081400150ff283f901f961be40be501f20ef2f06f202f28679413c803cb0f72077281b906b970ebe057280b9439c809cb0c720472803907d97f06be07b281d9436c816cb01b20eb2835940ac832cb8259005943cca0e64066586990299404c838cbc18c808ca186504320032c3f481f4a07a41ba5c1748074a1da506d202d2c33480afa09a401a5f0f52075281a943548154b01520e528329062970452005287c941e480e4b01920cbe83490149786490249412fa1a240a258089070941848084b860902094004a0fc419c5827107b141d880d8bf0d62056287d141e8802fb03a20da282d1406883a8b8351079f41cfa067c1a458291071141888088bc1f080f0a1b8505c201c2c3b081b0a05841985c3d081d0a06850d420542c0508390a0c841885f00420f8283c140e08360b0582018287410341702820c82808f412083c0b07020d02828100817870103014080a0804000587fe03fe40ff034fb80fe017e403f21ef80ef9870f01be435f015f3fe02f81cf9067c813e063e600f807790dbc829f02de701bc0ebc835e40af032f304bc00bc879e039e7819e029e404f21fb80fb986ee02ee407703b73836e016e43372027c01b987ae03ae40d703573e02b804b9005c871f03ce61b381d39029c864e024e7009c0f1c838e40c703473051c011c831f070e7810e020e400721bd80bd980f6010f43bb01bb3817607b641db206d81ad981360636411b001b3f03ac05ac80d643ab01ab302ac00ac839640cb018b3820f0116430b20858005987e603e640f303733c173007320d9902cc0cccc133008fa1e980e99c0d3035320a99014c0e4cc1930093218980899f004c0f8c83c64363016330e8c068c8146004670f0c070c8686414303fbb010c0e0c83060106786060206400321fe80fe981fa06fa417d007d3861f03f7433d207dc09e9807a07ba41dd00dd3f86ba00ba439d204e818e9803a07da41ed207681b69c16d006d21d6906b402b4c02d03cd206680a69e02681c690634811a061a61fa80fa903d40dd4e0ba803a90ed4836a006a61ea80ea903540554f80aa072a4095208a800a987ca03ca40e50365382ca00ca43a520d280529864a024a41c501453c045018521829041403e4c07903b920dc805c9c3390139201c90f640764c0d90359202c81cc9f83320132431921f48074986d2021f406921d480d49c0a903292094900a40f24c1c900c921a480a49e02481849002487e203e2607881b8905c401c4e007c0d890f448722032260488188904440044f82c200c243a120d08050986420242402103c1383820182434120a08020987020302408103f7bc0fe037e20bf101f80ef8c1be00be219f01ef1c1de00de21af105780178c19e009e218f008f1fe00f01f7107de81dc06dc60b7003710eb8835c065c704b800b8879c41ce00ce30d380538809c071c7861c01ef400e20bb003b1876c036c40b603363826c006c43d620eb006b186ac02ac405603963e0cb004b10c58822c07cc61b300b3101980e98e0d3005310c98824c004c61e300e3103180d18f05180118870c4186030630418001887f403f4703e80de882f4407a03ba306e802e8867402747e01d01ed1076881b400b4604d008d1006887d403d4703a80da882d4406a03aa306a802a88254005478794039440ca21a500a5183e401e443720377b82e400e443b2206dc059186640264403201d23e06901a91054880a4072460490189104480048e1f100f11038886c400c461d10191104880708f03080d08828440420382306080208800407f870df001f0877841bc00bc30cf004f0807803b87f0370057080b8439c019c302700c708238401c03ec383d801d8436c203601d61835801584177802c3c3cc01cc206610d300530c077804c21c600c61c05b808c21cdd0c300430c00c03f4207a01ba1f05d001d0876841b400b430cd004d0806803a8703500d5080a84194009430c500450802807c8781c806c84164203201d21834801484324002438788038840c421a201c2183080108430403f83f07e003e086f04178007830ee006e0817041d800d8386b002b0405821cc00cc181300630411800183c3e801e82074105a001a0c3a800a8201401e41c1c800c821a4105200120c3880188204401841f04200fc083e040f00170306c002c086600260700c00f4083a040d00350305400140872001207822000c043a020d00050186400240402003c03838001804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171b054d821ec19360dcd17d4c21d4188137a986008216c18b6171b044d82c6c18f60c411ad4c21d413a20dcc9cd4c300471823e210620486a62f921f6b04758354c2ea60a730bb98a2a42e52175105344b2a63e0a1fd50582492a62eb20af89c54c347416b928a98be482fa42fd217289f94c29cc5e530d530fb589ca618860d229d94c33ac11a60df29994c5d743f160a4b15148354c19a61f9904d582bac13ba1f4304914b8a6162a0b99151483b527453096904d44a8a63f160c4b06a98234c13560df319e4831e270530be31414c872419d5302986a987e2a405339d10fc54ff2612ba0c9d0b944df261aa60ecb041582e342e5933c98bae87ff453113dc98ba985f2a5b930c2105c04d7262e520c3105c04e72667e209aa94e4c7cac47e20aaa90e4c234c10353ec985758bb2619a60aaa9b64c234c195526c9863c8388412f12ac984ca85c1265930bc5057c48b261aa60d0b0fc24b3262e360eba9a64c254c15a60d53076987dac3f563a909fa4c300465021fc89ba4c254c1701274986e482e8412b6171b0bcd48d2618021f5d1160833c42e360a5b047d82a6c107a0b5b06dd826f41b920da104464a9264ba217ea9924c20042eba0c39041c82774170238498fd583b4c15a53049840085d741702095305698354c1da60dd30f7987eac2dc209dd0fcc825e24b130b090b848f20253130a0304ee4c6263f920dc905e4836241a1209a89344c256c1b913a8993d8827ca55130b8904d44ca261aa61f6a9144c3a2c13160d530ba987dac1b563a909444c21243fda0dc89044c2db47e1317d105784bc261ada37098438833c24e130dbd041e4ec2614c21f6105c04cc2662120c790f79837cc1aa608d304d5833ac75213109840088824752209ab0fd58354c1da61ef305698c022441308010fb5833ac1aa608d304a9837cc60130b8106a0839e27fe31f5d0be1820f4110608fb0b8d827ea67e30d530f9548fc61aa60cd304d582bac752125f185c48372273e30d9b04cd4a7c619b208d910f8c20f41b720c409778c292c1a460cd305754ebc62eba1fe905f683b543f160c4b05258354c11a60cd304d58206c15d609dd06f189dc618fa09229db8c310415a209a899b8c21f41b09237187308238417012d7185758d5c61daa0cd305254e5c6135217b11c284c5c61cb20c2490b8c920415f53e718fae820f472623a709338c5c6c10b53a718fe487d74107a31b1067d82bec1b62089b054d82dc416760cdb06e88381440a137b18fb58348a4f63175307054eec63f92085b062d85c6c11361f5b071d826a4132a090494d8c318c13b931b1860087d742eb21f59062089ac6107a3ab184cd8366c2df532b1860087f242f860b9d0bbc8276c1bb60bdb0b8d8226c15360b1b0bcd87d6c1a760b9b056d8296c16f622310620836c462613931842d85c6c11f5313185b8833c467a20dd10be8826a42eda0989065682e8244630c010fe485f0c173a0ed1190882dc415e217c1043885ec42eda09a905668265412d133d18fe482dc4128a0dd1062a826a24ba309dd1ce8c354c135529d185f1828943fd6175305454bb4612a60d5306e949b462ff21ff905218234265a3379113a848b4618021fc9047d82bec2df6171b054d8366c10b6095b066d8266c42a12751860087f2413b60bdb0bed85c6c15360e9b058d87d6c14b6175b10a8c31041b920bc904e0891424ca309db067c4e9462e3609da9528c7fe41a462251870585d4c11d52c518691834f417c5245186848e04270a31fc90fad834ec40a309a9062a831125f23171b069d4de4613b63e411dc8c5c6c3eb52b918fe4832e41b620cf905b88f4441ba208fb057d85c6c1536095b066d8da461b92269184c4826a2752339110bae4aa462e8609dc9948c300410b60a5b1c4085c6c15360b1b047d82d6c17b63d1106e482f2419f20bc104d083102662309db0bbc48c461b72083c9e88c7d743e061703041e4944612da3e809c88c248c1a4617430bc1827727c230cb9067c4b84610b636118b8d82c6a4c23175d05fe8200c13b932118fe483b443f820b71068485ec41351381184d487ba416e130118be485f8c183a0a1d04ae4df862f92175d0bf18248c1a463ee1059e82774168617430bda8253412ba0a1d074e4fb862eba0c0d053e89b86170609dc9d70c20042eba0b110b888b8043e8a232113d082e0412a60b530fa982b4c1aa61753046983b4c11e61ef3046587dac2de61f4b04b987eac76423f2106368340c12460d23143082374167a173d18a0825e414f20c650bba8330c3e7128618bae827741cfa0a79073c825941ab127a1840085d7416221711170088c84170209530fa982b4c1aa608d307698252c11961f6b04b987eac76420c6d06818248c1a4635410fc18fc8413ba0a7d0bda8c5027e4317c90bf18384c122617289d90c5f24167e0b1f0b9448c861002175d059a85cd4143e0e5f1a008c5041aa608ca9f10c300448420bc905ad85d6c15360e9b052d82eec15e20dc104c649086180209c10be08c08615e22ac104c64ff063f920af1067882f44136209a895e0c30047d820dc905ad85d6c15360e9b052d82eec19e20ea107464fb0618020aa106d089b0619e20e8d1560c296c65830a9b06dd48b061802085b04ad833c415420dc89c60c2c6c1936171b054d8216c12b60cdb13a0c372417921fc90578833c41cd21ee904d44d50610da0a4306914e50616da1fb504c64c50618da0d0306064f90618021fc905ed85f6c15360e9b052d85d6c1b920bc905508262416e20e6904d44c1062f120eb906e485de42eb60e9b0bed4ee0613a2170905e487d7412b60d5b0b8d8226c11f60b9b041e831d43f813e81860087f2419e20af105d887ec4650309d105e88f206188209a9064d8920615360cda9c40c7d7410b60a5b0b8d82a6c11f60bdb057c85de415fa1f03041e48c063eba1fe306418260c1a0a172e9c80c30043f920b910bc882dc4120d2e01840085f24149e094f066782e042e521f531600c234c12e53401840085f2412a60a7305c082b7c2e51) (ReplayFast.packedGroup 6 0xd3305b987cac14d61f6b0615825cc13960ad3071182e34147a0a93074982c0c12ba0b5d0fde832742e5a1729146ac28c479723944906ac7d74107a30a51b4a823ea4eab2b451c024ed56180617fd04ee4cd5611360c7a91aac2a4c1c453d5599e48e12470b1355590ca825c24aab33c904674e5562eba0d551454829cc1ce60d7306a985d4c19a61f6b05858302c534a16f919b84d156152a0a68922ac357416ba0c9d1f1c4c15616b625f0902ac296c412a22a5054d836e441313b958fae87d6c19b635650b8d82a6c13b60afb057c833e43eb2231090cacf2e41ae13e958fad8d5946d2b171b065c89942752b0cc3049187dac1aa617f3068585d2c1d96082b0b7c82e345fc920958fae8216c14b6171b054d823ec17b625e5041e48c562eba2725071182d342e86093d04ee4a4562ea6091a988ac34cc17961f2b07388354441f217430fe18ebe2642b1f6b05758354c19a60aab153c49056152a0d929c0ac20042eba0a69046687cf445092fe584008cf942eb927e586ae8327455c92be5847682bb267cb0cc305c285cb416fa08a105ba497963eb20af89cf2c258c3dc529e584d582eac1aa608d30f95825cc16ba171d1d904ab963ed622651172c354c7c713ce5930882f8c11aa2b389272c7f242fa20dd106df87c7c13513f65863f8227c1d7e093f1db2c9da441112b6585b682bc266cb0e3f0b9f85c7c5acb276912884d59618021f5b066d85c6c153609db064d8b7125ccb175d05c18e4941a453a65868e8899254cb28a906ae4c9962f0637a49132c7dac15d60d530669829cc155628a905ae4c1961a3a084305ae8fb24184537a586018348a4f4b0ad514548e694124533a58bd6821b43ee20cf10be887c7c4ed139a59944829ca534b175d056a8a2a41c46092304b9828f411a60bab04ee4ca961ba209a89152c300410b60a5b0b8d82a6c16360bdb16e24c2963eba31b1041e82be474a208fa9392c7cac3ed6095d04168388a464b175d071185d0c1a3a09dd1c92c38f41b2529258bae87cac11560d530ba9826ac2f9609dd0bc187d32644b0e0506224889615f20cf9055c8c6c2684b26110401826ac1aa6094b05e582ed416992fc584af87c441acd27c58f7387c44157d2bc5930882fb4478b09ab19f882d725b8b24a906204d71618820ad9041e4e7161d4e1f11042b4c716158a09c50be74fb16558a0cb7058882d9a4d8b0de50572834da558b08910f888269a458b0aab066982bac66f134c5846082ed2498b175d0bfe8300c13ba09ab06a987cac3ed633790fe18c112568b080105188f2e41702176106b84d5162e0a09d507224e51610020d71053482524128209e09722c2574193a082d0fa682f2c2f961fcb06a985d4c19a60a7307358346c42f130458bae8300c13ba09ab06a982f2c1a3a0b5d05fa88e1612ba082d05a64b6162f920a73068e82574193a082d0b9482d3410d21fcb06c98334c1a352a8585f0828041bc12285856082ed2790b08010be485d743e5608ab065582aac1aa6175304698334c12a60a730765820ac1356091b04b587ccc15d60b8d1308825c474f20e410ba187f0c17020b030490838f4165a0c9d0b948f8e410d20d929c02c20042eba17fd06018277413561fab06a983b4c1a660ad30738825c41c8235f9863082e024bf3175d0ba187f0c13ba093d068e823325df317291b7cc32744df30d1d04ae4ebe62f92175d064e820b42e520973046982eac13ba093d068e82d3241f317c911bc832742e520a731dbcc354c3ed6337984218388a46f3095d06a6839341c461f2d1cbcca0e43ed529798634821a44cf121798be485ca47c720a95133cc9ae416b93a79985c85d7254f308010be485d7412a60a730765820ac67320b8105c68ace412420b2d0475833ac2e5a0c9d0ba98234c2e863e390b948246c125609dd05ae82a5417060d9304d185fb24d73175d0fe18364c11c60e3d05814f2e6100217c90518824c4523138b9849685c7412b930b98b968388c3f7a0a3d04ee4dce611660ed30b758ace62eba0923069185d0c4dc12d398fe4838641cd20bc89c9cc5f2416ba1fa90664484e61c8a086e9f1cc5f2414e636398b8e85ca24c73088d04c6839d41bfa09231be487daa587317c3075d827ec4b313839936c835c250730d5304154c0e63f920c41058d8326c2e360a9b04ad8336c67b32a8906e448f662f8a09a49eecc30043f920ebb05dd85c6c1d360b1b0fad85d6c6d220c409b6ccbca412a526d98610839c275b3080104a982e044e520c21162c4b3661802087504e08e366131a0bc9186cc2eec1d36175a9faccbca475d12f59875d8dd666c220c4093acc5f8c17da2b59854982d7266b31f2b05558354c19a609ab05758e66272b30c01075d836ec2e360a9b058d87d6c14b63fc106204a96676120800992cc5ca444b32c0105d54f1663e8626e0962cc39c468b316eb0769822ca70b30801043082d841701205986e68263418f6089b04dd49e664d220c409dccc21ec7722276899ccc20041ac21fa105c04b66618320e1904d4496661106098c9cccc98444e512999860082c6c2ef61f7b0620823b43f1216f505764aa661c76089b06ed48a661d1a309906d64b2662e360e7a9a4cc7cac1aa609ab19e48846261332cc9073d4826617b60cf89f8ccaf0473512f1985558dc6619a60aeb13944ec6616120bc8958cc7ba41b913319846487da41ab93d19860082be419f208d9075c8310252331729062882e024233175d065582aac11a60cd306f982bac503132198bae85ccc116608d30769837cc2dd62819873c825e41a460923073e8dfa62e7a09dc93f4c294417013be984598fba257d308010be4826ac17561fab06a98234c1da60d3304b982b4c7dd3097106b88294412a235c89d74c20042eba095304d589ca419d608d306f9825e41cf217990fcc82e045ed30a3904ee4dda619ea0dac93b4cf9a43f913b698fe48d9a417620cf506d6839ec12f6171b044d8216c11b63e811f34c2864123209a89b34c30043f9237a91f408286412323f4904d487d6c19b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175d14918c88c5bfa084b052585d4c19a617cb05758388c7cfa1743049e8ee325247175d066e85b7457fa0b030be585d4c1cd53a238b8382244130d322386ab8229c7af93c238bae87cac11560cab055583aac1aa6175304698334c1da609b3053987dcc15e6170b0745827ac186617cb048d85f4c3e660aeb072589bf457fa0e2316fe8960c198608c30ba18280c127a0b4d046683634145a082d173282954152a1f15064a8950c10021f511286825c42e0209e092a1c20042f920a01048082ce42e5217c5192185ba24c8708910b8885e9a5487375904ad4c90e14c60aa505444f10e16aa34429621cf72411d5344391c185d4c2f960dab048d8aff43efe175d1c9285d7413ba25831c7e82d7247070e2b045582d7415c617ec92c1c5d743e560aab06a98334c13560aeb15814da0e79060b4d0be585d4c1156301111a64f20e1b1a3ccd045585d4c12360d929441c354c4e4930838bae82f2c2f960d530ba9826ac11d62b0384ee85d0c1c4523038691823ac19d60aeb0ba98234c19a617cb048d824ac10360a4b05558c04416ba26fd15fe8c00c16aa24029a01c2e9419c924038bf68338c1b252803856b8fc8260072dfd0bae85f8c2fda2efd0b9187c8c3dc52bfd840085d74166a1f3505a64b7f62f9217e30bf287f941da929fd8f7185fb263fb080105a6823043e992efd86ab899f26dfb0c07058949bf6100217c90548836443e9922fd8fae823ec3df6083d057a827f271fb174305fe8388c2fda0ceb0469824aa6efb175d12e88252c17961f6b05da8f9f27afb38a9133e8343c7999257d8be182e741d760d7b0fb683a327cfb238507114b9f6158a278c9b3ec2d643ef1267d986e8acf44e7a3c7d06878b4f278fb08010be485d7416aa0d0f11448d324453a3a910fb285d9412ca08eb067585d4c11a6177306a585f2c3dd6091b0665824ac10860d1d04ae8364c193a1729131682e04617a1fb9051c8228413ba1f3d18a085fb2617b175d0fd185fb4117a0961053c49cf641ba0a729d9ec8b447a212b3d86f98234c19d63d3d84218348a5a7b08010be485d74451234c9114e8ea443ed608eb06758354c2ea608d3053985dcc1a9617cb048d837cc12562add1cee827746df21729058e8210c152a0d93131682e0414720e79152c825842fd939dd8be485e0c5df2175d058e8a734152a222d045e8364a55bb09ed1c6e85e0c49ba0b1d04d18905249bb2ef90be44e3762eba2f5d04ee4c376135620dd86a98210c6f612f5d8be485d742e8609230fb5823ac19d60aeb06a985d4c11a60cd3053982e2c10560c6b06a585f2c12360df3040d8292c673a3309061c835f43fb21ee3177c85f242fc60829058e82574113a1f95064983b52673b08010be48280414720d7505da85df41cf21f630610822b410860d1d064e823341b2608690b9448a76100217c90bae8c8b410860d1d0691825743ed608eb067582bac193a0d530ba98234c19a609d3053982bcc2fe60d0b0b8582e2c105609ab0635827ac2ee60cf305458352c2f961eeb048d87ecc1b160ccb04958292c2e520a9506c9898b417023fad072a89db411ba174306ba887b43ec6177d071c824e43f2921ed9fb6824e42efa08a50b92883b43f4617ed1c76823343e9a17f506168328271db17c90ba882ea462e120ed9c1687e8a7edb0e630fca838e42ef9276d840085f242eba09dd0bd18268c3e7a17c5053182334470a0b4d0ba882ea43f9a0c2d0b7c891b4181a17ed05a4832242e420b850fca491b610020a21071082e14134a1f949fd6c20042eba0ed506718e2b413ba0a630bd187cf42f8a08cd11c282d342ea21fcd061685be42f0a3cad067285fb4181a0a21071082e92795b0d490532839241a720ca09c56c5d7411ba174306ba8d4b4565a177d0731821943f452b2d840083884181a1fa306b285fb26a5b08010fd182194104a0e63053485df4149a0b210b96498b616a208cd04da8e052645b08130bf1488b610020979063c83884485b0ce105c04e0b6100217c9064e85e742e521f15060483b5443520a6905a882e041cb20d75049c830942e4a177c94e6c5f242eba0d1d04ae832742e520a9506c9822f42fda2a5904bc4f336100224c511a68cf24140609ab06a98252c179620f50fe1834744e4a23851a6287d32469b175d16c685d0c3f86384d04008984413560d5305e5834745c8a272511c2823046849324d860087f2417e217f104e48379a489b26110bf64e136771a093d071e8a3d41aa60bcb068e88e124f1b08b9067c4ee362eba09dd0581826ac1aa60a6a96c6c83d46b1b2611067f496361ca60b129cc6c203c3e220ba698c6c2714178a1fa69f46c5c6c2ef61f7b15f249a3615f22a9904824aa3614b62095054d82ae441312c8d93b48374416e1248d860087f241ba209a90fad8236c19b6171b044d82a6c13b60b3b064d8310419723225047c49436100217c90bae85d0c3f8639f50f95822ac15560d530ba98334c12a60a730fb9826ac2f96091b0f9982bac13ba25f9068e8394479720d51173282e0412e217291d7c82954144216e89cfac5d7465ea09dd049e838f451ea0d5305e587dac1a3a2314997ac26ac17560d530469825cc556a3115137c4a3d65b0a0d1d1722483d676f209aa9fbac357416ba3775864e8d8e24eeb261119e482f3a56eb0c010fae8e504131a0e8d041e821d43dea0c4094bac364c522a08ea90bac5f8c3ed62354973ac984417fa09ab05d58354c11a60dd3069982dcc3e561f6b04e582e34656a3fb4903ac2bd410793fb586d582eac3f561753046983b4c1856097305698d4d25b6b33c91eaa826ac17561fab06a98234c1da60d3304b982b4c6aa93ab59e42839c2556b37350be44cad62f9209ab05d58354c11a60833069987cac14d60e1b04b98ecd46e6b09311c5c85ca2766b08010be4825c41ce20e4114bc833426a6b08010be485f8c706a0e23054983a4c12ba0b5d15e2832742e5228d504b8839c42e5a0921072082782706b17c90bae85f8c13560dab05d587eac1aa61753046983b4c1ba6) (ReplayFast.packedGroup 6 0x17c904ae82ba42e52276305c0833043e820a689a1dc20041ae209710fa0887aa607717c906ae82d7415d20d571f1c49f6e16da171115edc2f2415e223db9a5182d6a7bb708010be487bc413e20b4904f34a76e180238c106788216c14b6171b054d87d6c16b632db86e48c6242f120c40966dc7e547b362b1a926dc2ba41d3938db840085d743ed60ceb06a98234c13560df304ee85c6412f1335b860087d74116a0cb5055a82d7c3ebe0bcd0736821ec59320dac972dc5c6c11361f5b056d8e8a254b708010bae85f8c13ba0b83052c832f4117a0d2305c082bac107208a106698c50414960ed504c9889947b3739e50bf64b66e2fc60c4b067583b5453370e9306914c66e2eba349918088c37413ba1783069187dac11d60ceb06a985d4c11a60ecb0be5837cc2f1a0979068e832f41699371b840082acc151638ea958dc5f247dd6231b8574835727a370c010fe4823ec15f616fb0b8d82a6c1b36095b066d8266c4c370bc906e482e243f12241b04d44f06e2e720984960dc30044b121fc8920dc34241881381b8539839cc1aa617530f9582cac1d3a0d5c93f5c7f2410b60a5b0b8d82a6c3eb60b5b1d8c826a24bd7080106b8825c4146227e890f5c2c8417013eeb8f95832ac15560d5304698334c1ad60df30575839e412460e8505614e3ae144a0e2506608382241d708010be48884c12e20ce906188257417021f2b06a98254a5ad717c905258392c19a60ed30f9983aac12e22e6b8674825726cd709611216499ae10020ec106ac4a9ae1aa60d2b074e489ae2ea60b2b074e4b1ae1a661f6b04b8824b41245286b8400835041cb1206b85128389419820e589bd5c20041cf20d41063c4aeae10020b8106ac8e6aa7b570ed518148254a6b57172105c0496ae17420c409cd5c9b24100129ab918582fa42fd208190faa88cac1a461f6b06a9829cc59560d2714014b2ae100228ab064082a045d9528ab979582f9c2dee170f14544bcae10022ecb04cb8287c160208811a0048cae193e08010bae8af2c1b021719044c8221c17ce170f068082b7451520a7306a9820cc1416094b05e587cac3ed61ff9071187d441a3a1f4d0466820b414ba0bf505da4af2e100221cb0fa38265c160208811a008354c17960d1d15fe4872e3efe2eca9f65c354c14e52ecb864f89b2a6d9709b505c049b2e2f9217e316c5821743f3a2f8b070e8209c2eae3d4b0691827fc4c2209ed0401826ac61060d5318fe82d3412960bb49ea5c5d743ed608eb06a985d4c2fe6082b04d5830cc1c1617cb18fe87d34169a34010fa88812c3df21ff9065e827742e860d7518894812e198617310f964be2e7b160d23047585d4c2f9626fd164548e2e3f120c409ec5cda2c59152d8b974585f242eba17e3060e828741c3a2573052e4ba2e2f8e2c8a9b45c5d744dfa1fcb18418334c1c7a0d1b06c94b22e1aae348b8be485ca414e60973139e8354c11a61f6b070d82eac46493b0b9daa85d7256170a110bf08310246173d130fbf8355c4a15350b9b6487eca4a1708010be485d7461e60c290514838a4163a2ef306c0834043e020add1ebe822ac19560aab0ba98234c19a60d4b0be585f4c3f660aeb06918363c17da08e504818380c176a08cd05d4835443dc20cc890f9c38443fc20c409779cddcc2eba3d7d15b18960c5392093d071e8280c152a36829279c30041222081106204c3ce6c662773050f82b7c6ee73e93148949dce2f92175d0bf18b9cc183a0e1d0b878c0444ae729c904558960c2ea6093d0be582d325ce70d0f13394d9ce14ca33929339c327c2f92175d16998ad8c7afa1f2b04558960c53920d530ba982374187a093d071e837f410060a03068e829cc3ee617cb1b4188b142e520b4d052a832541a860cc312868ebe4145a16e9044482e3c2fae0ca7051f82ffc3ffe0c1f05e782afc115e0a6f13e28c63411722e7d106a82d8c74a222fc9699c20042f920a9106c88a44c2eba2583046e8347452493633840087e9458660c8105408229c5c2634d29619c8b4c79a62c9306a9826ac77a62bd30b7b87bbc65260ae505274ef4e2e1e255295e9cf5f411560aab0ba98334c12360aeb0691834745da60cf705728a58a5da7258313088b9943e2a27750f7285bba45a724d31e69c30fc7d2634d385f68e2a249a72c9306a98254c14e61f73057985c2c1d1609ab19c98ea4c4aa62e53062f8b7f44c222ef092a9c5f242fc60c1d04ff8c044578a29c89729c5f242e520c9d05ca822242dd21f3105988e14c1aba0bed17314e14e2eba0eab12c183b4c11ba0e4b059c83b54194a1f150be24ce4e100217c90bae87c64193216f70b8785ca4172a088906524fa4e11561753068e85f2c57f93a93952c8f24c65272dfd19e48bbc2792734991c494b24e3f161f2b16fe8e24e60223d7c9449c30043eba0ac5057c833e415720cb91ae24ec4e3eb609a89589c30041a220c1106204f44e1a3a20129689c240c3eca0d23141487b8a522717c713094c44e1c46397906964f84e5b321fc89709c960c100629c89309c237c1aae3d7c9509c5bc4172e3d7c9109c39441ae13c13843282c541da9341384f68380c1a4628290b714c04e194a1f169009ce58c77c60d8f061f8229c7bc53be384f68380c16ba3ec906914f78e3efe0c9f06ab8eb8a4bc708010fb585bac1aa60ed304a9822cc17020a3104b84eb8e59c60aeb066982aac60222b629671c93141a4534e38f998bb2412b938e38be487dac15d60d530669829cc15563fc893b1c20e42fb21f9495b1cf58c4b063d7c91b1cb10c3e993d6386018b58e53923d7c9ab1ccb444ac73e1111124e58e1a1e216294b1c363c12060a7690b1c8c0c788636629731c317c644536638fbf8e98a4cc72a4305e44e98e5d460bfd04818200c7f4625830bae8c20c13ba377d04d58a20c63f93fa3840085d74166a1f4704cb8287c15be2bfd05e585f2c1aa617530455823ac16ba0e2304718a3d25d473c23180882d74414624a315fe85f2c2ea60e2b0bf64d28e15360a5a9251ccf2413560d53051585fb24147))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x174105a487ecc11a60c4b065583b541326095c9767ce79c1ab936cf9b478cb3c1d8e0e0304534cb3e661e24cf069f4f33e1cba0993076a4d33e55ee0e5c9267c31b41c060c030bfe837b4421e0bd7062f8237c769f3b0b04d5836ac17563b5706a985d4c11a60cb305d98252c11961f2b06d987d2c12e60b5d040085f246f1e0829058e87ea472721749053283a2414021f210bda820326f1f08010be485ca43ed20c9d046485d241aca0909050082b042eea080c98c7cba3c169e0e0305e74ba3e751e368f845f8380c2ffd3a8f96478fb141c060c771e47c2c443dcd2c8f840085f2414da370f064082a0415220ec711d38ec2a6e1f2b0f0fcb8380c17ad2b0f92878cc3e3fee0e0306c74f43e2f920ba90434824924a1f210f1d0782c7c1c060c5e9087c2b7c167e30111ce48ec2a4c1f17fd13bb4e83e7eee0e5f117b82afc4c22080305fe82b8c13560dab05d587eac1aa61753046983b4c1a661f8b0f9582cac16d609730569825c41ae23cb913d385f242fc629a70b8e821a412ba2af7876a8214c1d3922f79a7b82afc59ef29e513084d3de2f920abf1308826ac76ae0d5312f34fdde1c0617fd061f89dde2f9217e31c028ec2c13560dab05d587eac1aa61753046983b4c1a661f2b0fb582cac16d609730569835c44eaa30770674838c412ba22fb1cfd8388a60ef17c9103bc5f8c2e520c691bdbc25744f6f0813074e4eede17d217e90ff4820646c6e2b3718db87edc139e0b1105734c6de2f922ab705278333c130e0c17192c8f8da556f2cb7125b8279c16220aa6965bc5c1c16220e06925bcf4dc175608d304b989cdc16221f6705338a2a24e6f0b3706db8a2a2566f0a770feb82c441b4d3d3784008f8dc7d8a3b0b0580822043e6e3ae104b34f8de169e094f1d854d8de14061ffd0681822fc1d8e1ff70fcb8a69a586f21f306004d0de10e23efa921bc3a5416b20b24941bc27b4606f398705ae480de119239390fb485ca26faf0c7305f183b4c14352bd795858300267af0e6d11ebc7dd41d193dd78fda881d25baf0de505e74d75e18021fc905c887e441b0e0a470bc38271416b20e9513464eb5e2e7e089105674cb5e142e0891042b4f35e1b920bc905c487e24583538d7860087f241b920bc90b8482c244f3137579f628990c169d3b5784d582eac1aa608d30f95825cc54c93557840085d742e320899068089b4242af0c4306c94f95e112a09510bfc4d95e12b6175b0b8d83a6c163617db1e8c4f15e40aa2088962bc216c14b6171b054d82c6c11f60bdb14494fe5e772a205513b48fa024f2f29970b9b82edc186e09a7075b828dc156e3ec5102a89442532f264305e7825fc3dce0a6f0457837fc14be1fbf154689442452f08011c2c8a18414f224978fa0835c2712f175d0bf18348c12460a9305c187c4c16ba09dd0655831f411a620169e8bc210c74ca0d229a8bc5f242eba17e3067582bac44ca2ae504698334c1126081b055585b8c1aba0963067487d0c1afa1f849c0bc5f8c502f1f2b0fb58c41a402f081b0b714ff9e157e1fed063b4df9e2f9217e30fc9833a41d3933e7950385f8a47cf0e0d059e8348a5bcf0d53053985ca24bcf0d331cf3c33a412e129e793948c79e100217c90fb585bac1aa60ed304a9829cc77d132e78bae85f8c1a460923053e8283415260ccb1b6482d7241cf17611afc4fd9e100217c90fb585bac1aa60ed304a9829cc1166266696b3c37e41209356794fd8a89c7a793967867a82ec44d8131679560833c242cf236306914f99e10860d23162185d324ccf0d7117d3825c254cf1fc904c68c0841d760dbb06e885c6c15361f5b052d826a47f4f1fb106784be9e44260d511ae449e9e2f920ce907188d7ec12b923a786b88f69e13560d5306994d69e2e520993057483b52534f175d072f8ec847d4f225904ee4ba9e1a461f6b05758354c19a60a4b0f8a8368c1daa297505ca8f8e2714f1f5d199385c6c14760ebb044282634111a0dbd057a8ffc2664f1f5d0fdd823ec109a0dcd102c831ec14f6089b06cd826ec1276088d044282bd44e112a278fb5833ac1aa608d304a9837cc484f09791a1d839e2504f1fe306038281c4b193fc79ae38eb1a5f8f1f751be3c39b4111927c78b8d8dbf2778f17e314548ace410260a9312c38b66a6b8f175d0f7987dac1cf20e7d04914871e2eba28a913d2829cc1cfa26fa9d63c5f8c10260a1313238348c3ed608eb06758354c2ea608d304a9829cc15e6170b05c583b2c105609ab04f585dcc19e60df30665824ac103628a904bc839e454b60a55135d4991e2eba17e305c183a4c152609dd04d5836ac17561fab06a985d4c11a60ed305b987bcc3f16178b04b982b4c12f20e7914548d61e5c760ed492c3c8a1c12b939878be485f8c15260993069182bac55ca0cd3052582aac46360ed49143c936c2f913c879b3582002590f175d06f982d2c1996210711164c21e43922d9a9043c20042eba17e3059a85cd4143e1ff504658332c1aa608d30539832ac19d628a91883cad641a4521078b9e827741cfa0a7d1bd585ed43fe92a0785498348a640f0c010fae8216c18b6171b044d82c6c107608fb071d831041bf2083d0fe883b641c862ca899fdc7cac55f634989efdc36bc198a0a2e9afdc5f8c42ea39fb840982b0a53f70d331ce88c86243f739f106204fbee12da17d104784dbee14222230937dc354c3de60e78957dc354c12a63858917dc2a4c2fc53cfb846982eaa59f708c91a858357249f708010bae87dac11d60ceb05758354c2ea608d306698254c14e60af30b8582e2c1d96082b04d5827ac15661773067987ecc1be60ccb04958206c15560979073c8c0442e32322d0be3886ec7bb62e3b0fbf820042f92175d1f1c85c7415d2176906ae8aaec16920cc11cddc242417020c5917b4486ee1892303b0fbf8355c4d772e3b0bce8aaee100217c90bae85f8c75d23e390b8e8224c1a3a179505ca823a4171a1fc51b8d894ec11ba0cbd0f9c82284165a0c0d166d494ee2eba09dd133582df41afa0c0d14fe4b8ee1002) (ReplayFast.packedGroup 6 0xd2f2e909ec84a042081336608257419d20ae9064e8af3c5b3608d30fa9837cc1996092b05d582fac10360979073c8a96c16fa0a390fec830e417020ec1042c8c50416de0cb704e38215c2e3e0def04f288bfaf6433d7d18cd820046b8e0d5304a983b2c2f1a6cc13ee05748618021f5d21e0822d4196a0ac70bcb8347cf44235671ebe8359c3ebe69c13100837141ada08b704d7834642e22087118b382232f44317c905af94084116e482106b38a89c1ae22bcf04918348c10a208310674824c41a860d8304ae8247466b5482186e285c44663d5021840085f242eba6cc104ae87da415d274012a008b66c12f20e7905a48234c19821f53075982eac737543c1bc6091302fb83095d1e5f8210c11a6216706f9825e41cf21f41051c82e02d3836cc1040085f2412ba1f6905748c66ca802084316cd8d71c16920d2304698354c11d60df3076585d4c12f2178d0619833043ea22166b660c5f8c1526099311ef8b5c41a4544c1b80085d9af1831fc90ff183714c6026941050a824542e8e0e972ca085f341ada62010757821c49a820d3b059d85c6c1136085b0f8d893cc19e20d190b9b82fb414bd4d418722886bc1a860dd904918eca41cf159419e498227ad2831f5d0be19a20411fe57810be6835b4e4020d190b888c66c177a4a413e209ca041bba08832f405290618021fc905c885e443f227380be20c34643f921f5d0be6835b43eea319b26c082ef413520dd105788216c14b6171b054d823ec1b76083d0446826f47b5d57819e49821facf031f5d0ff182a0c13062138b5c0c300479021fc8b9c0c23c418b6089b071d8c27c1b322b3d04bc536063eb679810b8d83b4410b60af0bcc0c30043eb60cdb0b8d82a6c10b60c9b067882ec418815e818fae87f8c15060e83254085f343eea22993100821c410dd4a819e49829fae5031fc904fd837ec2e360a9b0fad8296c13520dd105785520618020b1b0fbd831043f1216ecb440c30043f920bf10bf885f5c17da0de7068c85c441d920b5b054d8296ca60217cd06b69880419e20871058b54c0654260956b180c2d5c11fe5d00be80c342447155d018bbf87f1c153e7201068c85c448a0309bf3c80c5f4416da2089042d8296c2e360a9b058d823ec9c020dbb15ba5380618021f5d16cf87ed410ea083d0620823f43f1223feb900c26dca4030bed067f588062f2a2d9b18cd8234c3fb20df3073c5d006c8020df2aa00c7eccc80308d316cd5100614e60d530fb589afc1a4548018438823c2e00317c9181f8a89c579e17291a5f8348a6fff0dc506e88241277ff17c904148f4fc66fd23ff8fae85dec3ef608fb0476881d42dd929ff876585e3263ff0df310ffc234c19d62728977fc28ec1c76171b044d87d6c18b62a6e917fc38fc145e093f1efd836bc12be0b6704b6821c41a323efb14ed8216c6c222bd695bfcbe4410b5337f9a4c85f8c537e08d30fa9837cc17560979073c8c1fc1a461f6b047582bac1aa617530669829cc17161773052585c7410260a951ac34c1fe1002175d0bf185cf413ba0e7d051c8248c170208eb0fa0833042ea6177305498d152537f172b06758248c1a4626bf06a98cafa4d7f17e31ae38204c4c8d32bf84d58ace4495d3cbf8be482ba45b3534bf917d8b9aa497f08010bae8bcfc2e321f191a9f829e25e7f17e31d9f8284c467d3b3f9808827fc3eca3498919fcd8fc7a7f1f65067f4b4fe142617e29a9fc5f8c1be608d30655833ac620d213f931f8cf9c16b92e3f9f098bd7a6c7f3499181b498fe2eba223f197382772647f09ab159c488fe2eba0cab05558234c19a60ccb057588f9a607f0a7304b98354c11a61f5316ef49f7e3ed62c6b069188bec12b923df852a893ec67cd2ddf869987bcc484d25df840087ecc1be631df86648232412f20e7906608d6aa4dbf17c905d987cac663132df9e8d8f44245bf0b6514e84f37e180229f10fae4d37e1ada3f18926fc33a41ab938df871082e0251bf0801049085dd241bf080105a085ed25ebf32db06004dd7e41ce080093afc276c17b6171b054d87d6c14b62d6496afc8dc41001355f8400823241c1a1f211b654c57e11f60afb1f2fc5c6c1536085b066d8b59274bf0b6d192f4a97e515e0922992fc3004178a1f111e88823ec15f616fb0b8d82a6c1b36085b066d8266c4ed20af11fe08a07a673f1fbf04bf8a7246ddd2d9f8fae8cc7c623e0cfd0fba85bd4763e0ebd1c53820d441123a9f842d8dea42e361fbb04264f27e18020dc50578833c41da209b106204c27e120a2ca9068a8360c6f5e0d22938fca1bc3f913b1f8fae85dfc1079331f85b6822341d760dbb0b8d82a6c3eb60a5b1db24c47e180208fb057d85bec2e360a9b06cd8216c1d760cdb04cd822344ed216f505788a07e13a20c40980fca5bc3f91201f840085d742e320c99068087c0414ee1ee50fbb830242e2a0c25054585d4c17a617b304558b6ba7ddf1f590bac887c26ddf3d7d0fdf49bbe7afa09be9d77c7f243eba1fe30be1835b47b5e0ebb06dd85c6c15361f5b0bbd87dec3ff6326f052d826a44ed208ed06ce87ec419da0cf10b7e8314c70dd296f875d836ec2e360a9b0fad8296c135227691fd34a9be4ed23efa9937c7f243eb60e7b04d4836743f620bac9c37c3b141785286f8fad839ec13521fb106ce826b26f5f0aeb127d8d5c2775f0d530ba985c2c151634ae9ed7c35b447ad2daf8f708e4e26b5f08e50bb282f3a735f0cf904dc83ae46b8921af8762831127d5f08e5067f4babe19960e0c9b57cdce44bc60c5106b84aabe2eba0e230bde8348a795f0951044a83012695f1fc50712492be515e3e3904ae4a2be2fc61f93074e482be12a60b530fa982b4c1aa61753046983b4c3ed60b2b04b987eac778e0d229c97c20041ae22bcf06288348417012e2f846787c442ecd262f8be485f8c199239390fd485ea43f5a34ce9a17c279c2eca3dda9c17cac4c49e617a69817c26dc112208ce9fe7c990c5f9f3ec5061b4df3e776e33cf0681834fa579f0a6d04b84cf3e6d9e318e91e7c20042fc6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5105c08396492127909076a8349447b21f94bc84c3954a21269098be28d00a9213080105108e4baa2133d0f3084c21943f894109840085f24ac120b81070482ea4707156098400828042e8252090738568261ce25de104b8528262f4247a117e75482610020b810558825042e820d70b604c239487614c09bef88348ae8130d311d4a5502615560cd305758f4f2f0131f5d0ff18260c177e0a7f043785f444a220871042d8bbfc2e361705069d82754cf0147f1860087f2415e238c1042d831042e360d091d8950fc62efe7770bef8d368412455df18f9582aac1aa60cd304d582bac567145f1852d8cb04111959f18fb290ec2d3e317a10b888233c6f9e7ba0b0f8c37a410320cd51454829cc12e60d53046987bcc3e561f6b0fa982eacb6e20dfd04918348c5672272926d0943c42f4241710ba787d3c2f4e178f0fc7825b42fa25bd115eb543c62ece5f7104679b9c41a7d5f718bbf93dc2dee30e7d06d253dc611fe7771a3b8834baaee31f7521f0822328ee30dc522805edc6fba217e2adb8dd9c4119e33c904918348c4e524da120b885e84790e4d7184df830043f5e0d3f0bb3821fc1a5e0ec505b68a99c72ce67e117d4505c62eba097910e38dfa2dce32c871e438ff1aece32555159c559c679f633c8b338c374c19661ef3064587e2c3e561f6b0bf5958c41a8617e30b898310c3e2a0a930f89838bc1daa095d0f7187c7410c61f250b928a09c18f237ab071285c6c1b320e090b708202412b60a3b0442836a410420ec9076898ec617126b80a1d8d6984730e23c4aed8c3aec1b76301f0b8d82a6cf5a165b18f8a83b528b631f5305d590ac2b3630c9510ab5a6c61bca0d191a6f5c6c62eba17e30f898268c55220c22af58c2ae445f96eb185d18a6c29d630aeb176489f92ad6317c913088ddd476ad7ab18539825cc1aa608d30fb582eac4c222b38a158ccf24d9617cb186f696cc2b9631eed2f305b2c654b27ba0a658c3084196174b1864a8310c816231e715e78a79c555e0b331dc685d4c12362e64a058cce641a923daaaf98c354c502d6f31860082c6c2f3625aaab98c3a347d1a0ebaa398c26fc67ae087ead98df4c4d3216b3195e28984413563b5706a987e2cda617d319d858e1245abd6d318be485f8c2e3a35a6aa98c20042eba0b350b9a87fd2b2633eaf3f185a4c63e360c9b044d82a6c16760c3b3f305f8c6c82245512f68938c619fe08df2318558c63e8a09030491518c6d4625c31068791f42d4631f2b06a9826ac1a1e261123e893b4418455c3185ae83574193a3e3906a982ecc119267a10739835cc8ea217530669824cc18560dcb3e6857f461002175d0b8c87c6414ee1f45043c51f4619fe6bd10bf156f465c224c10b5e8d57443e560d5304d58984418467dd18f8982f8abba316fb18af8366c13362c36aae8c2d741aba68d124e899e8445ca0bb2a4e8c5f8c12e6381b046985e4c175672d0af68c5fac7d967890a768c5f8c195608d3040d87c4c79c97ad1858d8296c18820ad105785cb464c220de2a968c2ee43e8a33c93dd05f346100217e31c5482e341526172d071183484168a08c504585a3462f9217e3136f87da41aa608c904d587ecc11a60cab05ae82a4c6b1a0c22a3a8c20042eba17e30539839cc1aa6175305d987cac3e9608c905ae87c8416ea1fbd32a8c2a4c1845455184009114414e6097306a98234c19660bb306458232c3e561f53066482324d0a20b5d1c9c98944d3220e0d050682b043e420b80b128c20042eba1719064c834042fc6090904c98224c14494451b6489a1441a1e6050b428c20042eba0b350b9a82032c0a3175d0bf19a6441c1a0a0d061182cf456b208010f95822ac19560d530ba98234c12a60d4b0fd9833246abe0ac10bda536462eba6991070682834e3220a7d07169ea42d3230c030bfe8ed3ae323175d0bf183834141a0a7d3d4887e4c15860d6b06a982ecc3e5667a0bd48c20042eba0d5d1dab8b3ec3e5609dd0f908354c1b6a3748b648c332c159608d30669832ac10e64010bc48c206c143608d30769832ac18e64010b048cab047b5d409186008b15c772a256304ed8376c17b6171b044d82a6c16360b9b056d82decaa220c4106d8832e416e22c8d19588381470a155118bac8dbeaca230d690b945144610020e4105a085d32d2230cdb1dca82a6c15f63d10b088cf21ce82141119b2b9a584fac209db1b088e35aec2309db064d82bec7a222892bd08c5f1419495a119f7d85f44686e1fb106fc9ae04559209951bff8390c13b14c11876292002e8230c6d068191e82c8231f6b067582bac1aa608d30669829cc3f660aab2008d9e841ab97fe196af99e82bfc3094104845bf8674be1ee5067c8f37c15f167e1858d8f97c19357be18539825cc1aa608d305d987d4c54b20cc8a1f0c36ec69462510aef0c390419a16de184008ed5c1aba2611065582c04110208d30be98278293c317c9069987cac5d9d61e18be4826ac17560d530469834cc3f16097315e783b5411d21728ad70c20042f920a910693835c47b4e2610a170c30fc1c060e5eae70c81ac10016ce186d18289299c30c7d04ee5d3861aa608d304a99138654b225debc70c7fa417da6f60b470cf44475622b12b870c7c0c7a221703047d8f9c42e363310b7b0d9d8411ca261110148b7f2cec3175d04728b7f475e20c4b05258234c19a6081b05758b142fac30c010fae87d6c19b6171b054d8276c19360afb1cd782be2d2c31f5d057c833e47a320cd904dc89ac2fcc309f9062257986e4c20d7f2730c33fc702e0d5304d59698411ca09b6ad30ce25c730e2264a530c239417c5726186bf90984c4c31fed069f50986702e0d5304d5827ac427e0ceb05758899411a60cd3066582aac141a0cff141b85f8c10260a93044985d7468260e6504be8258acf4320370be451e8617727ba1925f87bb4193e0d0f06bf94e8677fe0b7f05878f4fcf3415da19a1b8adfc1c894da19e2c85d72eb43093115e7834cc73a23738bcd0c20042f92175d0bf18d26453f63f59220085ca41ad2) (ReplayFast.packedGroup 6 0x4eb9840087d7417ba17bf073f9c2e4148209d125ac83084f17256d9131c8330c18de0ec5057889f6c14b647f1054d8c152f1730c3524ac82bc469460dfab85cc3004dcd20c41058d85c6c12b609fb24ac83722ee730c010fe487d74e2721fa50fb295b64c6b20b6d0446826f410ea6e6906e48256c2e360b1b0bcd87d6c188209a904d882e8415fa6898b89cc30043f9272d934ec9b9a494720dc904ad85c6c16361f5b0620826a4ceb231ff21f8528e63eba0c35071a837542faa09e50b7295f64137e39590446826f47fe208fd11ff9a0e62e360e5b04ad87c241d916039875d836ec2e360a9b058d87d6c14b64528abecc5d742fc60b6d06b687efc2ede0bef075f8ba9c1b06667106a9826ac56721f1305c1833ac13ba08d306318206c3dc569d9af6c830d4137e51d985b6821d413a245f1057857b66adb209bf05b6821d4111956d98fe483aec1776171b074d87d6c2eb633d8b96cc20043eba0bdd0bee85efc16da68990520821d496b2088d241083884177617bb0f9783a6c1b3644690bad85fec15de49591e6b53d66189a540916b19a562ceb3082104d889d2496b20dd91bd552d6610020b81176885b82c6b30c0119cf87dd41ada67690b8d8256c1d760dc905e4822342f826e68b4acda66410fd49598be19c662e2b3177f047f97e643f4a0c3506ea8379413ca16e5069f9e964f33209bebd2cc3004189a43f105b69e404c0b216ef060f82f3c88d247a1278c8376417b20a4105378e5641d1a16f506209ae042f626930b02cc5fbc11de0c43175357e667a360d3f3ccc826fc3eba0b6d35cc8e50440ea0e8cb5ccc7f241d760dbb05dd8f7642e360a9b074d8b3643eb60a5b0bad85dc4563209a8bccccb58c86d15999a9b492822d3330cdf058794662e3330de504415466618021fc90fae85f0c89320bf10bf887fc41bae08570764835b43eea095b0bad85c6c1d361f7b047d82eec17f616ed1e888223411fa09bd044151266ded20bb92c4cd9c648f4168998fae87f8c2f8608831ff8827ec11460ca30b8d952029e3308011b6c8e37c88d167198400834fc11fe0d6d0fba977a414827c19067f87d94b4320dc50762834bc3f5e31ff1b6c8d504a4d20b810fb5823ac2f2a0e211cd58354c2ea633290fcc83b2c1a960ed505da85e3417f23e66ad0cdcfa42e361fbb0fc689c7c15a20d0915ed5f0663eba17c3061a85f54e7d2171b0fdd839ec3f1a271f05688342415e20c5b052d8226c15360adb06dd837ec12d2088d048e826f412ba08830f8e87df41d5973e986008216c1d760af106e082232bbd31f5d397485b94d3d2171b055d83aec111a09bd053a5a7a618021f5d058d87eec1cf6177b0fbd8201c53320c410fc6823b4133a1f8905d88dda42dda1f7d0bb15cba619fe1f653474837141d8a0d2f0fd78d504a4d20aeb0bca8334c149658e9864a83b52d1d30c010fae8e30418821f8905d888d2415fa2748b7b4c233c1a7e08ff2bb4c379465bd67698fdd87e344e3d7b69a1b4834fab6d30b1304ce8358c1d860e52a9b4c5e848f423756a1b4dfaa49ad217a123d08ff3a9ad30b0f060087f2482d20b910bc88241c3e0e0bc7068c835b4c1221770a0b4c2a7c11fe4e690bb35b9a63f1263b0a734c26dc1a325869066f8300480d2087f06b68e59cbb623daea934c5f247e523541052185ca43ed60b1d0ba88354c53fe2166a234cc7fc17320c78ac34c30043f920bf10bf88255cc6520ec8a034c30d41b8a732904008233c10fe0d2f23d08db646a820a430fb5823ac1aa61753076585f2c2f1a451105c08208418023daf0fba83aec17763aef0b8d83a6c1636175b0620906a61a120bc8bf54cfb14153e0c010fae962a415320e87040b820dc174e090f06f282f141a320d6d19648276c17b617db0b8d82a6c1d361f5b052d85d6c4e8158a9860087f24ee521791048387c1c178e0bc5068c835b4c1220cf0bb94c5d9c178a0cdf04db837941a3273291a6f821fae6530957192698ca661b23daea194c7d743fba0dd70b73821dc1cfe0bc534d8594a6a4024228a294c7f2415e23c9f19525a4a612a60ad306a983b4cff116129847d87f6cfc530c010fae833e47dde0af8bb14c20cc1a664b08b314c5f24eb422de713ef568a616d223cf0668528a641ba0952b914cdc6414955229a6148343c9cc14229b604833faf8532d5f0506570a63e220d3eb614c33a496114c2986248343cf05154298be485ca41c624b08bc14db324e4c217a136e487e94e49243b12ca48ff9aff930c01058d834ec18820cb904a255f2618021fc905f885fc414ae091707538255c162e0d1906e28d0dc47b60ac8b6e4c7f1c1a5e0b0f066f82d5c19fe59f1047f82dfc119e0a9f04e2969242efe0cff21d8929241cca664904df823bc2fde087f0bb38346416b2251113af85de4137208b9075c8c81ad9930b570fe399322e9930907068c8e402c9930a9f05bf8337c161e5a4928a49852418021f5d22a483794631a08ff0697823bc2efe09bf0bb382d641a3232d1196485de415fa3b81067f90ec41cca66490bf7821fc608267e1062051526119e59f1067f565262fc661112f988254ae29309e50b775452694920cfeb0a4c5e848f426e49058885d9adc9369f10bd353926145e1fa7068c90fc2cc9317e32ef893ac4620d5a49a5c49812484914a4985b290ec2e4931fa506f290ec4179d42498be485f8c15260d23047582bac2dd62ae50ba98334c1da60c330555822cc49be4b08b024c5f2410526f88bfc4c7dac3f562b38b7c4cf8e41aa63816bbc4c276c2fb6171b074d82c6c3eb6175b171f52e2616ba22650f95822ac19560aab0755977c41a46092306a985d4c11a60cd307698254c1c660a730b8583a2c171609ab06b5830cc15661773067982a2c1be60d8b0f998392c9b4241091c4b9b222c51308010738835c418420eb0b644c20042f92175d0bf18204c17061f13074982b0c1cfa0c7d114b9cc242e524b090618823a416d20b81076a9a42410ca1fc5049283504492d4b09ad0482002e61308010be4820a414d2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d1110b88f84acd2b3d11173e51a5676162611055f56a5618fa0c22b54ac2c2c16560b6b1bf3826141585429585e285d9af92b1f4504675725612fa1ff4b64ace2a49d621f2b06558354c11a609ab040d9c6c479c948958438825b4fa8a48c4b04adfc5418925714bf8adb4541aae6528b78ac5e843e22342f060b55c56d62a1fc90583832a4b3325bf8b58ac355c3f9259992dfc822a42ece0cdf058798b12da2b0cb70f838279c134e0de7041b822dcb3325b84b48ac233c3eca6fa53d7285f1c802a335939148fca412ba08010be490694192a171d069183b5419d608d3127d85f4c2f4274150b94824042e0216e0ba0ac5f243f92092906b496194b7f208a9065482aa41d526015870c9a212802b17c90bae85f8c1aae59992c3296fe41b524da50fb5823ac19d60aeb06a985d4c11a60cd304099069412a60a730b85827ac19e60df3040d8292c1556172904ae8224c13262d13076a82e543f8a39e51b8d823741afa37ab15d55eb962f92175d0bf185e74deca0d23049187e4c2f8e0d572ccc96194b7f20da9074987c4c170645a506a987e2c2fd60ed50f7182ba418fa3ea70b945bd963ed608eb067582bac1aa6175304698334c12a6170b0745834ac135609eb0679821ac2fa60df3040d8292c2f8e17c90bae85f8c98ca0929054e82ba4f7420ed532d88324c1d260c950be287b8cd4ca2bab04ee835f46f556a65840085d7411ba39e52fa2820e42f7216e105a082af298cb5fa506ab8e38cb3320da92dfc96196196e1f0704d38379c2e6e0bb7041b822dc9f895fa593db85f8adf4b43a536d285f241a5274250699822cc1aa60ed30695826ac2dd63739152f50e96db4a74251a2c93692db4b0d573ad253696834a0d22bad2dee8467f620af1c2c516962eba0d2b04d58277456720c7d11438c21c3dc541a58bae85f8c15261f1305c1825743e560cab05558354c11a60cd304d58206c15d609dd13b887b8af94b17c9361485ca2d94b45111109532962f1a31fd1a1255296894a64a584818233a894b08010bae85f8c984a5e25072a82d5411ca0e650fb282d94130e0c17061b95f14f052335905ae8e05cd64b0d530bf98342c13d627290475833ac2ea608d306798382c10360813044982a4c6a2e16e30f7c8258c180a2a51046e87d0412b15e258bf19489416ba5a2506a987dac2fd67dd10691568962fc609ab04498e0a4712d52258f9582aac1aa60cd304d582bac712d4c25860985f8ae84b08010be482a441d220e70bc12c7d7410921fed1e8d95cc47bae38d8b012ca2a414e60d530fb59c312df8b1fed1ed753f1687621eed36c255f1610da3d16b3e2c30043f92325f1e8883afc11f60afb0b7d85c6c15360d9b042d8336c13360cf1057882ec43f623b70bce2ce1648f4159c58bae87d0c1d0a0a8504ee87e643ff23a89063c57b161b2a0bd929628354c12a6170b074585f14be8a0df304698312cb1d152c58fc5963a2c58b5b85069f50b161db60a3b2d085731610760c3b0b8d82a6c10b60c9b12798fa02f18b0b951e095631611921f6936a25231612da3f08b862c21b47a7950c58fe487d6c72e140c58b8583a2cf4215f458400839e46f560ca51e438288496b147458fe485f44686e085b1dd885c6c3e523850b1a2c365417b22e28bea2d57e41b595d45a8ec997e2da8b17c924a285da42e5209733df08234c14921f5312ef52516a88a74e12d225451616a61ff30f858a9643df21fc5060297382ec8b17e30f9585fac1cba08932530569162fc60c4b06558f33ae48b0801065982ecc3f1608c90fa483b5412821f150484551162fc61f8b0f958f33af08b0c9d05965611616da3f18b422c7f2412da25113ebc87ca417a26f04bfc2c5d743e7a17b4b7c2c310c192a0c04bbc2c36547825578584b68dc22cf0b20df0ffa51e162f920ae9137c56e163f920df521c29b6141d5253f905db50e163f920aa929fc85cdadb0b758504db5361699620800bac2c7f241a3263f90f94836a4d10a76850bbf9fa14186a0de5047f9d212fd0b6e853942834badd0b0b6d04df53a161b8a4528bb42c3134a8122d6331429621414fe172f06b69ca161b8a0dd1378258a16186a0de50bbf9d214f6d26999317c5d216c90a4501272459216189a540916b196216d2b27b68b442c5f245e323f290b949c8a4161e77f9358285d9ade0b0af1052d82a6c16b60bc906e487e248fe15b0585e88ad92d60b0d3f2302831345ac679050bbf823fc19be087f3db4835b4bc0a0bc51e9f8233af20b177f3db4823fc19be087f06b6978141d8a44050fd757816180266051e88967e42f0222d0b302d6264119d46058bbf9e014137e0bd105b68337c880a1faf076282bc44fb627eb23f8833fc1b6229db302c510162f2a58e8bc02c26fc11fe0cdf067f82d943eca0e6504778233c2fde0bc51d2f90442eff31fa506f2827942dca60592f7c56fe6161e53f8b5fccfdd42f914bf98fba95b64111953f98fe398fe616ae43f985bf9f3e2fbf30dc5104485f4418b6335504e6557e64ce20e7ab2fcc300472ce2f590746567e6180232911e88833c42df60bb110fd507e62f120d8935c057be6e2920bcf060f82c5417324469062182f641a462a510fb587be41aa617f2b17cc5efc5ac60e7ebe7cc2a7c18021fc90fae85d9c1a326379045a832d41d6a095f35bc822341d760dbb2b6c85c6c15360c350fad87dec14b60cf104d4827a417120aecb5bcc2db41ada0b5f16b187d7ac6f3715922bc834fafaf31fc9042d8296c2e360a9b0fad82d6c67b145798bbf93d64e2f208ff2bb48233ae2f308010bae87d74177247a13b9c82bd4161a1f750b7a824349d726bb90fd2830d41c6a0dd50bea827942dca3ff1061e83af4cf720a4125ac83084ef721fbf075f85dbc17de4f191753999c49c920d53301c826ac55222638bbdcc2744753e0af0b3dcc3004dcd20c41341c82c6ad7730c010fae8f46cadb2083d06de83af460720801052092d6418420e2104df90fc413a23b811d4f82bc41d8a7eb904b2911a2fd730caf0fb78330c4c71) (ReplayFast.packedGroup 6 0xa97046b8215c142e430d34168354c1bc6095305398206c143608d30769832ac18e60b5d06ae9ff8448aa528d068e8379c162257c8a7d6c3244160e0b47051398134138d7badb9569e6b4104e1757044787b7c165e0ccf180882cfce05a1f2b05888354c1b6e09532cd65e6b6193e6eacacd6c22ac1956175304698352c3f660ccb040d99a3417c56eadbb5685f1cd05976ad8bf38365c182e0e17381682c44f79a37d723ba5cab618021f5d06f185fac10360c1b050d8354c11a60cd307698254c14e60d6b0655833ac15960c73180882d741aba0cdf2a9682a641d320999064385f9c13ee0c8f0407835dc2eee2455068e9ff84121e0a0f041b821c41a324744aa96c327ca45a7e2d076385cfc3f2e0daf0517965342f425ed11f625f8b62f8e175d0bf182a4c1846722d0bd082c447bb60a0d122a829f4c9e9722db816834baa45b0987060b9fe34169d7c2d8fb38381c14ce0aa7302682d9aa85b0be506a38325c133e604d0b8f5a0b6f79a754d05f15c0b6193e17c72ae6831cc1da60a1b06f19ef3417c577cd8bae827742f6a0a7d0ffa5ef362eba17e33ae687cac15560d530669826ac15d61f1304d193384184575cda56685f8aab9b08010be4935343de209f106f887d5c120217010fcb8345c8eea1f4906f283464ae9a4ccd05f185f8ce59a0d530f9592b3611260b5cb966c3a2c1b46171705ac8cac41bb208b91809533362fc617eb040d8306c1aa608d30669835ac19560ceb0fe982b2c16ba0d5d0570927d4141a0e2d32a855d361bc617eb0ff58354c2ea60e8b054583a943e2e08b9195883664ba9b0b59061285c5a9a9b504d069f5d5362fd6081b06a98234c1ad66e8caca6c5d742fc60de30bf587fac10360d530ba98234c2e160e8b06b5833cc15160cab067582d741aba2455068e824fc1c7e275f2a268224cc9ea08dd3fba903d2a89b17c505b787b9416b2177906ec822e4154a0deea826c35fcc09b430d06a99fe362eba17e304d5835ace31a0de30ff58206c1836175304698334c1a960cab067582b2c16ba2455068e82a4cc9ea0c23046e829f4cf0a0a0cacc6c2cf43fea28df07065c6362eba6e8d04698206c17c647353dea5ba3619560ceb05ae8915493e9668d84008b57cf8520cc91aaf8383415827f84a946c20041bca1ee5057290c341aa60953053983a2c1ad65f0d16af833241192408d0ff7833bc19127d0ca046db2449b225930af86c36dc4d8a093731868206c11a60cab067582d741aba245524fa9fdd4c9e9630d86d182f8a861b650d0bf15f43614120b80ae86c5f8c1bea690d04d58354cca1b1f2b0bf582d7411260be2b486d3094b0ea17eb0ff58206c14360d530ba98234c1da60953057985c2c1d160d6b067982a2c19560ceb063982d741aba6c0d05879c032d81b17a11fe78990c7bb6680d0f888381c14ce5ed0b406c293c130e5ed0b806c233c2ece41f5054f8327c19be0d2f047f8355c9bea5ed5068e9cfd41a0e0c27071396652e7eb1f5d0ff18915416ae0b7f2dea8320cf0114df585ea820d416ae1fc70ff19a7d41a267154b4fac2dfc92a949f58bae85f8c15265a95327a507d6146a0de50f7282b948eea42f5357a8387c2f3e1fcf20ba82abad5eb175d0bf182a4c18460c7d3a7a50bd6e6ea175d3c3a9a3d411ba74f58be389154c9eb17e3040982a4c15860c22b47ac5d7413ba60f50be39fdd2c1eb0e6f207ac7f14b9c17f758be485d742fc63e39054987da4dee20c22a3bac20042f921ef104f887d2413cd7375840085f242eba17e3040a8251c112e096f0f7782cdc154a0ea5064482e0416720a09046e8309450d60cc8a0bac5f8c10c61793050985d742fc60d1d05498308c1a860c7d056182774187a647510448216c2e3608fb0bbf87d74107a3d112f58591d61b8e0c57122a5e1d6112617e2ac3ac7f242eba1fe306f182f8c10c60ea33f5a828541c2a0df7068f82e7c10be0e4f0757820bc1cce1f112eda87b9415ca0d6f3758827babb6b175d285a835bc174609dd0631827bc117217a5045d832ec2e36089b04ed833eccd297eb5860087d74e16a0a99074c826641d0e08170647835dc1cee177705d387c44896a17793e5ac276c1bb6171b044d943141c7609951bff512d62eba1ee50572823dcdd620af6b85ac2d5cce6950b5921b82d642e761f3b0b8d8226c11f60ddb1e888cb22ce6b7b35046751cd6c72a175cbd9ac2dfc3eba1fe3331a82a8c164e1f27076b85e7c3e5e0c6f0b7387c441b460aef0f7282d641d2a0b250b9d87cec2e36089b0fad8316c4ed22f091044839fcd92a17beb31ac337c2eba1f5d2c6a97b54c7aa177f381a85e843e22382f34708ab141c0e0a67322a550d613364e84b21acbc2458ae38810f8185c0c16f23e70b81ac5d9c193e67d505c39ba541b8e09a30bae8277418fa3064b3eac5d74d7aa7bd584d182772b7ab6e9504df5af562eba0c7d18329a654872963d58f7282b94c3aa65d52cea85d7412de6eb10f77597562eba0c4737588391ab3ab43950bae831f413ba0ba30477587562eba1717375887c5abdab0c010fe482e442f221f91049385e1c108e09070f8882dc410b60c5b0b8d8226c1a7608fb071d8f444551a0dd50bea831141af20904ac6ac30043f920bd5041a828d49aaa0c910bc887e44160e0b4704938211c120e1f1121ca85d741a860c7d07228277416760ba3044d8d75c19f63d10a6aadc554f2aa625507039a554170d7955853387f3cd2ab1f1124aada4444ed171558fae87f8c150609830b97821bc19ce1f1113b487d6c11b63e950b8d8226c14760b3b118082de4148962558bae87d74f72a17a10f888e0bcd1c22ac5322ac2a9c10ce1fa7058d8266cc8224e310b8d8366c18fa09db0b7d82774187a0ba3041e8319c1572367cbdcad36544ed20aa704d185d7413ba6395863e90e562fc608930f898899418454d958fad8336cd222171b054d9d8442f9d5995b74a8371ad32b0e17374a8315ae32b080106a0839042ff14195954282002fd2b1fed2bb48d58add2b3a5f1e2b53a56aed2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd510b9491e142dd2179d054e82d34176a08dd04d18364c16aa1f1520628e792c3875ec31c54919f43e555ec386ab95f12dd870d572641994a4908617cd2ef89a4a4b0861eed316185e84dbba5998b161d050ca28672013a618f84cd2220d2eba61c7f2465223d1b06978ee54a8fa4543058d87c6c1936171b044d82a6c12b609db051d87e6c18760dc9057c8958c17121f8918d8837e418e209a9057a8b234132a2d39074682a344afa0ecd0b825150e18021fc93f1485f6c1d36175b130d5450e631a740918e25050e100217c91f949be0c4e5229e70fb5823ac2dd60d530ba983b4c2fe609ab0705822cc88860a5106a0839c41a6209310f7c8f95c2e5144439d6c8f2e464295843a91493ac44e514843a3c19960c558a6f832e589065443fe17d2b7c1c7f24da2a43f90f94836a4c0294783a91487bb4136e08910697826fc10fe09c50736951f4131a0e8d0fda823d419ea30a4b2c1ca79ce45217a124c198984136d498384db9aa0c8e620ebb05dd85c6c1d360b1b0fad85d6c7c262f5f1c6b85fbcef0a08eeb541d1cc43f5e0ebb0bdd85c6c1b360b1b047d87f6c51254c83bade83124112241fd067f8984417fa335904d5836ac17561fab06a985d4c11a60ed306e9834cc14161f8b0fb58386c12660c2b05b5825cc101609cb056982e34c4c27903228189bbc2ece0bc52abe5140ecf7a69bcbc81d27f457d274033f0182d941cca08ef260185fbafc0717c90bf19a80c2e520813064a8310c1daa0e230bca82b0ad40708010be4820a4112a0951314483b541ce20c8522ee5300eef126960ba01c2004126a600306d4825441ce20c2105c0829047bb24730b001c20042f9217e30b94835a4a3fa099305498204c1c460ac3071885e541ce20ed5052882b8c16ca0e6505c09b78410421f1d04df821fc11de17ef07368b06cf04949fda14a9d5f4137d51fd85ae8238cb36141fd8be4833fc4c220bfd04d5836ac17560d530ba98234c3f161f2b059582dac12e6080b0b7c995f4631a737d0b9492df42f926261287e8257416ba0ae90571969f41da950fd8bf1885d410260993056185e541daa0ae3073283574d52a0dd9067c9de242fdd4b7db130935f2e6fb17c9041485c7412ba0b5d0f7697e949afb26ef3abec5d9caafb0d192c22595f62f9217e3173a9c5f41052171d1bdb5c5f62f92172913d39d8a282fb0925308483492bcfb0bed0472939f64c220bab0469825ccd661467d86a9826ac6b195a7d84df85d9c10fe0bc505b68fe5c4ebe5dd133f0834bcdfc20b150477551f61d7617bb0b8d8366c16366128b43ec7cac11560aab355e8354c2ea60cd30539835ac18661f332a1482b0acf7b261104d582eac1aa608d30419834cc3e5609730bf18264c192a0a953e5282572eb7b0cff130882eac11a609733d5e826dad37b2e7512f58310c100217c907118330c556a1ef938ca8f2bc13c2172904909e112f57b08e505f69acc2d57b17c90f9582aac1aa60cd3053987ccc2e5209311d5a532f62f920de905f485fa43fd208190faa83354558a623d329e85ca412e608d305d589844136e6d3d1ff39ecf4178a1ee6bd9ec7b9cd36232d104bf8d22c3f860a431caa822bc4ac60a6eb69ecff9c3f7e176705e296112ca7b08010be487bc41be209e7055382f14fc7a0c570ff696112fc7b0bd71308826ac1aa60c8b0ff69a6c465a20e57176582be414860d992ea68385ac47b0d570be485ca4c04a27a50539825cc7e520d5304698c6343ed617eb05d58348c56724da113cb9edc43dda4d70b7eec37f4d1c249dd3cee94f743fd2081904f38269cc04a3a5f055b54f76bbba09e7047282fb4bc495dddb294826dadbbb662913ef8354c135636af191f51776e32a2dc8bceec31dc17ae1fe9329452776c4c24e94b8eec27b41c0661dda94e8235419aa0e5505aa85f1c1aae17e3252e8304cc6ba0c9f0bf19f5747e5236d9178c8dd7c16ba0d5d35fc8a81c2f92175d0fb5823ac19d60d530ba98234c1c6617f30685826ac1a3a0e0b06a58332c13ba20df258e87fd416fa7195053e87be43f0a0ce926c258d769aba2d3f3eaed48a4a8125a9d05ae535766db22f1905ae8cf9c1002175d0bf187dac11d60ceb06a985d4c11a609ab068e8382c1a960ccb04ee92c741c1a0ec1046082a4c14094a5d8be485d742fc608dd37ce888fc60220b5d3d4e87e0cc53a0d23060a823ac19d631e70ba98234c1a3a0c3307058332cc33a0e0cb7cedba743f060d230fb5823ac19d60aeb06a985d4c11a60cd304a9829cc2e960c3307058332c1556375f180882d74193e17c90bae9afe41a3a28df0ffa98676197a0db50502831a411a16e9db54e82bac19a60aab180882d74f53b0c9f2d4ec3474a4516a9d9932835fc193e5228a94ed647419fd629d8bae87e0c1a462a510675832f411a62eaeaa4ec30043eba0a99074c82664191e0d77050785ddc121e087123a25fc763fc609df05ef820fc16be09af0faf90c74af0a0dc313e38216a963b080105c085ed412ea1ff4a18ec30043eba0cb5055a82d7c185e09af0faf8359c198a4894ac8ec20042f92496d21f682a441b220e01360e8378c2fd61feb040d8306c1aa6175304698334c13560d4b067582b2c1a460923042182e0cef996c1da3f687dac11d60ceb06a985d4c11a609ab06a585f2c1996081b05f185d742fc61f1304498268c3e9a09dd0bda972528fdb175d0bf18348c12460c7d0f8982e0c54920be2a1f6d23b41bc60be32612978942f9217e305f485fa43eaa78ed0594947b43e260d22a8f6c5f8c3ed608eb067582bac1aa6175304698334c1a5609ab06a58332c155608130bae85f8c11261f1304d18297413ba097d074e828343fea2e8b106f5e3b6193e2ae53db88348a91db17c90bf185fac3fd6081b060d8354c2ea608d30669829cc2e9609ab06a5832ac19d60acb06918248cbc4a6d6d060e8287414b96d6d864f820042eba084314548ace4120277cd046e9663292db0d4505a285d143e8a08c5056a825542eaa08d52e86950b4f85a4fad3dd685bc41a0e) (ReplayFast.packedGroup 6 0x496caa05c5f1c1aae4df30bb3823fc193e177f33f9825dc16ee1fd706f283464fd296ff399688ca444ac62b911d9e59fce92da0dfd32498984413560bab06a98234c3e56097305ae95ac4ae266ef2a6f9c327cede60d0f24b689844578a0dfd324982eac11a609732b5885dfc2ece08ff3779c26fcb06662a2bb79c28d42faa1ee50572953cc1002175d0b8c832643eee0cf7100f933cc1aa60c8b3670533ce14e60e8b1b39553ce2ece496d04018208c4c222bc53249964c413560bab048e8354c11a608f30645825cc50d608ef04df834bc96e67875069252dce2f9208090fd4994443f9217d110448216c5cb60c5abab9c5f243f927a6333319b98cd3660a350bea837943dca45b33659936cce666743325d9832dc3fee0a2f05b7935341006082313088af14b26209ab05d585eac123a0d5304698334c11e60c8b0f95825cc1116286b1c5495ac41c7e093f3c3185f444a224d81062d8226c15b6787520be820243f520969235152ece1002175d22318380c2e320c990fbb8368c45bd4db3aad99b18c157d55b384f682fb4196d45b3861f8397c13da72b2b4d9dc6cc93676d63067f5c6cee5665eb306cf85e7cfa665cb2af59d5acc17fe1fff3e999cccaad675ab3255983a3c88c60cbead59c2a3c88c61f3ea559da4ccb96572b3850f830fc1cbe42e13719954c2b96754b33659c5bdc18be4463058f552cee6667433345987f5c88c60cb6b459c343c88c60a2f24b6837f44c222bc51dca8815413560bab06a98234c3e5609731c5495ac466ca62a2b999c363c157e0c772199df2c4c3b97d33864f9a4cc1b1e0c3f055f87b9c115e0a6f30ee8346498656933840085d7494660b350b9a8397c85c21ff53719c232c19960acb06a98234c19a60d6b060d9ba341bc54a33ba198346484660d0f2231508ce3fee0daf0517925b498670dfd20485d0ce1b4e446305b3590ced6c60df50fbf9a0cab0670d6d3cd15a0ce19fe0d7f36e99ef4ccfa617c704008327ceba60981076b9af4cd0c567d3844382f9ceba57bd384638365ceba56bd38fd2837943dca09e70b8b87fa417da51a323ba5b74e1c4e0cd73ae9c327ceca60de905f485fa43fd2081906aa87d5419aa28a90539839cc12e60d530ba98234c10660a0b0fb5824cc16160bab2e69821b418ba08df0bbf9dd4cedc55cd3a9a99934c11be177f3ba99eac2c9a740d3069a8377c2fbe175f0f9b8259c1abe0d6d21895034e2efe77533b718337cd9267200bba9c2fdc1d1e1fd706d38d55c12ee0c0f06f282f14dd295353840085d74dca608df272987c6411320bf7054783a3c3e021fd706d38d55c1c1e0977065883794178a0985321a82ddadca7084314d55394e4c223d3cbb29d424ca8a60d0f066f9094c11be7ab12a499610cad6223c513085094e17da09b706f285dfc11be08ff2e915514e1a1e6293046f9ee4cca520cdf3649826dae0a708010bae85f8ca4524a492f128cd64702e0e5505aa83994d64a0b5cbdc9c37f417fa26112f3e826ac1b560bab0fd58354c2ea608d30769834cc14161f8b0f9587dac12660b2b05b5825cc15a6769305ae83574da621fa5066f9324aed271eed05718337ce526177f2194826dc1bca5d22b949d95f4fc062be8b149d624c11be54930f769e48ad9270de52649c23fc2efe5d22aa49cf45cc92708df2249c9844739238a8ac49c2fb47a2e0d1d046f8af12a12717ad0fd6821b414da08df0bbf9b44cce26571386f2826dace270cdf35d185b9c10ee17bf073f82f141a321fed342250c4e64be0de505e29e68ada270bed04728343c2f9217e32fb19d38cedc661e304148c8b4cfc60a55057485da42f2a0b95072e8224c152647230469828cc1216176b06759904c13560dab06a985d4c2fd6764506f58278c17fa0962b209c5d744c225fa3051187facabc60ac30ba99468cad460a09046e833cc151608c9046894512cfc717c90bf183b5413260c930f8a839748e461f690469833acabc65fa304d58354ce48955e3840087fac14361753076982acc18e61f492ff082322c3c717c90bf185ca41026171d257183972edc70a7304b98354c11a61f6b0bf582eacbf454ae3b6718a9ac3ed617eb05f18378c99c677a2b671c984499c7226b06d55d38e3f160c4b3bb18292a89c70c010fae822d4156a0d6705af830bc2fa27df91dcc82732bec71f2b065582aaceec70d5304698334c1356081b057597e8ad6c71f7f3d319998cdcc60cff36b19358c1c060d3eb6b1c27b41a7d4d63a8b1834faeac70cd51454829cc12e60d53046987dac2fd60bab3f315458e18da0d0f2e319118afcc71ff7072f97e8adcc7170f056f82cfc88c609feb331c20041d025262bd31c200419020a8107639118c114d526384008260484c71f97223182f5ab8c72087072f5b18e1bda0c76a631c7d7415fa6462aa31c306cbf456463867e82e8288c70c6d38ee5e18e1c7e096d049f5a18e1bea5d230bd687eb410da0a6d35d15fe8ecf8a7aa2afd1dcb444c220be33bd1c5d742fc609a30f898277418fa0a22b5d1d368c7a2268e1057d82a6c19b6176705e289da4cf894da38bb382f143e2209bf043f9e68e18025ca30fae5a68e2e160e8b0be283a92a3470bb306398354c1da609ab050d898441b464a60ab51c5fac775e1feaa351d944413517aa3860087d743e2262a335919728c1c5d62a3849788154772a3f64ae51d7744cfc2275f3c51833e410ea1fb510f85e28e18021f5d2ee899f844ebe0af937918323411ea0cf51ae25bc8e1b76301f054d8246414b65b04a391c2eac1036261125305ac8e40aa3b9519d292554864563238ff6826da86470af10fd889392ba476fdd265e9bb0cc3861eed390083124f24772233b118210c19fe261104d582eac1a3a0d53046982f2c13964ca4bb11c355c7afa1f2b06558354c11a609ab049589132e4474a292a0489cf4c12a2913067f8355c10860d230fb5823ac19d616eb06a985d4c11a60ed30fb983b2c13d60d4b0be58246c103608b30bc69b294100217c90bae8fd9c17020a210710830841ce2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47daad9dc329cc4b61f06a59dc7f1cb335733b860087d741a8a0b450ba287d14118a463b054c83a6413320e87040b837dc191e0ba70bbb839dc1aee7cb53b1d8e63416224333041b5d8ee11f20dfd202d82e3a8c776ddb391d87f1cd4770a9f2ccd528ee10ae57dab91dc5e8497b6643b341d8361c120e1f070f88964c4bbb609c6b21dc353c116e2fc534c898772d077775b241dd1f6cb262082330ee8e714afb61f1104738339c2dce6f5aabedc7cfc197e6cdaa3edc21dc1bce17b705db99d6a97b70e4f073385cdc3e2259310b8f9776e104661dcb6edc3124adb661dd2231837f45bae49db2e6d8f23ceeb549db860087e04124e1f2706c38241c108e178705888aa34e99156db86008dd5cc5b61f810f938271c1b0e0907068c97b52c5b74cdb2ccd9016c14bd5cdb852f9666ad9b7173f37ad5336e1bfa599b074b8347c173e085f0b8f8393c1cce082f06f28346478ae1f1f22498297adeb7675b046f9dd6ef92a54a5067f59d6e17725c5b24cd85e8411be7c5b067f9896c7d8a6a5b05fe9124c4c224a5b04d5836ac17561fab15f49748c1aa61753046983b4c5cea1fa506998282c3f161f2b0fb5824cc16560b6b04b982b4ce5256a5b9e8b9c14a94b72cf7234a8e74493c1625b8472939f4ca517c5ba231833fab8b70b450ba28231411aa499b0bd09416ce0b61ee7058887c44e665705bbfcd9016aa0b745b30f888259a80b76d4b2ea55fe6e1c0608232c988fb129f372db534949e712af3709732b388fca28f374b9b04d58354c14166f84a5cdccf24bb360a5506218301444a2799aaecdc5d74ac3609dd334d8382c2ea6084b2c745e66eb38a0a22accdc2dfc9335699ba23185cfa9337434b06bf9fa6aa337081905368cfec12b97e9b864f833fc3efe08df068785f1cf535669b8fcc87e0c10097a9b86ab9526ab537175d06758234c1be6081b04bc839e417c60de3045e835f471b5749b8ff487d22a93744cb2f0d82fb411ca7c952fb19d38cedc6431b325291c6c119e7e1b046985cac19d6451b2c8d8a9628e3717c90b948233cfc3608d306759646c54b258c4a18dc2ecc3f660c7306a98234c1da609ab06759046a8a3717c90414898bab237095305698354c1da617eb0fd597e8a82370a1b2fd15f86e3ea644e0af0dda8acda96621b31919e86aac371fd90fa188b24a5897a1ba231834fab4371ef305f98354c19a609ab2a315886ef8367c952a525f06e2f5a1fad0636829b49dd60d4f07678373c142e0b4f061b85d3c3e9e17a7068c9bfac10ea1f7529355bfae180246ab29f587e941cca0b6506278213c83f2178905848998aa7d76deb3ef583514aad57debba719db8c9bd56deb861a955aa9bd70c0111c585f24163667e10b8d8371412b6178f37348a22479ae0da906278213cf18a1728a775c7d1412061f650bbf98cac19be176704df87d74ead60935068c8246414322769065b821dc1d6e301f0fad8236c62be67e10b8d8226c56ea085b043d825ecd6d637c70fda821d4107a6b810fbe82ec41b5a0ccd0fb85adae18021f5d047a833d47fe20c411fa483af46b520aad0fb85d5ae94d60d3eaab5c30043eba1fe31f4099f84d08a085b062085b942e3609f505d887e242ef61f7b04039bcc411da5481057687bf414a61762a535c26dce8d6087ea935c2234a3b20bbb061a83a6cadb2175b20d45d1ae3eba1fe30fba9b6ac11460ca305ee85f74c756087528ec8bf1c90422c39061a83b1417761f2f0b8d831bc1d366acb058d87d6c2eb62f5f040f58eaea90268990b8d83aecdf896dab8600966ac10ea46ab0fc4831048b9667e0acd5c30045f8e5771075d82eec186a171b074d8f46c97f20b1b0bad9e2acfa020bc8a355c30043eba5f2b0620833d4176250ab0b8d85e6c11f678ab061a97514de464c630446826f4107978ab86e485d6c1d360bbb2b9583a32a157085b04ad8fa04186a0dc8af95c2c6ccfc2171b061a89a22ae570c010fae82234137a0875041e8310415fa0bb113a458cae18021fc9042082fc42fe21ff106eb8379c10ae0a5704ab83a9c1a320ec904ad85d6c2e360e9b0fbd82eec9c556e2b86e2923129c571f5d0fba8bf1c2dda33d704de823f47fe16a2b8f76827b416ae0cdf3215821b4119e1f45048191e8494523859304a590aef92a64cb0bd687eb414da177f069f826fc18021f5d047f826dc119e1767043f8346412061f650fba9172caee25d4518af99f847d0251d90fda8310410b6083d0fc485c6c11fa23fea2e5c7d74186a0ec506e28f46c3f5e0d2f256591cc4111a1fb5041e823f4d59617ef14448212412b6171b11ff5ab2ec68a5ec4a565c3aec1776171b074d82c6c3eb6175b17af8f35c2fde634504775932ec94a6914a265c37a43fd20819056a8a2a4aa960a7304b987bb418ba0d5304699eac43ed60bab13ba9394c4e524c0913d28350c863a0b5730f89c80286970bb905ab9e52aba97496d29145b52e10da449324b68f45aaa970cd5056a9db8c5151794bb21983514168a1745046282b542eaa08d5344585eb43f5a086d06369ba2c2ece0d2f069f87d743fc6678b29c5831bc175e17af2b859fe8c2fa25dd11044973141c6a0dd50bea8216c18b60df90b8d8226c180e0a07071d824142e0a1f5904a196da41079678b8fae87f8c19060a83074182efc76d20a7ea9c5c23fcae1660393fd199f141baa558b0438821faab170cf1042d85c6c11f61f5d04df821fc3eea0c8d043a87ed4ff9209c3041e5ba2e18021f5d0ff1822d4156a0d670617826bc3ebe0b5f04af821c42fa244e30fb88216c18b6171b044d87d6c18f6276906e682e4cfe39688b8fbf8337ceae60df5338587ebc1a5e1767047f9c8042efe470aab85c28d492a9670ba905833fa8e170de5068c9bfcc9b2a4d0b1e889c3843e1a16fb05bc8366c71025434a685cb15c4ac609db06ed85c6c11360b1b0bcd834ec173645290b8683434dc16175919085b82e18020c41065c836c4174233d105b88b23470a20989042289232a41708df2a0585c3c60221f2b06a9826ac4c22) (ReplayFast.packedGroup 6 0xaa7070393a5ce8666cfb04489759c4c856597840c9ab1a8b2f081905369ab1ab32f08c50fb39265e15aa5666b8cbc25b4832e7a96b0cbd1a9c199d4197846f87dfc1a1e0cff274bc7d9411ca599b22318dd5c99757a97be739666c2f4262e706fa87c442e2224f3040882c6c3e360c9b0b8d8226c1536085b051d82cec19b60c3b13b49f85cbe2e17070f9b9b85abe2f0bed04008237c9c2e0c810693820042f92177f270b82a441d22099104c39ab9c12065a9b2d0d825e41cf20d9906ec9ef9c2efe09f905c391e6c3f0e087126089f59c18897e17861f8229cdc2f7201270bc20042eba17e32c0b87b742e461f23056b85ffc139e1fb704f18240c2fd60c1b050d8354c19a60ed304a982fcc18e631deac0bc5dfcf3ce71e70feb8bf3c18ee09032d4d9686c12f20e7906cc83764e7ce0dc53df3c5f44686e5ee7074a8b59ae7cf177f04fc828dc3f3217993d738c9241c6e0d370762821c410aa0c44bcf3c20041d020bd7218d9bc52e3cf2e2f06879fb9c12060cfebf73d659c19fd5ee78bbf8244449e60811058d85c6c10b642c4bd73c5f643fb23048b573c37141d8a0b8723cd87e1ac5cf0d3f0fbf9dc9af9cf0be90bf487fa41afe54e6ba73d939cf58d54e7864f9139ac9cf17112ccd5139e3efe17c92ccd85e84b6ce171105889e98cccc6172905398354c3de65fd1367d831b418ba7563055f56d9ee14e1fd70b83831dc13ce1f3721b3c3174aa957d67862a8fd22bacf176705369351c7aaa75a4aab3c7b9cb3360a6d0bd09351ab2cf080105f690c6cb5365a1b0664823241cf20979066085c84b2360b80ab33c30043eba0d4505a285d143e8a08c5046a99e9c16320a99074c826641d0e081704fb8323c1cee0ba70bbb835dcf96a50673b938203aa0cf0df50f8885de4146a0de522a392e9c3f5a086d2a4e59e9e3f8e6a3b0bd099c9c2ecd6ba7b99d952ea974f0b0f39d3c5f1c8b4e0bb9066f9dd6cbb4f177f06638265c172e16df0bef9bd6a8b4f177f3f53834d4198e099705cb85b7c2fbe675b04a75fa9ef54e08c5399d82a9c160e0c170fcb91a9e3e22599abd53c337cd14e1fc7040085f242efe775b245d85bc43de209f10fab83b5c13ce5d230fd29d26c86360bd6b453c271c3f2e4a3ab853c7fa415aa1707045b87f5c166e0db7041b9b3eaee4f08df06879f16ace4f5ac706fa831b4ca4e5e27058c8321c2fce09f70bfb8223c131e0e77399d82c441bda0836b293c2f941a8e0c970f7b8247c133e1f9f07279ccec16220ded0b9b5789e119e0b113c139189c3fbe1eff2fe35189ef84e0d3504638365c17ee0e1f0f6f822dc1bda643abe13d7f1c103a0c270fab87c3c1d3e16df25e382edaf04f0c91058382a1c168e0cc7051385c9c3e0e0ded399d57f1ee78e55c70b788341c3fce0a9705cb8235c13ae0de725e3c37b4d07573c7859182c9c1dae0e8f0bcf85f7c2dfe087706f6920eaab8f175d0bf1936ccf58e6ec70b9187c8c12260d27056b85ffc3f6e5ed104f15bb1e2efe7a6333319caccd9660d0f33ad5eb1e15fe6e62ad63d70a4119d6ac786bf820042f925d47064082a0419220c8706a38349c1c020d293a12834cc166617330f99822cc1aa6175304698334c1da60d2b04d58352c19960aab0b759f51c1d8e08a72ccd96b841a4627591d1187d9453f57d479d858df82ba8f1f7f06879351e193e0d573a238237c928d454786f282e3c17da0836b4a3c234c8b6149478fe382a7c161e66472a5d9666ce4020c49067f827b4605e0d3eb323c5f24a5a24f9b04d5836ac17560d530ba98234c1a661f2b0595825cc40ee0d70ba23c5f24105208df0fe3823fc161e0cdf054f9811c3dda54bab023d3e1cc9760cff3ec383794e4014f87b2c3992ecb336498729c39761c1bfe699b05f682244176d5387bec382f3cb20e7c86bec3c2fb4f50d5d8785dc9aa1c2fae0bed04f690a1acb0f64bb2ccd92a1cfd0e568724c3c2ffc17da5ab33d43822442f6d7e8786ff82fb413da1f651d6b82edaad0f5a871ad7833fcf50f09ed326556a1e17726a87b431926ca950f17d705f6827b43eca4287996b8379af90f2d6b2f7d83b54e20e0ded040085f242fc62d6b2f7d9601c1daa0d33059985ccc3e6608b30f8a8354c2ea608d3066983b4c102647fb057985fcc1a1609ab06b5827ac15661fb3055585bac12ba1f69064e917ec16920a0104845641e2fc652d104c998782e20f17e3040983a4c192a72070b9987ccc116608d3066983b4c12560aab0b7582d74c00e0d22b903c5f2412e220eb2003833a44c1e095d28cd82aac19a60aeb15579a1f41c4558078be4825c441d60ce92b7d91feac00f260f0bf65001e2f9217e304b8833a412ba0aab066982bac533547fb8be482da419d2095d0455832ac1556175304698334c15661fb30f9982d241ae223cf0484517ee2fc652d107499d2c4555e0e230b7c8298c158669a31e0d57bee2f9208e905748d38c579d56fb8be48b5ac12ba0ed5045582aac162a17530669830cc3e664b092d14835c2d9f70de90ff48206419aa08df0fe487f8ce0f6757b050a82454192e0e671454829cc12e6579b06a98234c105e1f6b05d58371467922b39301289e949812089f0f8f8350c1d5e08712ed0535ee2f42599ababdc30043f920d571454829cc12e6579b06a98234c3de61f6b0fa982eac67922b3913d28348c98120d4306c1905c42f423c872ccd82e442f221f9104e38241c108e0bc70bc3833145e12085b062d85c6c11360d3b071d8d512e0f747bb0b7882c1c192e1f57066b83b5c182e09e706f29a18c84c547bb9454829cc12e60d53046987dac175666bb0ba383a5c173e085f072785cdc1cce0de505e282c4414be554b3d58898449ca61eed04f68227c7e521f1f0b8f820bc65226e2ab35ddf16c997637572ccd87c9c138e0ca706c38241c4c220bc526048fca4bda94cbb8f838bf3cb33554bb854f992eeeeb67c5b245d8271c81764b3aa45dd666c8176085704af95f6a817708912d9d9ececc4b61fff0beb82ffc1bfe0a3f33ad5ecee116e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1eed26d982fb43e221f3732529b45285af0c3f062f82f5ce4026ba6a66bd535c9af66ac6aa6bc7d9c134e0a6729009ce9ab1af0c4905ab9666c2f42775705a287d14118a0ad5046a99c9cb32d775786879e55c3e8e0a1f056f85b7c187e6d570fd6821b414da175f06af9c65c12cd6d57b67d9351cbb4e096704f685c441cbd7957a92b827fc18be0dff05eb8229c8cae6cfb2a5d9559c3dda171105888df3ca7420bcea32bc7eb410da0a6d04bf87efce32e1ee6a92bd7e5c14e274e70b8882c44d9667a6333319118cd3360b4f274b8240cff2e17ad0fd6821b4127e7a97071f5fe5ed9f65998afcbd3e5c8b2e1f66a7cbd4e5c18da0a6d1f628dd5c14ce0aa7070393a5c86ce5d66a9cbd965c14ce) (ReplayFast.packedGroup 2 0x54f82c3c3f8e0cdf0fbf9635ccfae1f4524cb9665cee4e6197059f59f5e87ae1fad0436829b42ece0b5705bf826fce32e087ea1ebdc29cee4e0d0f266b829c4c3ae08270bab82b7c167e301106db91a9c1956694706675875e2f8e17c90bf19666c85ae7ad70bf287f94143e78e1059b5eb5ee74e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 97, 106, 113, 125, 128, 193, 212, 215, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 84 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 125 ||| 2 ^ 128 ||| 2 ^ 193 ||| 2 ^ 212 ||| 2 ^ 215 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h125 : (2 ^ 125 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h84, h86, h97, h106, h113, h125, h128, h193, h212, h215, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b48 b53 b56 b62 b64 b96 b106 b107 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
