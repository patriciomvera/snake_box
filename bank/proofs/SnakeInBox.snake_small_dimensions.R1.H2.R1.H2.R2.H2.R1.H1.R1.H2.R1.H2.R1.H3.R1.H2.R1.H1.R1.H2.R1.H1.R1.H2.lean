import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(47,true,true),(7,false,false),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(7,false,false),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(51,false,true),(47,true,true),(7,false,false),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(51,false,false),(47,true,true),(7,false,false),(11,false,true),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ (s i == s 0) = false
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 2348867587))) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 13087318147))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159))) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740957888517) (leaf 42333143932933)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 95118293049477))) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 1171471))) (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))))) (.fork (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (leaf 1220629)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117))) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))) (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 30238650327047) (leaf 47832447049751)))))) (.fork (.fork (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782145159))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123317222723171364021371016))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (leaf 2080595979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550627475) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525))))) (.fork (.fork (.fork (leaf 121506840682651) (.fork (leaf 103914386186389) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (.fork (leaf 88521357615247) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 57727112241161) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 101716168319113)))) (.fork (.fork (leaf 128105521160357) (.fork (leaf 128104447385737) (leaf 128104984289417))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 24741897609229) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 132504104607919))) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 64324987412517) (leaf 33538661720085))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702322573461)))) (.fork (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 135802505322675))) (.fork (leaf 135801968418967) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605))) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184537)) (.fork (leaf 1531963) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))))) (.fork (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (leaf 12953575585)))))) (.fork (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124808731320451) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 112713432342661))) (.fork (leaf 117111478853765) (.fork (leaf 117111747289221) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630687883271))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 113812943986823)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 127007486173319))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 44535120453641) (leaf 44535120437257)))))) (.fork (.fork (.fork (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595131529) (leaf 137825513366366805143617672))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 59928820162629) (leaf 59929625501773))) (.fork (leaf 59928820162573) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (.fork (leaf 130305886871749) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 139035177109791426989342916))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991))) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861190) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 53331750412361) (leaf 53331750395977)))) (.fork (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178595533) (leaf 132505178595529))) (.fork (.fork (leaf 132505178579145) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327135158341))) (.fork (leaf 64327135158293) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785941) (leaf 134704470319253))))) (.fork (.fork (.fork (leaf 134704470204565) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 1761367)))) (.fork (.fork (leaf 52232641470535) (.fork (leaf 65427317907539) (leaf 52232641470487))) (.fork (.fork (leaf 65427317907527) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303))) (.fork (leaf 135804250415255) (.fork (leaf 118211661586583) (leaf 135804116164759)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348809))) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 53332287332425)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 119311441666201) (leaf 136903762043033)))))) (.fork (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 142662397308512430458568904))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (leaf 53332690001999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051153))))) (.fork (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332689952801) (leaf 53332555735073))) (.fork (leaf 70925010280529) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15369789635) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 65428391780451))))) (.fork (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 127008828350631))) (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (leaf 57731273269289)))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66527500509225) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 67627280851043) (leaf 67627146567723))) (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 1941613) (leaf 68726792429645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 132507057823949)))) (.fork (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (leaf 130307497500845) (.fork (leaf 1957999) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 140203907735759) (leaf 140203907735727))) (.fork (.fork (leaf 132507191861423) (leaf 132507192107241)) (.fork (leaf 141303419363561) (leaf 132507192074417)))))) (.fork (.fork (.fork (.fork (leaf 141303419347177) (.fork (leaf 132507057856721) (leaf 132507057856689))) (.fork (leaf 141303419314385) (.fork (leaf 132506789224625) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676557187077582389332))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (leaf 139104933028053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (leaf 140204310323383)))))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 136905641238745) (.fork (leaf 152334099125940578825207992) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8255332443)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816731))) (.fork (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (leaf 68727732084845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 70927023611969)) (.fork (leaf 70926889394241) (leaf 70926620958785)))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4342041))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (leaf 4325659))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007))))) (.fork (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4227409) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565))))) (.fork (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (leaf 4211043)))))) (.fork (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (leaf 4325755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4292989) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4424077))) (.fork (.fork (leaf 4505997) (leaf 4456847)) (.fork (leaf 4440469) (leaf 4407703)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4506021) (leaf 4407719))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4407723) (leaf 4489643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))))) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))) (.fork (leaf 4424125) (.fork (leaf 4456895) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4506057))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4522453))) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4538839) (.fork (leaf 4424153) (leaf 4473305))) (.fork (.fork (leaf 4424157) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424169))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14227767307) (leaf 14362001419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (leaf 9664225296)))))) (.fork (.fork (.fork (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 9664421904)))) (.fork (.fork (leaf 14698020880) (.fork (leaf 9664552976) (leaf 15771762704))) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616))))) (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1597459) (leaf 1597587)) (.fork (leaf 13422362643) (leaf 13422977096)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))) (.fork (.fork (leaf 11677319203) (leaf 12080021539)) (.fork (leaf 12214255651) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (.fork (leaf 1597475) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14362001443)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 16107462768))))) (.fork (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 12550733864) (leaf 11274838056))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 116559507521576) (leaf 117659019165736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 16308830248)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 117659287601196) (.fork (leaf 11543601196) (leaf 16308863020))) (.fork (leaf 98967723868206) (.fork (leaf 11677491246) (leaf 117659421818926)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080144436) (leaf 13087703092))) (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 117659824472116) (leaf 14698315828)))))) (.fork (.fork (.fork (.fork (leaf 12080472116) (.fork (leaf 136351522422836) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 12214755382)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13691805772) (leaf 14227767363)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 16309092424) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 116561923440716) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390)))) (.fork (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1925339) (leaf 16107044955))))) (.fork (.fork (.fork (leaf 16107921520) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16644923512))) (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 16643981427) (leaf 16644989048))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113) (.fork (leaf 9329221763) (leaf 9329238147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 37934023614467))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 110512261111943) (.fork (leaf 110512261111941) (leaf 14844279480323))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 80999653353768227677749252))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 119691183188128672001376388)) (.fork (leaf 96217938911367) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 29139004497941) (leaf 83418980840616371656237074))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 99516339626117)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832446984199) (leaf 84628054252200188107210772))) (.fork (leaf 119309428007063) (.fork (leaf 119307280490633) (leaf 119309428007061))))) (.fork (.fork (.fork (leaf 1946378259) (.fork (leaf 1812094987) (leaf 3959644179))) (.fork (leaf 6107127819) (.fork (leaf 10537361555) (leaf 14698127515)))) (.fork (.fork (leaf 10671579275) (.fork (leaf 14698143899) (leaf 14698111123))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 88521223397517) (leaf 86322065875085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 122606218076303))) (.fork (leaf 1335331) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 125906229502117) (.fork (leaf 127005875314855) (leaf 127548389367904913555996806))))) (.fork (.fork (.fork (leaf 57728185999397) (.fork (leaf 92919941079177) (leaf 101716168335497))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 1417261) (leaf 130304812884139))) (.fork (.fork (leaf 130303739076749) (leaf 25841409253391)) (.fork (leaf 131403384971431) (leaf 131404458746027)))))) (.fork (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 129968307051481475121987726) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 93091568007182266614972436) (leaf 134702859460787)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131781917195878797998850196))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104703966975552176150) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 135801968418983) (.fork (leaf 135801968320663) (leaf 35737953558581))) (.fork (leaf 106115288719529) (.fork (leaf 136902151184565) (leaf 136902151184553)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001260109979) (leaf 1597507))) (.fork (.fork (leaf 54430859288579) (leaf 124807926014083)) (.fork (leaf 97926681115941660810297348) (leaf 125907840344261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992707948676) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 127008023060679) (leaf 127007083520135))) (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 51132727140421)))) (.fork (.fork (leaf 51132727140365) (.fork (leaf 100344827939109294114947084) (leaf 121509793849541))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 139034586759936223286427788) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (.fork (leaf 131405666967751) (leaf 131406606508239))) (.fork (leaf 122609573945487) (.fork (leaf 122609439695047) (leaf 113813078204559)))) (.fork (.fork (leaf 139639123456720932223631502) (.fork (leaf 64327672045651) (leaf 46734814781461))) (.fork (leaf 134705007206611) (.fork (leaf 134704470319301) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 119311441764553) (leaf 136903762026697))) (.fork (leaf 136903761928345) (.fork (leaf 143871470702081848601313436) (leaf 144476007398866557538582686)))) (.fork (.fork (leaf 70925010329693) (.fork (leaf 15504023779) (leaf 15772442787))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 57731139264549) (leaf 130307497681093))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 146289027247455171178430628) (leaf 57731273482279))) (.fork (leaf 61029808365639) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 108807751488355205487820840) (leaf 1925227))))) (.fork (.fork (.fork (leaf 138004481728715) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (leaf 139104127590605) (.fork (leaf 148707174039094307952623788) (leaf 69826438291535)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 132507192107185) (leaf 149916247450678124873580752))) (.fork (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (.fork (leaf 138005152948451) (leaf 138005018599603))) (.fork (leaf 68727329169461) (.fork (leaf 134705544077493) (leaf 151124878140404171691163828)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 69826975162455) (leaf 113039213253971786519461942))) (.fork (leaf 136905775440087) (.fork (leaf 135805189939383) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 66528440393833) (.fork (leaf 136905775554777) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 8255332459)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 68727731888189) (leaf 141304224768245))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (.fork (leaf 139105067180253) (leaf 141304358985975))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 2105473) (leaf 4309251))) (.fork (leaf 4243717) (.fork (leaf 4276489) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4292877) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4358465) (.fork (leaf 4276549) (leaf 4309323)))) (.fork (.fork (leaf 4292941) (.fork (leaf 4260175) (leaf 4342113))) (.fork (.fork (leaf 4227429) (leaf 4260199)) (.fork (leaf 4227433) (leaf 4276597)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (.fork (leaf 4505993) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456855)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4440491))))) (.fork (.fork (.fork (leaf 4522421) (.fork (leaf 4473271) (leaf 4522423))) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4538825) (leaf 4489677))) (.fork (.fork (leaf 4489679) (leaf 4473299)) (.fork (leaf 4522457) (leaf 4440541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4440549) (.fork (leaf 4506085) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4506087) (leaf 4424173))) (.fork (leaf 4440557) (.fork (leaf 4440565) (leaf 4522489))))) (.fork (.fork (.fork (leaf 1335435) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 1138795))) (.fork (.fork (leaf 1925259) (leaf 1990795)) (.fork (leaf 286739) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1204291) (.fork (leaf 13690830867) (leaf 14362501206)))) (.fork (.fork (leaf 1204331) (.fork (leaf 16643981331) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 14228414548))) (.fork (leaf 1794211) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 1990819) (.fork (leaf 112161460944936) (leaf 136350717116456))) (.fork (.fork (leaf 12550766636) (leaf 14698250284)) (.fork (leaf 11543666732) (leaf 11677884462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550832180) (.fork (leaf 12080341044) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566)))) (.fork (.fork (leaf 112162400469046) (.fork (leaf 12214558774) (leaf 14698332214))) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 14228611156) (.fork (leaf 14362828886) (leaf 876603))) (.fork (leaf 1532011) (.fork (leaf 1794115) (leaf 117661435084876)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (.fork (leaf 131955086458956) (leaf 16309125196)) (.fork (leaf 117661971955796) (leaf 15772319828)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 16107044971) (.fork (leaf 39193231434) (leaf 39327498320))) (.fork (.fork (leaf 39461732434) (leaf 39595999320)) (.fork (leaf 39998783592) (leaf 40133034092))))) (.fork (.fork (.fork (leaf 40401535092) (.fork (leaf 5866057) (leaf 48861127243))) (.fork (leaf 49666531917) (.fork (leaf 50471936591) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (.fork (leaf 52619682389) (leaf 6505233))) (.fork (.fork (leaf 6431319) (leaf 6587163)) (.fork (leaf 6595163) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨extraU0, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩, ⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩, ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 11 (by decide)), (sz.scIncC 12 1 (by decide))⟩⟩, ⟨(sz.scIncC 13 2 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨⟨(sz.scCapC 18 (by decide)), (sz.scPropC 19 4 (by decide))⟩, ⟨(sz.scCapC 20 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4c1f8d07c685e301e361b8c0b8d01c687630363702c60cc68263403183d1b0746034686a341518051bc3918191a048d0c460446c01183e1a0f0d0b860386e1b0c0b0d0186874303436050c190d0486804307837c1c180c1a1a0d05060106c3818181a040d0c060406e000c1ff507fa85fd01fd61bf40bf501fa877d037d7817d067d413ea01f41ef583bd05bd40dea1af40af5c05e839ea0cf5027a0c7ac11e801ea1f740f75f85dd01dd436ea0b740375875d035d40aea19740975c02e83cea0e75033a0d3ac14e804ea1c75063a023af0c3a043a801d43f681f6b0bda03da86ed41768076b876d036d40b6a19b409b5806d07ad41d680d6be1ab40ab5015a872d032d604b418b5045a802d07cd7079a0b9a81cd43668166b019a0e9a834d40a68326bc1268026a1e35071a031ac3468146a02350e1a061ae04341835041a800d07f560fd417d503ea0deafe0bd403d50eea83750175619d409d500ea87b503b57036a0d6a82b5405a839ab066a026a8635411a801abc3ea81eaa175503aa0daac16a806aa1d5506aa02aae1954095500aa87950395606541a55052a809507157c18a808aa1855042a002ac3f281f2a179503ca0dcae0b9403950eca8365016561994099500ca87a503a5781a506a54152a02941c95832501254312a08940095c3e281e2a1715038a0d8ac1628062a1d140d15f814506454122a01141e15838501854342a0a140215c3828182a04150c0a040ac00283fca0fe50bf203f2f0df205f280f943bc81bcb02f20cf28279403c83dcb83b901b9435ca0ae402e587390339409c831cbe08e400e50fb283d905d9607641b6505b280d90759706b202b28659412c802cb0f3207328199434c814cbc04c838ca0c6502320c32c10c800ca1fa507d20bd2e07a41ba505d280e9076960da405a50cd204d2ff00d20f5283a940d48354b05520152872941948094b862902294014a1f240f2585c901c94364a0b240325e1d240d25029286490249601241e25071281890689705120112870941848084b0c120412800943f881f8be17c407c50de282f100f161dc40dc502e286710271700e20f6283b140d88358b05620162873141988098bc3188118a00c50fa207a2c2e880e8a1b4505a201a2e1d440d4502a286510251601441e4507220322fc3488148a02450e220622c0888308a084500220fc2e0f84178503c286e102e1603841d8506c28161066178261006143d0a0e84068586a102a14050a1c840c85c0908310a088500420f82c1e082e0a07041b05f05820182874141a080a0b0c820482804143c081c0b818106814140a02041c05830101014300a08040005e1ff80ff90bfc81fe06fe60bf803f90efc837e017e70cfc04fc807e43df01df30b7c037c86be02be7f017c0e7c833e409f031f3047c007c87de41ef02ef381de06de416f203781d79835e015e432f209780179e1e780e79033c869e029e602781c79063c811e061e7043c003c87ee41f702f7303dc0ddc82ee00ee7c3b701b7205b90cdc04dcc03703d720eb9035c0d5ce0ab802b90e5c832e012e618b808b9005c87ce03ce785ce01ce436720b380339874e034e40a7219380939c02703c720e39031c0d1cc147004721c380c39f810e060e4107200381fd983f605f640fb21bd80bd9c07b03bb20dd902ec0cecc13b003b21ed9076c036cf0d6c056c80b6439b019b3026c0c6c8236401b03eb383d605d640eb21b580b5980d6075641ab00ab3e1958095900ac87960396606581a59052c809607167062c022c8616410b000b30fcc07cc85e640f303733c173007321d9906cc02ccc3330133201990f4c074ce06981a99054c80a6072660c9804990c4c044cff802607c641e321718071986c602c6406321d180d19c0a3032320919008c0f0cc1c300c321a19050c010cf0e0c060c8106430301033000c0ff483fa42fd00fd386fa02fa407d21de80de9817a067a413d201e81ee9f0774037486ba415d005d30e740674813a431d011d3803a07da41ed21768076986da02da406d21d680d69e0568196904b4805a079a60e6806690d34829a009a70e340634811a430d010d300340fd483ea05ea7e07a81ba905d480ea076a60da805a90cd4826a006a70f54075481aa43550155301540e54832a409503153c115001521f2907940b94c0e5036520b2901940e94e0d2805290c94824a004a61e280e2903140d14f828a008a438520c280429860a020a400521fc80fc9c2f900f921bc905e401e4c3b901b9205c90ce404e4f00e40f6483b240d90359305640164873241990099386320232401921f480f4985d201d2436901693f80d2075241a92054819498252005243c920e480649c3490149202490e240624c08903092084900240fc4f07c40bc481e243710171301c40ec4836240b1033138262006243d120e88068986a202a2405121c880c89f02440c448222401103e1307840b8481c243610161380c2074241a12050819098242004243c120e080609e1a080a090104870203026040818090404800207fc707f80bf881fc437e017e301f80ef8837c017c7e19f009f100f887bc03bc616f006f10d7882bc00bc70e780678813c431e011e300780fb883dc42ee00ee3c36e016e203710eb806b8c0ae032e2097100b80f38e0e7006710d38829c009c61c700c7102380c38f821c001c43f620fb017b181ec06ec4176203b01db1c1b600b6219b104d800d8c3d601d6206b10d580558f01580e58832c4096031630458005887cc41e602e6381cc06cc4166203301d31834c014c432601263fc02603c620e3103180d18c146004621c3106180218e18300831001887f403f4617d007d10de882f400f478774037440ba219d009d1807407b441da206d01ad1c15a005a21cd106680268c31a011a200d10fa807a8f85d401d4436a20b5003518754035440aa219500951c02a03ca20e5103280d28c14a004a21c5106280228f0c280428801443f201f230bc803c886e44172007238764036440b2219900991806407a441d200d23f0d48054880a443920192302480c488224401203e2383c405c440e221b100b1180c4074441a2205101911e091001110f088384018461a100a11010887040304702080c088204400203fc307f00bf081f806f87c17c007c21de106f002f0c33c013c201e10f700770e06e01ae1057080b8073860ce004e10c7082380038787d803d842ec207601b6182d800d843ac20d600561c32c012c201610f300730c0cc034c20a600261fc38c018c204610c300430c00c03f420fa10bd003d0e1ba00ba101d087680368605a019a104d0806807a8783a801a8435420aa002a1872803284094218a008a1c01403e420f210b900390c3640164203201d21f0690029086484124002430f10071081884344014438088070841842042018218208000843f820fc017c1e07c01bc105e080f0077060dc005c10ce08270007070f60076081b043580158301600e60833001307e18c008c1006087d003d06174007410da082d000d070ea006a0815043280128300a00f20839040c803483c148004821c4106200220c3080108200410fc007c0e178007810dc082e000e061d800d8102c00cc0f8260006043d020e80068186a002a0405021c800c81c09003102088100400f80c1e002e0207010d800580f01800e80834040a00320304800080878041c000c0386800280404021c000c0181000600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe150b4049b26142a1ffd051a4ab261c4a0c670b33822ec3d7608c70f7d8e326630209e49464c5d7417a60bbd0b598384a5e9317e7050b822ec17760b7b06fd8c60412e13d498fb88374c1b36179b05f98302c2d36178b041d8b9261aba095d0b7682bb460412a498ff9879aa649336890512489263fe60c5a9e24c2d742fb63f89041d49126113a1f729c24c31dc165a1e769824c300416c220089fc4c2fcc18160acb0bcd85f7457130c0311444ce2610021f710638821c43ca209511e444e6263ec6172894c4c5f143fb131898bb683222431316690b404fa26153a0d231cf04da262d0a08589344c27c410661f851944c5b143f492289871482c62791316810718827c269130999042c4922615da0ab29c44c200416ba0dc9138448226181609da9f84c28941ac60985055949c2610020b5d04e4830643c9d23098478838942e0a0bd104f2825c4188a3bc09884c24cc42130a3d10488205a5c130b4104b887c841b013a098406859d254130c01071282f4c114217211298837641a460d990f22824ca4013096106c04ffc6198634d097f8c2d9c2ece1f67045d82aec3d760afb0bfd87dec6be308f106e88bbc4156217f104088fbc617da0c889778c38941ae208e50f384ebc654e2169a9578c30042eba0ad704878357c3d9e08bf055f87abc16060a8305b08e0025ee30ac304994ddc6149a084d0f598244a56e31f3b0b5d822ec3d760b7b0f7d887824ae308a906c04e5c63e26083294b8c28941ba61f45059887e943f12098510104e9c650623e009538c27c417e60d8a9138c30043d8209c104bc4d1c61c4a170519088bac250e30def0fe4835ba40e308f105e9824cc3ca608130bd985fb42fe20ab10f3882e34145935b18fe38209c117609bb0f9d82bec11f62eb198c08b2c26d631f3b0b5d822ec3d760b7b0f7d8c60416e12cb18600823c416e21771055887ac42fe20ad106c04bcc63dce344116f049cc61b3617dc9d98c20ec7ec12b3185a88242266631e450f2c48cc617a6172305618c4c412652531860085c8411421fd89898c227419e9213186008389417a60b23049182e6412660ded0f228d44460221e5905a082ea2706308bb06334a0c614ce1667055d87aec164e0c27059a82bd277a30b5d0f34829f416f21753055c828626ba3093304918368a73a30bf30bed8fd8263a31f890b62820ca7da31faf0fe48287a6da308f10712821243c9209e49968c23c41c4a0b0904448279269a309330f5d8205a71a31eb7061c85ada61a30a2506f98202c17e60c0b0bd5820ec4d212b5186008299c12ce0abb05dd82e1c1b76365106c04a5462d861e5898a8c29ec120e1e8704888ae426ca30c010bec85a8417b12a51856585b2c17e61ff30695822ac48a3173904dc4e14617e617aa9428c5a0417e60df29028c26143f493f9184198be465b82169a9bc8c289410d2174516c84ae462eba165906ac85ef417512d91851285a143f920c1914c8c2b2c3d960bf3060585f6c10d626919fb087e92752308ab0ff985b2a652308f105b885dc42d620cb10f688ee842fe12891844285c141c3d20918f5d8599a7e2317f90ba287e926e230bcb05158d042762308010fd0829842d012311871287b945b023c009a88c389415861e4506ac4a446100628109888c7a541ba2084c9f08c30042ee20b71056885ac41b012a118bc9828f264230c01047887e4410a20d709a08c7a6411b12411845d87ac45301281185fe85f7260230a130bd948046144a0cc50562886826fc30d850fd249f863fe6082a9df0c2aec122e17b299f0c30a42fb923e1857b832b42ced2de185f3895046d8125e18bf685eca73c30d930fb94a78610d61fa498f0cf104180121e198c08b28460812ee18fb8893841ba526e18f218798c15652ae184298288c3ee522e18bc282aca79c3080105ae85f94121924e18476833b44d4128e1869885a0261c30e25069c82ada7ec30a2506e9823cc19e608329db0c30042eba0ca90454828f411d20d809ab0c2d741ba616dd0f6e820ca62c31f3b045d831ea7cc31f710638821c41812098904f84a9863ee20dd3058e8347458c309f10f76820ca48c308831c30c240c1479286186008f8042ec228009fd0c599c514237a18f5d87bec63013ba1860082bec3df608bb0f5d82dec2d7617711cd0c37441b0129a1848e8387443431f7106e985bb415da26a184f8820cc1096090b051d48a862e663ca18639820ca594308f105b885dc4116234809450c300411e20c670b338259c11761ebb05dd82dec3df60dbb05b885dc43da20dd11c90c5fc411620d809890c36cc1a892121845d82d9a7c431f7106e9825ac16d60bf306058362c2fb6099b1fe08357412ba38218676823b4604309f11010c5c7410653fc18fb88289411920cc904f84ef06156217f095e0c7db41aba0ab5118087a6a5b830bf30bed4d70614160dda92e0c306c3fe61e9a94e0c302c133531c18600823c413a216d115c04db06180208f10f7382f9c11760bbb0f9d82bec19f633409260c300411e20c670b338259c11761ebb05dd82dec3df60dbb19a0c2dc42ee20d8105588da026a8308bb0bf34950617761eb11a804a5061c4a1749041682194171a17b29b20c3894104a0a9d0ba44a906193a17489920c24cc3dc60a3c9e20c35842ec20d809a20c22ec15f631809c20c7e9450830cc504f84c106180208f105b885dc415621ed106e88ae062fe20d810f7d87aec2d752d818bf389a0411760ab114c0c2dec16e131818478838942d921ec90bf84da0615a217f09340c23c42fce0a17045d82eec16f60dfb12404d2063da217f09240c5fc43da217709440c374c1c3617db0fa68bc061c3a08329b80cac042cb927018ff98306c2d192b018476820ca66030c0b050d48c063fe616ea9e80c247413e12d01865885fc26a030cfb05b849406144a16850fe48296262030a25051c898027c03175d06418340c14792601851285d1410d208d89900c7da41b012201860585e2a78030e2505e985bcc3de609329c00c28f450030d8104b382eec1b75) (ReplayFast.packedGroup 6 0x2355851287ffc12ba097306ba824943fea0db90646820d27cab0a2505ae85f741c521f850fd282b14118a0d689e2ac2d742cba27950bee838a4157a0d8d054682344121a0b4d043849e56144a0b5d06e987d743cd20a690b948fa543ce60e1d0fd28f3842d721e8c9f4ac28941ba608330f6288142752b0b631cc44aa5619a60b63139248a5616ba37a51f8a82fcc159616db068c8234c2efa2b449f8ac374c1be60d8b05f58366c2fb63de51a8a8334c4eca36689a8ac200416ba1edb04ed8376c3fe60c0b05058306c133609cb0bb58597416320d191ff285a0412d20b210bee82af4106a3cc49ff2c20041ba61e4106a085a341b1a090d04b18bc027bcb08010fb88289416ba0dd30676823b413e208330b6289d943db609db06ed87fcc18160a0b04d5821ac13961fa5058c834643f0a0e2917b2c28a44fb217dc93b2c234c16262b4495b2c28941ba60e2f1c4482b2c2d961ecb04e582fcc3fe60c0b050585f6c1356086b04cd8376c11a60cd304b187d8c6f8934658fb88289419da08ed1b4c827c46ac216c5196c4de9610021f71051282d741ba60de50bf287f7c16020cdd139285b6c3db609db06ed82fcc3fe60c0b05058362c2fb6174b060d821ac13960b190b9487d8c131a0a8d060485ae411da3c449392c28941ba608d306698258c3ec632250b9482c64159616cb0f6582fcc3fe60c0b0bed826ac10d6099b1be24c896144a0dd305a585d2c3e960bf30ff98302c2fb61fab0f4d836ac6f8b08330539831cc3f4a165d067687e127b8b0abd04948d716106a0b210b404e71610021f710512859743d1a0a8d04a085ca42ea216b904f885e243f493cc59d828ad142db609db06ed82fcc18160a0b04cd8272c16320d191a228e662568b1f71051282d741ba60cd311fc82d8c12c61f63067685f741b36179b05f98302c3d5617ab0bc5820ec4d113c4584f88ca2410653445840082d741ba61fff0b6d87b6c13b60bdb05f987fcc1816090b06f98362c11d61eeb05f58386c1b360d5b04458306c1bd6098b19c4824d42fba1ff5071482d8c157a0929149c85a04121a0e21063482c8412420a1d06ba8d8a42d993b058fb882d743eda23f90b6d87b6c1bb60bdb1db482fcc3fe60a0b0485837d41be60d8b04758366c111616eb060d8272c13163389069a85f7416320e2905b182af43e7a092906c6826d4101208d091fcc2d741ba608d3066982d8c12c617dd06cd85e6c17e60c0b0b4d820ec7942165c957cc2d7472f216dd0f6e883e469f309cb13bc8282c12c60ddb0669483e616ba0d191c1c85df45b91277986e982b2c13960bf3050585f6c1bb6083305898234a72f30b7713dc4a5e610aa0c3498bcc248c3ee5217993f085b2a7cf31efb173cc7aec2cce3e00933cc7db42fea0d5c953cc26c41b5a231904fc822ec1a8e0b7b055d832ec2df631e11a384fee61b760bbb04b38f8024f7308010fb88289416ba0dd31f1c82c641a3208291a9c82fcc2f56169b0b6d8c66411a60cd30bee8258c1736179b042d87fcc1816090b04a585e2c10760e0b041985a0414e60c730490838843f4a165d0fc48382413e1353985ae8366c11ee17dc949cc2a34131a0ced04684f8e616ba0acb04e582fcc14160d9b06ed8c6642fb93c3985b1830a468730cd3102c82c6270733fd904004a0e610b6168104858382a7fb30b19068c820a44fb309690b404ef6616fa083495ecc2fcc18160d9b0f658276c2fba0d191cecc5df411a529d98b2e85f7443b32ee90b4d4fb667532175c976cc98a42cb936d99d6c8794c3f993ad985d8820b255b328510b6d4cb661ba617db069d825cc106534d9841d85a0471b30c0b04054a366158a0832986cc28942d6e1639055b4bd662fc616789bacc378c2f6527598419838742cb92b598478821d418ea1f091d2c4b5661246089d0f7a4956618020b670bb3822ec15761f3b04c38a4641b0126598bba85d2274b30bd30f4e87acc103922598f5482d6278b30a1106444b1662eba0bd304918388c6211285984d087bd260b31e610b40481666b8209ca9fccc27b41ab92f9985058272a6f330a111f7849e661ab23c011aa087a1a673308bb062348e661bda30109eccc2d741ba61fa30486496662d360d5c9cccc35746d32095c98ccc2d741ba60ba30bd187d4a6d330ced0476898a275333f19051e4aa6679320c35170c828d27933096b05b582fcc18160d8b04cd8e06261330a910b7487f627e330c670b33822ec3d760b67040b8f0041b452319871285e1c128e09f906fc824143e7129198b548304416b121198fec82a441b012e198400831c410e20941069085a0264330c0b04cd825727833175d06d18f004150621089c0cc9da41ab9281986cc8d942603308010bfa887227fd30a390b1c859ba6fd31f410b2c49fa651d20c009df4c25243ee52be98bae85e0c147a383106b34b7a6144a1e850b7683784121129e98ffa8257263d3170704a3837a413f12ee985f98366a6dd317390f5c49ba610020941064a4aba617ea1f95061a48ba6192a08349e74c30041c4a16f90f7c8271451d308a106f44c3a61c4a0c450fe8825e25ed30bd31e008d7424ed33e6104ae4eda62db625a904ed4cda61ba61f6d06ae85a6c13360bf3060585f6c13b6216984698334c5cd30b131b34c258c1065266985b88f8445a012a69850e879543e99226985bd87bec102e16711e00824cc19620bc50bf88311455912fa9846a838b26f53080105ae8f5246d520de505f285f5412d60b6b12d4c2fcc1816099b06ae825747d5316ed0576898a26d530a2505ae822dc6a520d5d04ae87db42dda0aed131482fcc12d61f5b0b6d89b242fba0dfd051a830d41c2a0b7d1de482d4c180a16e29a94c200416ba169b04cd82fcc18160df305b58e7226c5308730411498a63ee20dd306c585f6c6041222985e28279278530dd304b582dac48530bf3060585f6c13360d5d04ae82bb45e0137c986ae8a68412b93bc9840082d742caa0b7d0b408b72611a60df312e4c2fcc2db539c9936485f741bfa21c9861a828d42caa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdcb05018b63417e61ff306058282c1216166b0bed829ac13360ddb0fb58325419a608d3041a835542e26174d041985ccc2cb93c43847b8b10e5b060af69a21c7dc4144a0dd304ce833b411da31d104f84be0e45c20a249bc1c7dc4144a0dd30419827b414e60e090fd24b60e10020b5d05018b63444063a03124182c641a320cbd04948334c2db60ddb05f98282c1be6176b1ae24920e3ee20a2506e982b2c2d961ecb04e582fcc3fe60c0b050585f6c2e36086b04cd8376c19a608d30f31820cc18e60a730b2e87e941c1209ec9d01c2d74157a08bd1a1c4880e16ba3c0d117e8346443fa2ffd04b48f6f42fba2ee906354bff610020b5d14be85a041be60e0b05f98242c18d616db042d8325411a63bd90bee487f616ba096b0bb582fcc14160d9b06ed8e7642fb922fd8fb8828941ba60acb0f658272c7c720bf306058282c4ef2089b04358376c2fa60cd319e68f5f63e6617330fd28597472fb17890f8e4a5f616ba2a7d058c8272c7c720a0b0bbe8376c11a52a7d840082d7414520d41041a87df42fba0d9b05cd82fcc3fe61f5b0b6d879ac19a608d306aa85b8c2e9a2a2c9edec200414020b211174496f64cf21f6d060a89c043d3521bd933c8970479b92ebd84008280c19a63e39068c8376c16420a0b0bb5830d2697b1795050e87d32717b09a5145ec28942e4a0aa51fb08de342fb6083b05f98302c12d6179b12ee4f4f6175a1e76969ec200414020d15051a85f542ffa29ad06aa8a9241735363d86f98202c17e60c0b0b4d888f610763c3d86ae8b67412b9343d8bed8266c6fb9383d86cd85e6c17e60c0b0b4d8bf76107637dd86ae825743ee20dd3070e8247458c13ddd8712878e43d6d35dd850282bda4bbb0b5d14d68aeb41a320c351f6ec7df42fb92edd8fb882e24112126dd97ae8c9b442da169b17748a57279bb0c1510d64b3763f9232489a6ec5d7410fa0d949c6ec330c3fda1674986ec28942e8a332c9faecf6745ebb2b9d14d68a57446ba0d8b1aae8bc7246bb379d112e85f6c6abb0e1505f9825ac1469295d85ae85a6c13360bf30605837cc16d63a5d980c828d4142a17dc912ec20046f3a17db041d82fcc18160acb0635825ac1016259d0b404de763ee20dd31fb08b922573b179b1ea488e7618163b309ecec203414ed2d9d8fb88e0841ba5259d840087dc4144a0b5d06e9828d4186a16550590834641c3209a5055e825741aba17dd0bcd8f52418160c95041d8e0827e3b171d04f84bc7610020b5d06c585e2c17e60c0b0565825ac1016179b0b408a6b4146a0c350b2a82c8450d92e1d8400883b442da27ed160e897b41b16381d0bc54b076100217db041d8e07617e60c0b04b58202c2f36168114d68a5e24fdb3aed12f685f6c10760bf30605825ac2f3629ec92f6cfd847dda0d5c94f6ca6b46dda21ed858a828d27ddb3f611530825726ddb0b5d14d68e6b275db0b5d06c585e2c17e60c0b04b585e6c535a0a35157482c542fb920ed840082d742d36099b05f98302c1be60d9b05b58a6b4146a0c3515748215452db17dd058a85a0242db1f7106e9829b42cda0a5c9336c242413e13a6d9bc682c6254db0db90b944c9b63ee20dd30536859b414fe0a5d10ec8a6b250db17dd055e8386240db0e0d0fa64feb6144a0af31ad687e94775b385106cd4aeb616ba0acb04b582c64157a0a349ad6ca44416b925ad94d6828d2735b2ae90bee4a6b67d5a0b5c98d6c2e646a2121ad8fb682a327d5b0c030bfe85f726d5b0c690b4049ab6192e1f3718f04aab6105e0e2f1bc68e222795b175d05e982e4c2f2632409c56c7ffc3eed28ad84008346416321669051485a026e5b0885071249cb6126208709d96c5cc4123a0ccc9996c21a419b1232d85ae85f6c10760bf3060582b2c2f3628cd068c82c6418ae0a6919f0498b6519a3a2d8605821aa545b0b5d06e985ccc3cc629d89616c20043ee216db05ed82fcc12160df306c58262c13e20c7104388af362ca228e099e6c2d741ba60acb04e582fcc14160d9b0bed8376c10660cd304698798c4d9b08930bee4eb3616320c29040082d7416320d190414829a418d23f8c9466c202c3d96179b058c830a44f19374d8bae8f8042dfa0a6704f482aec3e0d3d4d8bae82f4c449a09331f008348c14ce1667055d87aec2dfa1f0705c382a1c50320be89126cb9e4102d3c4d9f008299c2cce0abb0f5d82e1c150e0d9917c64fe36507217dc97c6c348c17b1378d94c8828924f1b0b5d1c1c85f72571b3e01063b4ce36120e0c4706d4825e25b1b0801051282d741ba61fff133a8f0e452ea360d04e482f243d2e0d011c4482b2c2d961ecb04e582fcc3fe60c0b050585f6c1a16082b04ad821ac13360ddb04698334c12c608330539831cc3f4a165d06c287db42e8617e1062c4d8362e6e240c9306c5f741066179b0605820ea441b0d6114304f03616ba169b15ec8266a481b1fb714fa4e036144a16db04ed82fcc1816262904358df824feb37e104f84efd63ee20a2506e985e242d8a3f910b2e4d7d63ffe39f492fac330c2f6539f58b8887fd253eb3ef51a7c8225c41f13ef5840087dc416ba0dd31f1c85f741a320d9b05cd85e6c17e61ff3060585b6c19960e2b041d8234c19a609630419829cc10e61f1313dc82b842dc217010b6c835a252eb0b5d06ee82f742c6e1f8f0f6e89ee24ceb2b65047b8a9d610021f71051282d741ba627350540836441722179104808aa542db61edb06ed82fcc3fe60a0b06cd85f6c1a76174b0455829ac183609cb0bb582c641a323a9504c687a34157a08ed0fb685f742e520833044a87df42efa0d7d06dc830d4124a099d04b949cd610021f71051282d741ba62295044082b843dc20e010b8082bc42de22a950b6d87b6c13b60ddb05ed82fcc3fe60c0b05058242c11960d2b05d587bac17d60d9b0bed834ec1116174b0455826ac14d60c1b0435837ac133609cb0bb58262c16320d191d4a8f15411da1f6d04198f9543eba1f7d0bbe879a41afa17290b9c88d54133a1e73070e830d43f4a3ce1044a85ae41319) (ReplayFast.packedGroup 6 0xe250bae8ec8c6c75273b871285d74198608c3162c8240c50d60a3d05e282e4c14ce2ac9055d87c5c7fb52e3b84818c88a6c770883051e884cc18ce0a45045d827941c2e0dc5185985fc270770e2504f982bda60771fb705bb8b56a7fb708f1071282194188a1f730b4e85fc267b7080106f9828ac2d020c69056c4976e15f60dfb045d82eec16ce0e17050b88e645ed126db85b38285c5ed12adb850f8fb4459ba2179058c4b36e11e20e2505b385d9c11760abb057d8321c130e17f105cc859141ab12b5b85cc85fc42d0e09bb04fd4b56e176e173705128866c2e4a0aa504bb8b96a7cb7164505ac4b96e555a08f71d2d4996e3f6a16f49d2dcfd846f1a30d10bed820ec18760bf306058282c1696096b0bcd8a6b416320d19044b8ee6e16ba28cd1ccd8d66c2fba23c30b944d66e10023dc505ae4e66e10023c49051489f6243370cb7043b8886a5d370dd3114d827b4569608b304cc8b37245371f7105128374c3dda0a09041987e64158a0998904dc2f441c4a09f30ff187eb4149a0ca7055385a9c3d4e08bb055d826ec177617870bbd8279c160e1e4704b88274c1b521e79047c822e244371fff137587dda5837179b14d68a332483708f105338599c15761ebb0f838351c3df60de90bf8832c413f133eb8b4287e9247d72a751e1c8abe25bd70e2504f2859e43ef208b894f5c7bec2fe131eb8fb887a241b1217891a21859724dd7089704bb828941c4a175d05e98bb0c13e63a4b0532835943c7209391eee833dc2eee0d770bdb823dc14ee08b70b5b8240c7a5609b717d583614170a204b0fd98cb2c2eda286b1635824cc1bc617b315f18385a58d7175d040b87aec2cce3ec29435c5d7417a608c306618c4225f571f711a918ad2c1b6e0cf11ed5834cc4d553dab85128374c584629ad06cd85e6c17e60c0b0bd5820ec51b21fa49355c5d7417a609fd14668b08c18161eed04cd85974183a08a30441828f414ce1667055d87aec3e2e0817049988cae17261f729e95c7dc4144a0dd30fff87f242d0a379115a5833c460560c0314d68366c3f360bf3050587cac3cb621cb0b9585d0c166624509815c7dc41ba628cd1d668b08c18160acb0b658a94418560bf30ff982ccc14b20d2b0455820246dd121cb851282b2c3f9617ab060c8b3743eb21fa49965ca32c535a28cd16118302c2e3a099b0b2e4a32e3ee20d9b0bcd82fcc1816169b0bc58fc742cb92b4b8fb882894729629ad14668eb3418163a229ca5c7dc4144a0d9b0bcd82fcc181617ab0bc58e10274970cf70bbb8325c3e6e0d770bdb823dc14ee08b71b968240c4715204b85128374c170a0833041d88cb457170c0b0bcd8a6b247170e2519118ec8c46e6370b05b2821945a660883071285d74147a0a670b338799c15761ebb04dd8281c3e2e0817042387ce413fa084511b1898b42d6d370b8fb8823c4144a0e250bae8374c11060a3d06338299c2cce1e67045d82aec3d7609bb0f438311c1c2e1f1705438205c108e08b90f9c827f441e616430b6185c8c2d6e20a3146687ecc178a0b930605827943ee6178b0be5830ac1336083b060e85a741066165d0bf882e143dda08ed06848c6cc13e21677066287f8c133209790be48216241e708f10712884cc1bc617b30ff68adce2fe20dc5156448dce1c4a333305a282194110608f1071285d7417a60a3d06338599c11761ebb0f438385c150e081704fe8c6cc2fe20a8906e285f14104a0db70f5b824cc4146086906998270c1a322c23056582fcc17960a2b0f4c8336263670a2506e982f4c5e6616b714668302c10d6083b0fd285a14170a09b7041987ecc126630b386618378c3fda17b29799c5b0c14220d591f6c82c8c1731333387128f54c71922d33871282a147c6616c30f228220c42672c591f6c4f8ce180208f10512838942eba0bd30b5b8220c147a0c6705338599c11760abb0f5d85d1c16ce17c7059387c5c102e09fd14668302c2f1617cb0615821ac3f4a2cd30622829142fe20933162c8592412921ef50fb98268479a717cd056a4b34e11e209b70fe48834c2fe20a8912894834e3ee20a25071287fc4128a09f117b4833142c8634889ea9cca4c7f4629531a3188f8c2d6d295384db8220c3ee20a250bae828f418ce0a670b33822ec15761ebb05bd85d1c16ce1f0706a38205c13fa36930b5b85a143f9228cd058c8302c63022ac904b88de342f1616d31e74836dc3e8a25130ff8827c26d270e250b618bda43c8a35a29949c5d744c260883051e8319c2cce08bb0f5d85d1c16ce081704fe8ab2411e20e250b8485fc4151225130b61879145ed1251385e985adc1a8a0c3306998828c16462c230f5b4984e1c4a321304228e322642716b710e1827f411060a670b338a33415761ebb06058281c3e2e081704358c60446c52be3845d8319c7d8523e387128374c438609fd04418319c14ce16671466822ec15761ebb06058311c140e1f17040b821ac1336083b11b182d944b4616790b9187f8c15a620a30b3b87dcc3f660c1d1b8048d8e11e20a25071282f4c13ca0a850622829143f4a17f104998b1642d3a17490fb985a4417261eb70ba2836da68c716c31c314918e630216709c31c3894108a25a29831c7aec150e0d989fd1c38946b460b6516d149e8e2d3a17489dd1c2f4c180e17e70ba48f68e2d3a093296d1ce28c438535a39c64838924b473aa310e18368c11060c67162c822ec1bc60c470b3c4ea8e2eba0b670bb3822ec15760c6705238bd64147938a38633822ec16f616709051c5d7417a60a3d1f6c8ffc42ccd3b238463822ec18ce21c29191c7c1c1a8e27e9067c4d48e144a1745043487e946f1a0d190bd58b88e5dd229ac9b11ceb342d0a378c9d11c5e2c5082378c9911c7bec3d76166710e14b08e3ee20a2506e98a334465a0c0b041985e2c10d60ac513fa49f0e2eba0dbb05dd8259c7d8523c3840082d741396176b068c82c643efa0d41041a4870e2eba3ec38441828f25d87080105ae8374c78860dc90717834043e020add04ee89c24165e0acb0b6587b2c1396))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f1071285d743cca1765067287b94780209f30bf387f9c102e0a17057b822ec15761ebb05dd8280c17f61e8706238289c170e0d470b5d87e1c1bf63baf0fec85a44152217f106c08284417020b590be487aa42d5209c10b60828f43e7216751bcc831f415fa176d0b3b82be447f20db70b6d8e2bc17e6091906f988622775f0801060085d743f5216fd1f6c836f43d7a0b5906088360417820ce9045c836dc14f238af04db82464505e0a29156c4b2be3f1a09c11a6e492be123238af86e982b2c13960bf3050585f6c1bb60cd3046987c4c192608330f318f8e25a5f0c010bae833a415d20d81051e87b0c44b13e2f84788389417a617c50fe285fc415f60dfb045d82eec16ce0a1717b88368a505f0b5d06e98334c11a6176306b187c4c1926260c95e7c302c2f3533cf85ae8362c2f160bf3060585b6c2f3638ce94e7c28947f1e1ea51f67c200416ba0bb7044b85cdc16ee0977047b87edc116e214e9a67c7c7c15be3fc09c67c334c11a617631067c324c2fb93f4f840087dc41b220b9105fb85fdc3f920b191d4887ae25a9f0b5d06e987e0c10862adb04774c53e1962174890a7cff041b16178b0fc582fcc18160a0b0565825ac1016179b14d682c641a32359b0bee88f0c4fb13f8f85128c0ec17f209a5069287c942ff20a05040285edc1aee0cb70bbb833dc14ee0c01071287ffc7f760ae50b72829941aca087705db8225c2e6e0b77064b87cdc12ee08f7057b87edc116e1f7704db836dc12721e391eee85adc46ae1e8105c08274456ee24f71d7b87f8c2cee220f045d82dec7e2d320f8fd9820ca441f0dd305e985c1c128e0c670bf38a85c12663cad060e87ecc13f229f70419823b42cba169b04cd82fcc18160d9b0f6589bda53ef17db041d82fcc18160acb0bcd89bde535a317a9d7bc2f4c7eee08bb0bf3824cc1726090318f4493de2eba0de31fbb822ec18ce24609fbbc300416f60c470b388edde3e82097895bbc23c42eba0a310658826c43cee223716db834cc6cee35370bf889cdc15f536778400823c41ba60e1d1e7d820cc3fe217db041d85fc417e60c0b057d82b2c1016179b045d85a04535a0c470634825e42f920e1896dbc20043ee220b70ff88d4dc183a091d150b827c411760d8b0bc58311c17e60c0b04bc82b2c1016179b0be485a04535a377a905bc23c42eba2b170bf889cde11761efb062387aec12f2166704d48e1826a6f1ff104088ed5c4ef61ffb040385db43d7609bb0b238249c2d4622711d04488de2eba0dd305e98378c3fc617e30b3b8b16453ae08bb063385f9c542e2b17051e824cc183a1ff1063e87ecc4ef638d715804a75e17f60ad30bae8240c147a0a67120d82aec76ae1e7b0be382c9c183a1e91056a87bd271af08010fed820ec3fe60c0b152b8202c14aa16809dabc7fc41022318913bd48d5e180234171e2b85ac419620d8118e087cec11760c7b05bd823842ee21ed312cb4a95e12360adb0b4985b3278af0c0105e988e5c1b0230e718e0832ec2d760abb0f5d87c5c102e093305c985a7462f12397978b8aa5c732e08bb12cbc220c671939978bae82f4c128e0c670bf3824cc172609f90f748fb0a552f175d0bf18fc5c16f608bb04a38319c2fce0a3d1e5687ba413f13f178f69825c25e2f16d105e88ac5c11762516958bc23c417a60afb0bf38a85c7b4617f0928bc5d7414f61ec705138219c2d4621070f4e820741c221674950bc2f4c2fce1717049982e4c62f134178478834cc1bc60cc31c538f99c183a099d15b38c39c17823ee7045d82bec180e09a712e3879dc79f61ff10bf8832442e913ee784008374c16f60e1704b888e64175a16770f3b8387479f629c7041982d4469b130e78600836043e7608bb063d82dec11c2167095b3c300411e216b10658826c41b021e770b5d8f3ec3d761ff114f54f99e180222670b58836043e7608bb06238b7ea44cf175d1bd3859742eda17b3068b87aec1a0e164704bc836f41b5137a7860085a6c13360bf306058366c3d9629ad1b538e9ec1c320bc10be48360412f233990f9d4da9e16ba175d0fd4829a42fba163d19c6822ec18ce2a11118c4e29e100208f10bae829442da20bd10b3b8871c2fe231c1057d85bec3df60bc10b58822ec15761ebb070b8351c1b4e16670bd985db4478e165d0b4d87a6c17e61ff306f98366c183608db0b408a6b41a2a3a7b06c687ea415c609f90b1e8a842478f0c1d12e3879dc538e3cfa92e3c2eb43f262fa894e3c2004468e0dd290e3c200418020dd30544832c4760e176d178383074450e238712a385d24180e0a07045d82aec16f60cbb05b883604175a0bc10f3b88d1e4f760e1d04f08d364106525478400830041ba60d110648836046d620bad0f3b89eec1c3a09e1041985f6c3fb6083b05f987fcc18160acb07158202c2f36168114d6831a41c321799046c48e1e1802398706488360462c208e09cc3c30042e920c070703822ec13760c7b0b9382384194208a30f7a48a1e3ee209f11e7d898a42f160bf306058206c3eb617eb1d7d4bc1e3ee23e071d7885972760f175d0bd98345c162e1ebb04dd8371c2cf609270708859d4420f09bd06ca4f81e10020b5d06e9833b42cba169b0f4d82fcc3fe60df305158366c2fb60a4b14d6820cc121209e10b408d3ec18d20c290bcc85f741b860cd896fdc5d74671a0dbd04bc4e7ee2cba169b05f98366c2fb632d90bee8370c10653afb9ecc85a343d1a091505714f3ee3ee22ebb06e94d3ee1002169b04cd82fcc18160df30f6585a046ef70c69070c49dee10021f710b2e85a6c17e60df306c58a5ec2d020b1104f84a5ee63761f7098bdc2d743f520de9070c831f467c1267b865889e8a74f708010b4d8266c17e60c0b06f987b2c2d020829070c4a1ee16160a2b044887b627f771fff0fbb821dc557527bb8fb88374c1c3a091d041985f6c14760bf304858312c1096266c98ddc362c3c963ebb8fc4827c25d770e1d048e89a824d7709f1048e859725577383b064b87cdc79770af704db836dc5c763181139d8240c11e2) (ReplayFast.packedGroup 6 0xcc914f0596462e8a282f19e78276c7f820c0b14f05c6463ee20a250b6d8276c17e60c0b06c5821ac7f823840ab48c23c41c4a6a212510930848b420a7736609c384c02208650b329a044b2220df1361082c8c1c460923344882a0c58b16891860087fb4ea220c670533822ec15760bfb048387b1c10ce0e17043d87d1c2f660c25319082a0c19320d810bd488e6469ba2b5905ba85ac4174175118bae8ecfc147a17670fde8ef82b2236c2126608300411e20c6705338599c11760abb0f5d829ec120e08c70f6382d9c1c2e087b0f7d8205c5ed217f10541832646da275a10600836041c2217a905d088e6416ea34dd063a5a04699820c67045d8221ca6416011871282f4ca7c24cc106338599c7e3208bb0f5d8248c118e1efb040b824cc128a38c8a9f0d078499820e2506338599c11761ebb04838231c16ce1efb040b8bda415060c9918c082794148a6da0a0f0c300411e20e2505e99330418ce0a670b338fc6411760abb0f5d829ec110e08c705b38281c3df608170b4c8bda42fe2318104f29c70417660d81070887c84f0c170e18fd49b08413860b2307118248c180208f105128389417a60bb7044b82ddc12ee08f70fdb829dc116e16b70f5b830e42e324cc106338299c2cce1e67045d82aec3d7609bb053d82fec188e08c705b38281c3e0e1f470f7d8205c108e2f6904fe8360c15ee0af318c09618413ca094505d985fc4e8c21e812e505d18618020d81070887a84f0c32659053a56186180208f1071282d1410ca6fa10bf883094c6423200b7d0c28941c4a0a8906e2836dc117217e90ffc82f0450f60bf30b6d8334c505e1663053c826dadb430c010bd49d686198216c104e0966828b430a27165f8389ab343167538d08b164d84171a18bae82f4c71ba0bb33b509b0841c462ac9051e5da86d84208f10bae8388c147a0c670b33822ec3d760b7b0f7d85fc43c922462ae50c23c41c4a0b030541933047db2213306338299c2cce0b23045d82aec3d760bfb04438231c144e0a070f8387bec63024d21043298c842fe20dc50bf494c8660921698b190c300410221fed064487b0474114d218600823c41c4a0bd338e0827942fd2094505d9978842fe20ac12d10829d2fc43089304695788611e20e2505e982794128a0bb30bf8821d4b443177518a75a88684424a219e008205c3d7616672660508869842642105919b0867e324cc0a610c36ec17760967266059086180242c1179f9e804767e08bb0711823d414ce0a8304838221c118e1ec705138385c42660abb053b879eced826cc13ee0836042d4217210b4c5f706180208f1071282f4c3d021e9106a48312413ca0bb3053a82b0410e971c186008389417a6169904f282d0411820bb31d045db0618027ac106608270418e97ac187129b5042f521fed04a288e641b2a0874a160c2d9cf98308bb063393302d9831f050712533062eba0a831bbf55306180208f1043b833dc176e0ab705bb8325c3e6e0977047b87edc14ee08b70b619680414220c11348087adcec8269411e009b504767e0b67045d87cec15f66e40b6a0c300411e2166704b387aec17761efb06dd9b902d2830c0104788205c142e1ebb05dd85aec1bf66e4186c0832442fe17641bb408bcfcf40208bb04e18388c12461e87046387c8cc4830c010478828941c4a0dd31d9f8299c2cce1e6704b3827f41b060a83055d87aec13760bbb057b8b16410f60d470b7387bec150e084706dd82bcc1a661e450bf882e641b021e590f9485c64193208990f9c826dc6da20c0505d0823542ca61e770f7c836dc505e1745054985b6c17e617db17808cb62ed030c010478838942eba0bd305b385d9c11ce08bb055d826ec3e761fbb057d8321c1a4e0c670bf38261c2d8e0d810bf882e6478026f0107118248c147a093306548ccc2de030c01071282f4ce6020b6504328791412663ba30b4e8a162e60308f1071285d743cb20ca91db0828f419aa1ef505a482924129209e50f8c82e82d2030c0104788389416467a0105b3822ec3e760afb06c3836042fe20c9105b48a622f4030b031e0c568061c4a3fff0f3285d94780238bf0bf387f9c102e0a170591822ec15761ebb05dd8fc643d0e0b870b5d837ec16b223bf1db087f627fff39ff179f8ecfc1b4608bb0b3382c8c15061e870f5d8b164150e31ac9cffc5d7416ce1767045d82aec3e760afb06438361c178e0d27063385f9c2e2e098710df8befc6cfe0b2313bf82d641952377f8581828f24eff08f1071282f4c10ca16450f2287f642fe2093305b485da47746169d0fb98f34c3de9367f860085d7417a60b99166d8d44412b209330454832a41246169d06c0828f419aa1ef497dfc3004477e0b99166d825641922257091dfc300411e20e25054885a441b0217f104548f96a437f0c0107128599416ca0d5905ac82e6411523b61059188462597f08bb055d85d9c5e7d38bf9e008b8fc182e0b9904dd85a1a5e7f0c670bf38f004767f175d06d1833f415060a3c9e9fc28943fd229cf041c83694174a16a5051c82ddc4c7d2e3f871285d944f31263f865b85edc1aee177706008389417a61fff186c822dc12ee0877067b82edc112e1737064b87cdc11ee1fb7053b87ddc3d6e16c305918fc647bde0da305b385d9c3ece08e7045d82aec3d7609bb0f9d835ec15f60c0706c382f1c1a4e17e70b8b825ec2ff6098704e38389c122e1f7b0fd385b1c54be08650b3287f147c5e0933050887fb478b238dd05ac8b2bc2f652a5f98c08300411e20e250bae82f4c7b3e16450f2285fc4126616910b4e87f6477461ef50fb987a843dfa3cd29ecfc300411e20e250f4e82794523e1fd90fd48ac7c14220c110bf883604613208a10f50836847db23ba30ba482bd4193a17b50bd987b8c10260c130436830c45de12b1f871282d645a5e17c906db8e47c110a0af69c8fc280c495d291f8600823c42eba0bd30f4e85a44152217f106c08284416b21ea90fa0827042d820a3d063a8e3746f321f75049987dcc18a62ae104c985ec410da1e709ef7c20041802)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc250fd99f9a43d6e16b71d668812c6f197e69ba3482892bcd30c0104788389417a60825055882d241a92093304b88278cf1520dd1059a8360419422941055185c8c2de974698bfc8201413dd646986d78373c11be50690f775a1a63fc60bd116f58274aa0d30a25040f82014df5236230fb75bea618025d2906c082ea43e421e5904b885b0c3da23150a5d4c23c41c4a0bd332d4827943f8a17c5049985fc42fda55a98f68992a2cb530c0104788389417a608651504836042e8208c104b89aaa4161a0a4d042682b4c3d6632d1049985fc41a463be8b554c23c41c4a0bd3345482ac413620d990bf882fa4128a2f8d0499552a613622322b254c30045c120c88bc54c37b413c625f4b454c23c41c4a0bd32b94821943f8a17c5049985fc413c60ac312f055ca611e20e2505e9827942c8a1e450bf88fa241265532984068fffc14220c113480574a618020b411bf4534a63eaa0d80ba94c2cac19562450b294c200416ba29ad15c482c645eca0d18b894c2f8456955129989082f4ac25309f51bce8f672fc530e25049c85adadc5329c10b2e538a6144a178517c1832d412114629a4e4837d4c59244292a148302c133609fd3e14508a617760b46be14c334c901222fd058c95fc41a3154298bcd8276ca391442984008374c3ffe1f6d11f58d6b417fa080306cd82e6c2f361f9b042d8f8e417e61ff306058282c12160b4b0bd58206c2d3616db0b1d838ac16b60adb0bc585f2c10761feb0705859743ea661c93b645272676d23d4928e4cd6b419a561c985128374ca6124c090b2e95a243ea576c98f4c831ccc8121fc30b408c37418d21e93060c83534738962c98400828941ba66849050082104188242492aa48d6b417fa081906cd82e6c2f360bf30ff98302c2d3616db0b85838ac16b617cb041d87d4c3d325d49176e822442cba0cc505768336410e60832aea4c28943ffe08d9230482b62aa930a2506e98334c2db61edb04ed8eda417e61ff3060582c2c17960a2b06cd85f6c18b6099b0f4c928242d7a08b50f2185974f4120832a924c3004570208f0a124d91246b5a4a0906698350c3db622490b5e591261b360bf30b6d827f419a5684984008289416ba0dd333448d6b419a616db0f6d8276c1bb63b6905f987fcc18160a0b06f98362c3c960bcb0515834ac17d60e1b06ad85f6c2e9608ab0f1d8266c13961681041087f042f820c21050c96c248212165d0bee9f42498125689946c8e032cd13080106e987ffc1b360b9b0bcd8216c7a920bf30ff98302c1216169b0b6d858ec12960e2b05ad85e2c2f96083b07058334c3ea6168105fe820643f8217c12d8485974a6120c730f4c87f0c15b15b098fb8826742dda20111f5d54c261ba6165d26048f282fa130a2505ae87a642e52371119ed8c404124a097d0b9c9c6441b7272710ba8984261c1a0acca084c289416ba1fff0fae830a43d32371119ed91826158a1fc2bd04c59cc5dba0ac50b6c5282616ba35ad0bee8334c14d20ddb17cc82862d81317f5136e53026144a0b8505a182acac8131f6d0f8a82a342cba0d4d048652026100216db06ed82fcc14160df304e582c641a3209291b5655fc610020b5d06e9829a418d217dd06cd85e6c10b60bf306058242c15d61f5b0b6d833ac1c160cd3069a85a0414520d410b2085b8c15da0b3304da507c618c23058bf78c7dc4144a0b5d06e987ffcdee20cd304698258cc1e20bf304f585a6cc2e21ff506398357410662ee10fed820ec198a0b890ff98302c1c56179b0bee829a412fa1ed8b078c2d741ba60d9b0bed9ae42dee31fff0b6d8276c17e60c0b06c585f6c1bd6099b0ffa8f0f2e6e30dd306f98202c17e60c0b0bd582c6c2d3616db041d8334c11a61e6305b1820cc6f060c730b2e545c67fd20a24b0b8c7ffc13d6169b14f4579c6a98208773838539c6cb220a24bb38c374c2db609db38c882fcc181617db04cd9a1c2e4e30a2506e985b6c13b65d9138c882fcc18160ac506628226c2fb6099b0f8e9a1c695620832a438c248c48917071864b941c6d5620ab6b038c240c764540718fa0836a2ff630a2505c28361413da2ed8bbd8c84841b4557b1840082d741ba616db0f6d82fcc3fe60d9b0bed8222c11560c5b0f1d85f7410660b290bb18fc242d7a0bb90f76823b412820cd0b8d8c2d741ba60d8b0bc58212c17e60c0b048585b6c2f360a3b04698334cb5630d632dc85aac63e6e52b0a558c7bb42cb972b1be6082deaa5630a2539c88590c19ee0bb7044b85cdc16ee0977047b87edc14ee08b70b5b9b30411860cc3162c97cc415e66f30af98d3cc4de630d83057b53cc61aa65a5106519308411e20a25071282f4c13fa0b0326608a1ac18ce0a670b338799c3f6608bb055d87aec13760b7b05fd8241c110e0c470ba38231c194e17a706738281c164e16e70f8b87bec108e08a733e882d1410ca166505e285dcc104a1fc5045c836dc2fe21eb7061c8c124906209b70b4297644505d4831860085b442cf20c790b388a32415520bed06c0832241542265ab3e8cc124180208f10f4e97b443ee6169d044e85fc4161a32d118c08ab247fb61709048985dc42ce2086d0b26826541b0217a90f5085a62c3a30bdb3ca88242c13155ed185128374c17a60d1306b98234c2db61edb05ed82fcc3fe6090b06c5834ac2fb6088b0455878ec13163fc1041982e14f6a2095327a8826dc91a30e2518c08ab2459620c450f66827348f221ef4a7a8cfc2411da31811658826b42ced7b5186bc8294c2e721e773ca88ab24b2a20d4504db87fc47e120d630476836e413720d2906685e5464e5a2c2caca8c7dc411e20e2505b2831142fe20a8904f887bb45f0609630658899ec2cee167104189b502b4a308f10512838943ff20c0506db826dc19464c2118249330418ce0a670b33822ec15761ebb058182dec118e0a070f7d8a1ac63020bc504f2831142fe20cb1133d91e462ce209d136a056e462ec66b91841982c4c2fb97391867b95a42a7230b5d0ffe837f42fb97d9186d88a902bb230a2504ed9c6441816) (ReplayFast.packedGroup 6 0xc0d0bc158d162eba0bd3051e824cc10a61fff243887ddaaa8b0c0104b885dc43d626145045d831ec188e3b7704705851618021f3b0bc3836041182615905238791c15760bbb04f387a9c13a60bcd05265c9161c4a166518c09156415f61efb045d87aec188e1f8723c2591161ab21e59066082ea2b08b0c0104d887e4c6522097104e9837442f1a08e1065082284145a09f9211482e9a8f0b0bd10ff18274c2cf21f93045c5ce16110a7658a9c2c2dec11760c67252c5f61611e20e250bb2833943dca3c01118885f9c3fce0817050b822ec15761ebb05dd82dec17f60a0705938369c2dce16bb06fd97214bff23bc117a45aa161c4a0afb06fd9bfe411760bbb0f2289b6ab90b0c010478838943da20dd1053885fc41b020c9d0b9082354fb221ef51b20838b41b8a0e230f295bc1618020e250bb287b94780223110bf38205c5e9208bb0f5d87ac416f60c470b5d87e1cc2b20d80a682c38942d86084506d18976c3ece255918c087aec3d621f7b04b85841610020a2505ae85c94154a3f611bc68c3442fb6083b061d82fcc18160a0b05a5825ac2f362c1b32948a6b416320d191dcd87e74c80b680506a0824a47dba1fd4b402c200416ba16810b9482c84157a1fd4bffcddec415f55ff985f6956a2dff3175d057d827ec117609bb0f4382d9c2d0e0da30591833f417322be906de8a542fbf30cad16c6577e63e5a70d8b6fcc2d741ba661d106698234c112617130bee8798c106617db041d828ec17e60c0b048587a2c101648d8bb7ccfc245f060db5237cc290411a17af984b582dac17e60c0b04cd9c9e2a5f32ae9061a8215483717cf986cd85e6cd9f30bf3060585a6c2f16083b12f6513e616ba2b9d3b6c8a5741aba095d1f5482fcc12d63a5cbfbcc2d742e2a093d054653de666d223f8bbbcc5c4c11a608010fb88289416ba0dd30fff820cc2e261f5305b18380c3caa0a7d0b66825d465b20a210b4482b143e2159798ba2939c43f4a3bad29c8545e6127e09ad069f505e63c6a7e79860082d542eaa0b0d06c083744149a084d06f68244ab4f3168d054687d8c11a1727985fa968e2a4f30c01071282f4c42662c5904998b56462620b3505da85b0c3c6a17210f4887f1490e23c4d05298f53280f30bf51e9f5fee61ba60cd304698258c72e177b984b18f3eaaf730b5d06e9837cc10160e0b05f98302c121616db041d8216c6b5a0cd3046982d8c12c66b90aadcc2d8c2fb965b98f5b85adc16ee0db71bc8826da937338af31ac5c6e66b5a71b0a8dcc22ac3fe61edaa0dcc200416ba16810bee94e4443d976b9840696802ad730e251c56834e412ee72b9064285e7cb97172b98fdb835dc2f6e0cf70bbb9e2e2b9730bb70fdb821dc89720d77067b9fce2897348b905125e2e6144a08773f9c922e62e4a0aa504d28aab4517a0ab6bf9cc22dc10026e39055b8b8745eba0a7704fe9296494721e773c9c859dc7c4277d9219cd9f645a7a0d9b0b408bc7417e60acb063585a6c4b39793985e98319c14ce1667045d82aec3d760e170f8b8205ceab16e39b31c82adcec732e1d17ae8b10acc730a251aee82adaf47338bd0512568e61b1617db12f6528e610020b5d381c9a0e4146a0c3506058315414aa080b0bcd8a5b2c8730d5d04ae823b419da3cfab41cc5e2c13362fdcb81cc25ac16d60bf306058362c68795fd986ae825741a3a63d8bbecc202c4402363cb3ecc200416ba0a35061a83454122a16810b2a85f72c7b30b1d177050f6680e20c00beecc3894108a1f290f2c5376617e60c0b06c585f6c133625ecbcecc598410c21680b4ecc79f42fb949d9980c85f72e3b3176306b1983c2c3b30aed05a18358c15655ed9851282d0c170a0858bb6cc37cc10160bf3060585a6c2f16083b1bce52b662cce306315a854b6611e20e2505e9821942cca0bc506e2824cc2fe20cc331905136613ea17f505fa95304a0e148d984259c36610e26b59063858366ff621fa4a06cc259c7f420bbb06dd8c1229eb30de115985dd663c8608e3055959d6611262a68a3acc289417c20d8504845ad6610021f7113968af3413e1635985ae82c641a3228ad07149d4629ab30bad16585d566f1525a58aaacc2fa416460bd8a2acc38943dce0de7045d87aec15f60ac71c6458566180217410fa0825c418f209b1045c5d966115a0b2d064b9c9628cb31f9304d885be2b4b3093306c9921c294b324610bae5c96612ee7298a92cc5d7411060903051e8319c14ce16670f338259c7f4208bb055d87aec13760bbb05bd82fec118e0ca7070b87c1c170e1f170f7d82a1c102e08a706dd8c60497516b998fc9826c4bd321ee704f38379c17ce2f31045d82aec3d760bbb0f9d82bec2f0e09470f9382a9c158e0cfb18c085be4b0321f38af4cc5d7413a60be30481828f414ce3fa1055d87c1c1a8e27e904fc5ca662eba0d8304fe8220c12060a3d06338299c2cce1e6704b3822ec15761ebb04dd82eec16f60bfb048387a1c188e08c7065387b9c1c2e0a070f8382e1c3e8e0b2706d387c5c3df60a8706138205c108e08a706dd9e4642ced75198705879a41216085b0bee5e46611e20e2505e98c6047f424ba905cc9c3a4150a08652c0c87ce4943230d90f2285914126617f13e74879da94330a25055b9d064f0320dcf05a78aab4a95217450fa75d066144a08053f34952a4103d7819b0f49bfa2b0330c010ff182f4446120971058687c84149a08c106c05bfa63e726be906b785bbc11be0def2a548de44123d6be98512937a4103e0aef0f37952a4759a09ef0ba28de329bd31eb70512993a42e4a174506629c7a43ede54a904b75c7a63f92302b15a5587a611e20a25071282f4c108a1e450b2287ce4126617f13e748237c3dde081f327485d14163e0cb111915f3a61b260a9d05588274c12e2178d0616593a6100230d11bc682c641a320a291b565c3a61c4a09e505a29a1a4df5230d9323482adc144a736926b4835bc50e20def0b428201474d9736984008289416ba0dc906a785d3c100a2d90a6b4c23c4bcd217f10f68825c41362)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f50bd585a6c10760a771fb09ced412661fb30419823b4170a165d25da8307446560db6ac7ac22dc896a7e28a47ac7edc116e0c970bdb87cdc3ee20e2506e982f4cbf6a17a13e5a837cc2fe6080b2e5a82fcc3fe60c0b04fa85fd42f56169b04a585e2c10763f61053b9a6d463024d590f3b909d4150a086518688c7ac13e21ff1067685974183a0e1d0419834cc12662c59109987dcc2d8651290b6997c5284eb1f710512838941ba609e505a287e94d0ea09f1067685e144eb16875847882a24f16a17f104db8bccc8b6a16b6afdac2004d8126bb51ece91ad4b96a6eb53d1c932d486716bb585fa8b872976b3f1105125ced6144a0dd306998330c10660e1d0562859748b6a176d1bac826da8b6b0a2504028cfaab36b42b52b5c5a6d6144a08050bfc8f2eaa36b79d90400586d6dd6a2b9d12d65fad63f0208d0af5acfd84d0716eb584b58e7447c4176b585f59b3e42fd566b58456831da8d6b3d3f065792092b56b1f6d060a896f42d1a3f6116e08206a856b0ab73e5ad07c410015cb5840588e74efb14cb5b41c8ae2c947154b584199dd642fb944b58ff49dcd2f16b08f107128374c17a60a89048e85fc42cba0c451859823b4641e0932bb9adf454c9aa0cb7057b833dc715a0e2504f9988d413ea0c0d3b1a9b4d42f6e7134b69ac23c417a61e6d06b6879fc183e173f1fae822b4125a6654b89adb8d42eee4e3504d187cdcb1ca0c76b71ac24b49c6b3f5d063b5d8d61c4a08d7050782a7c3dbe0bef06af8fd74125a08ad20ea588d62f6e17770bae827f4130609030441821dc147a0c6705338599c11760abb0f5d82dec3dce1f0706a387bec1aee0a250f9b99754192e318104db831dcbe2a52d504d285fe4f5aa0db70f3b87e4c136209d31e7487ee412e165d5849682eb418ee1e7736049cb54f4727ad4a8eac2f443fc60978a0eac2cb43ebe7c95066f82d9415ca7244ab6acf9e4630166d59f0088834be297ad585969b024947209f5396ac2fd47f1d52d5b0828b06c1816178b043587c6c1536099b041d91352c9ab28910712513563ffe435525aa87ddc1c4a09f30b1f823fc166e0e1f0f2f87bfc2c9e17ff294a9f5542f7e0b2d05e89bc1418fd4b55871287ffc145e09f30b9750d56196e7954beaac2894d8125455309487e94852a0d8505c28fe62f2ab69550bdb94952d2ab08f105e987ffc3cda0d6d0f6f879fc1afe177f047f8307ca52a6655a52c826fc18ce1fe305e8822ec194e0c4ca92ac7cdc136e0877067b8325c2eee1fff302a87ddaa8ab6c093c2a827d4852978558fb88374c6fba25ed04ae879cc72f96055871294a54872a0ae506b282bdc2cee4a59044182f443fc60c672f8a822ec120e0c4721ec825e2872b0e252aca8599416ca2ac9252c82bdaab2b0e25057b9296418ce16670f338259cbe2a08bb0f5d826ec17760b7b06238231c194e1ee70f7d8211c114e0dbb0b3b9a1a410ca5818a94ac22b49e4a3c3ca14ac2fd45ab57c95860085d743fca081504c087f7441361f5ea24ac7f8c17a25544ac4ac32c419f16895857b8260c18ed709585dd836ec63c160958bae85c0c2d060a3caf8ac300411e20c670b338259c11761ebb05dd82dec3df60dbb05b885dc42da209d11c905f456144a0cb9040285a143f9209fd146682c6418160acb0b658372c6f1a17cb061587c6c1536099b041d82fcc3fe6090b05a285c941be60d9b0455829ac11b61f6b1c569db942daa52e5065b9af9413ea0bf50bfa85ddc60760d770bdb99394125a08ad24e283894110a09f3064b821dc3e6e0cf71c24859dca4b26b9932dc5af963ee20b5d06e994794165a08ad3f728ba6c3cba1e730bc487c7410660b3304a182ee42fba26e90fca87f52a3cb6c0933ec8ba6c1ab97ee5b67282d0c1a860ce315285db968dca172f04c187b3a8dcb0c7704c1858fc11fe0b370f2f94392a5cb2cdd1280826642eb271291e955b396144a0dd31bc882314d1c964e58712878e47a563ddcac72dce141c4968e584cc97b64106570e586a88b7a2a1cb09fd06418260ceeca0af73efc85eb42ced7765867b8300411e20bd33cb287e4410a20c5106c78593c7c027df9063385c3c11760b7b06538339c5de216351bb85e5962eee0b5d06e98f80418ce0a670b338259c11760abb0f5d82eec16f60bfb048387a1c3f8e0b270f7d82a1c184e081706dd98194174617a305ff85d4c630231e12fd285b6c1bb6171f05f98282c1be609cb145658196fb4a0af73efc859dabf4b08f10712834144cd177a586008389459620b550682878d42d2a0d810f58828b4105a089d0f295f6961c4a318118f08fe843eca0c6504b283414d34a51a4acd2c5cb43ced69a5a35282cd4181a5ea4a8d2c2bdc1b6e1e770b96926e2bd4b0b553f12878d4cb721e95059192b628d4b0a0d060082a546be24d290f1a5ca96144a0e2504af82ab4165a08ad051f85d7c110a4a5904818299c3cce3fa1055d826ec108e72590532824e43c726fe90b42835ba9e4b09f505fa85fd44dd567258b61884c47db17b258f2182acab64b1f53049e8234a964b0b5d06cd9a764c64b0beb07068a202fa4b0b5d06e985c4c1126752584198798c2fb96525b6fc8366c2f36085b05f98302c12161e8b0bc58382cbbf17e2586008303416aa23311f8c82c8c944966258f3d82c9c3e2e0c27040b949e2944b0b9932225c89616ba5ab106e9588962eba1f030f41828f2b84b0dd306ae88a8412b97425864187a8c3e460ca306818fb62b04b220d3412cfe847c0148259e9f821bcbce15025871287d242cca16c90f648c60455920afb0b7d87bec1bf608bb055d87aec17760b7b06238359c16ce1f170b5d87e1c142e48c506b885e8463c230492f62827d4938b0af7055b831dc17ea0aad0bfa8f4fabd8b0a250fff87ddc2eee0977044b82edc16ee1737047b87edc116e0af7055b831dc15e60a05050182ab4d18a44f93b1c8c3647b3a16c335425a3166f520a76a462c5d7417a61fff0f58826c4a49208b9063c859e413520aa9050998d1418860a43067f820f41b46) (ReplayFast.packedGroup 6 0xdbb05cc836043d2a0dd1177882ac42fe21fe106ac8d444154609130f1a8373414996add86008e2b4b1ba40dd055885ddc19ee3e0106338259c11760bbb05bd836ec73422ef0ac6ec7d542eee0cf7386ec303416460a911d385037619ee1fff0fbb8303416aa0b230bbb83894d04a0ce50f828340c19063e011f6c8319c14ce16670561822ec15761ebb0fe399892cabb169b0f4d8266c17e61ff306058366c2fb61e3b2c4e9fa72fcbb17db0f1d96272dcbb0a2506e98d6b47f5a0d9b0bcd8231417e60c0b0b1d820ecc3b20832b12ec37441499425d85bd822ec18ce3e00b62ec38947c027425156482d949cd9445d86d69e1769cda3e00ac2ed59b4166d685db5da8b60a90bb57b93e5a93032a0bb45b537ce85eac17e671d8afcec5eb4d0496f9d851285a143f9245b51d169d4a28f3b08ed040082d7418d6081b0b4d858ecc872165d055983534151a1e8d04a085cf43e6a0894a2cec2d742fba1e93071485cb4137251b90669586761c4a1fc517c65fa762f3609db1ad685d4a9d3b179b3e0e5da762fb6083b05f98302c2db6179b2e0e5aa762ec60d63394ec2d741ba608930b8989832f93b1f6d04b195872d93b1fff268e832fae93b651d2d8e552763ee20aed17c189aeaf13b1f6d11fc56276144a0b5d06e99c89419261f130bee820cc15da09853d9253c7616ba751d06e955c76d63a7a6d0fff94074186d5b1db98e831dad63b09970b7b9e9b2e63b08973e8e54c761ba616db12148276afa3b17373d3657476fa4a5428b68ec7db4a2394d1dab3685afaea3b0c930f899d492ca3b17f5063b5147676d249c91be48234c2d362dc13e92544761aba169b04cd82fcc18160d9b04ed8d6b49ef1561d86e99b07410667a1d8b89838742cba4a1d8b4d8266c17e60c0b06cd9f07613b65c1d9ad68234ad83b17db041d82fcc181616db0bcd9a0746b5a7e20b40ec2d742f3655b92a1454076acda0d36b00ed709411a5401d9d88977e2ffdb4cb539f69c732dfdb77ed04f853fb6f96a2e1cbbf6c362c2f160bf3060582b2c12d6080b0bcd957b2e7db38d93e5a54fb6144a566d0fa487a941b4a0bad064b9d7b610ee45ecaaf6df2d4f21a25dca2f6df9b4176e08b7044b85cdc12ee1fb7063b859dc7f8208ad0bc58302c101656edbf669f2d47d9d46ed851287ab4196e566d0fa48232419921ea506d287cdc192e7ecd0ff4995b42daa1fb7044b85cdc1c4a796d06c585e2c17e60c0b05658202c2f364b6d29c2822dc16ee08f728b6925b4136e616d0b5b52db61802175d0ff282054159e0ddf061f945b492da0bef353682dbacadb08773f36831daf2db1f7104bb82edc13e1496d84059f2d45835516dbe5a994a2c2db0845224a505b618821680bf36d825412ce70952736c319c482224c0ab36c389413e6087724365e9b6edb27cb536c65a9b61c4a1fe3042282f44149a0ca7055387a9c11760abb05dd85e1c198e09e70f239a1a2b0db0df3367c8202a90db177704c19beb2a0db475904f8581b61882168ca036c20042f020c410b5a5beb6c11a49cd04969e6b42e6e1f371b9685edc19ee0d77064b823dc18ee75ad3ba682edc16ee08972c725d6b61c4a166505b28ab2494b179ad840087dc4144a0e25041c82b9414ca0d650fb2824e41a721e393f96832041502099106c882e442d2e1ff7064787a3c3f1e084f070782c3c13ee0bf7059697cb43e1e5385224a85fdc2d0a08050fe487ae47e9e2e230f955fcb611ee6f2caf96c5edcee996f2d84fe8240c11061f37063b82cb41aee09772c96934b4da5a5d2d3a969dd341aae4e2cae96c255c9c596d2d8bcb938b29a5b0ce127165d4b616ee4e2d06cb87d5c896a0856ac96c2f4c1c661e3704978317c107e0aff0537833bcee9a44b4a716c7dc494b20c6705338799c11760abb04dd831ec16f60907062387b9c1a8e08472fe687bc43cae1fd70b6b82e5c3dae1f97062b9dd348f0a5845052b9f9a46f221656afe6c5edcee9a0bb735e6826bc2ebe09cf06df9dcd42edd6bcd945090f64a3aa1f3918709d0645a9e55cd3ae69dcd4fc5175cdb952837baab9b0dcf05a785d3c1a9e46591bc887d3a939b5ecd3f665c73610765eb4a8e6c27d42fea0bf52f385fb361b060ab6af66c7fa416ee0bb706bb822dca51a17b70f9b831dc144a0e2521a6820e415ca0d650fb2824e4ee9a7b4d0b4b8213c161e09fd0441929643f5a0c671450822ec120e0c4721ec947542fee080539a65dd362f420cf70b3b8325c89197b4d8fdb823dc112e09772c7a5cd36144a0bf70b428fd3a869b4d8d2b2685e84192e0cf70fdb823dc2e6e089707129f2d41be6080b05f98302c2d36083b10b68fd84d07216771e9e9c232ac9b1737064b833dc11ee08970fdb838942cee097736c6822143f5a0a77171d981c4630209030441929644f860c6705338599c3cce28a1045d82aec3d7609bb05bd82fec120e1e8706538385c3e0e0b870f8b82a1c102e08a725d499c94a2e277350b5b5b636e31a0a24a6c6dfa342e6e0a25044b87edc11ee09771fae946347b39718db60494636573a0ba514d6913e2fd1b1fb7047b85cdc112e7cb506f98202c17e60c0b0b4d85e2c1076216d309454a3613ea17b70f9b8325c18ee17f505fa8f4fc2f420cf72c46512363f5a28a1252c562361c4a16770fd69c23694b208851fd05823619ee09fd06c18240c11064a5906338299c2cce0967045d82aec3d760bbb05bd87a1c2e8e08c7070b87c5c3df60a87040b836ec176e08f734865e43613ea17f5203c5a4361aee1737044b82ddc144a57f5041c82e9412ee0c77045687edc144a0ab7051c9b034116e7cb52e5a85fd42f6e420d986c87adc16466ff4b606c22dc981b6bb53ffa8f6747a7e5cb5375a99f641b36179b05f98302c2d36178b111e5ffd62fea0c1530da5bfd614ee3d9d0b618fc62afeb0ab7335a825dc1c4a08850712831dc91ea0ae5053283594127208a30fdb82004144a0dd305e9963d42f421e610630822dcfc523ddd064b85edc3e6e168126ac837cc10165cb50f3b82fcc1816)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaad2cfe8f524edb217a1307e94e44adc638acaef1c20043ee20b5d20f187f043e6209890b4087d342f020c41062a87ad4167a17dca0f1c2004199a0acd14d083084f4f976e3ab1182d72adc70e25055b9fd8c81c60cf72e7187b9416ca1e7704db859dc135a75bcae71c36dc136e16773a71c2f44998208f1071282f4c18ce16673e91822ec3d760a1311345038ee2c60800bfb1c7934d0723c29060585fac1a360cf70f4e826dc1b6e4cc106338599c12ce08bb0f5d82eec16f617a70f7d836ec63025f15043685c3417a20e0d3931859c2e2c70c15133c9bad417aa169b061082fcc2d020beb0fc08f384b56946638bca830848cf95a6385ae99d64cc4634bcb931c200418020b5d051885ac41b020b810b408308417aa0acd050a89b32f0c741a30f2694a8c715a60fd055b833dc11e20e2505e987a74170617ef068f9330418ce166704b3822ec3d760bbb05bd8231c2f4e1efb040b836ec63025fa51e00821b417a216713e91832c4142617f1049983114445141a38fff94a8c8d460dff043f832fc18de0dad385151a8e80fa60fd3ca1836bc3d5e0dad3bde54a8ea4460c76b151c24b42e5a1fff293e9d28c80fa0dfeba51d50f4b1460b8306d79bef4b0f958a38fff821fc18de70a3b7de98892a14765fd2cd29b88c2fea1e7720c192c8c7f82572386c585e2c17e60c0b0b6d85e6ca6454b239ea48eda4a64753913191c234cfa4a0cd2be91c300411e20c670b338259c11761ebb05dd82dec188e1efb06dd859c4196216b10bf883604155230e8b711c33dc3cee7623a8119f08aac4708933311de88c2fb94623ad9282d72f4470dd30b899f49410661e4312445488e3ec20ab6b111d8ff47f8273fcbe11d308c7f8263fd37e15308e715a78233ca1888348847749d0f575e08e8a86749d1f009208e2cee17ad1fd05408e3eda404306fa93f0cd83a6fc3a2a18e2b29f870a2505ae8374cd3860b2506528ff04173a0d8b05c585e2c17e61ff3060585b6c2c760b3b0bcd9640c16c609633e929940c2fb969c38fff9110cbd8646c30fbb5870e144a1fff1ad69350abd870dd304b19210c106609db070e9b8a28d8708010fb88289416ba0dd30fff9b10c17e60df306c5823ac14b60d5b069a9650c3db609db06ed87fcc18160a0b052585d2c3c76099b04e585974123a0e1d04f8820cc2f0a4f592714930244dc216810ba885ca42fba09550449827f48a864d4384b48286411fa0a3906115150e156e794385c1831dab287080105ae8374c3ea60cd30b898224c106617dd0f1e834f4a4861e9b0ff98222c2dd60c1b0f1d826d48e060d8ca921c5974a93a0d4d049d8cc04fef16c4385ae8206c2d3616db2081859728887179b11009080ab08763fd21018d6b290870b6304b19ca7413fa08d2a021c2d741ba61fff395e9060cc3063d491db49a0e46f92563d060585a6c3d360d1b0b2d82fcc3fe60b0b06c5823ac3dd6095b24c19f494127a09632d8185f7293071f530b898224ccd056183b54182892830717db051d82fcc1216169b04258ff046f91668385128374c106654833541c3324194a3fc106c585e2c17e60c0b0b4d85b6c2c76179b26815520e10020b5d1ea48eda4d07237c92b1e85f7418161e9b0f1e834f419160a1b0ff9836342dd61e3b3b7c51c0e7e122f83237c56c0e10660a7d0f3e83874510276030f8687d0c57827779069a5340e3eda59033bdc83172ca07083304b9829f411a5590385ae8374c3ea60cd30b3e85c4ca96941038fa98334c2cfa0d4d3fbc85f72ec071f710b2e87d342d361e9b044682fcc3fe632d905258efd4a0d942038fb8828941ba60d9b0bcd82fcc1816169b0b6d820ec2cba091d070e827c41066178504b191e743ea55ffd8fb89f2743eda561d2a148302c2c96099b049d859749c523d00b9fece0f46b5a451cb1fec5e2c10960c0b048585e6ca8524e9d051d9f492cbfb1e4d2d3e833dccdf959fd8bfa9edf2d3fb0d8b0bc58212c17e60c0b048585b6c2f360a3b29c88334c9e3a08d2b37ec2894d2fa16d50bfa9edf481fa08c90664836947f820d8b0bc59dfb417e60c0b0f8585fac2f363ce129c89c6c4a1fa60bd37be543f6fd6a0800b07ec7ffcbef940fdbd36964f4def95f7d987087ddadefb1fff0fbb82adc2cee09ad23bed036499817b7db9be8ff0489f23d4929c85cdf616ba0d8b0bc582fcc1816096b040585e6c4d92539124ec595f63ffe597d37de98ef2b2fb0dad28bc5a5f618ee0dad0fff9d9f463c20dbb05dd8259cccf96e7d8bc58af3ce371767db7de87ffcccfb3e010fbb519f61a6a7a7da03685a02b4fb092d0556832b4a8fa787ca93ed31f4a87a1fff0fb08358450c20c6ea63ec2afc3ec20a6eaa3ece2b418ee447d867b88832f0fb35b123de561f61c4a607d069c829bc7c021eaeb03ed7ef480fb0abf05c1829babf7b77bd2a1e5bef62cce37a127365def61c4a785d0b329b1728f7b55bd071292ef415ca73bca5ded0ef4e77b4e6d0fff98ef6571a1f76a1dec38942cca1fff0fbb9b17418ed75bd85e894092ab7b0c010bae82f4c3ffe0c630531837fc157e0bbf15b882d54181a1e350f4a836043d620a2d04d38369c11760abb05bd85bec43c172bd86e987db4907a3fc106c585e2c10960bf306058242c2d365429274e9a07414760c5d04b1831cc6ac160bd85128374c2fea1f6d060a896f42d1a1ea5040d8306c17e61ff3044d8366c19b617db06b587a6c3db653913fdc8317411a60bd5063987c743f2a1e92ac9ec5fd43eda2b9d1db494e449ef1613dbf789bdc416c60cd2af1ec2d8c12c6169b05f9983c2ac7b1f6d27bc598f61406485ca31ec32b43ec61f6d15ce8eda43ea60d5d0b4d87a6c17e61ff33f2e5b0f61c4a1f050682822baa87b0aad063b590f6144a08690ba28de341431683d9db48a0ba907b0cad368e5c0f61c4a0ce51188580f62fba08331de8825cabfbb08f105bd8bbc43da22b5b18a859f76180208f107128260c19063e0106338599c12ce4e6d045d87aec1776096505bd87a1c3f8e0ca7067387bec150e) (ReplayFast.packedGroup 6 0xbbb05bd82fec3f8e0dbb2352514ae3f6249cb065b87ffc8c564c2b06428795c3fee08cf064f82e7c10be0a5f2e15959b43cbd462b8fff833842d2e0d9704ab87d5c17ae0a37049b96174b8570d530b96906ca985738ad05129efcc1aa60a050b9682ab481964bcb2015831b42dbe5dcaa015d9f2cbb960dd7064785f3c1b3e0b7f300559f2e2eae0c0f05678227c187e600aa5e5c2644152e1ef7040782a3c189e600aaee5d8a8c106e098f061785e7c2cfe44caa2e5c3894cdaa3e013a129882a93971737051287ffcb59609d705e787f3c15be097f240582814175e0b83350582cfab59750cb06a98325c196e17b706bb82edc116e78cb0bae830f4106e0d8f04ef9132e2dfe6472bc65c7cdc11ee08770fdb8225cffc550cb9c56832dcf7e540cb8fff82f7c12be0b83055753d2e10021fc10f9855d2e3d3a4cc106338599c12ce08bb0f5d82eec16f617a70f7d836ec10da31812fd25352e8b160cb70fff9f92c186e0a3705c785e3c10be17df06bf9512c81e60c6ebf25c325cd4965a4b0f9b9992c17060d5eb325c35dc2f6e089720795692e17060e0eb525d912c989608972a25826443fee0c0f06478263ce0954c4b8f1b8213ca8977f1339f95912e1bee086f0bd7829bc195e16af3825c2894112e658b298e95e2c17f20a05060287fe4f0c5578b871287ec42e6e76231be49fc4c2e0a169b361e87cbc17e6463d05499a0f43ea6462306b192c92cb17173730055162e2daa089705129842cda165d0b05028280c176e0801051282d741ba6630b05d187e8c10c61fd30fc7823743dba319910de8f8e42db61edb04ed8376c17b60bf30ff98302c1416090b06f98222c2e9608ab04cd85dac13167cb506ae8aa64146a0c350b76838542d020cd105908baf4123208a50b1c8a9b2c6175b1d04479d02c42d95d0bb4859542ada170ccf0fe7834bcd639550b8fff827fc171e1f9f04bf95c72d217480b3805959b42cbe749cb085d782c3ffe57f328055782e2e6e6a0ab705c3894e9c61ee50b3282d9455924cc0bd05df4945f22095cb505d702c11ee097705db9f02ac417166505b28ab22f81769b337895702e11ee097705db9802ae817169b05f9837cc1b367cb51a945602e3eda58432ac95202eacda1f7eb805d59b417fd500bbdf98e2b2c0170a2505799cfcaffe74bf33f148325c7a7a496d32b655fce145e172f06c18253af7e7566d057b56fce115a477d0bdf52fce8dda53ecb9f9c354c836638ad065b87cdc1c4a79f30fb28325c10ee17b706bb9f64af3e70a2530f983814140a71f3864b85ddcb86561f3871287ec495e63fc1043b8325c2f6e0d770bbb9f64cb8661705373e826da95e70e253fb9821dc3cee0c970bdb835dc2eee16773ec9970cc135a170506829d274136e0db70b6a9c1cc13ea4eb2a079d66cc1c497f738fb69a1cc10021f710712821dc3cee0cf7064b85edc1aee1777063b9f64c2e0a0d052e19825943e0a09b706db9f6ccaf721f633039950a4caba1f510ba88302c2cba3e0106419a54c2d0209f106a5821ac10760c6705338599c166a0b8914b8822ec15761ebb186c8241c3d0e0b2705438205cfc49647385fc9f64a88e7216906e95e1ce17e6176d12cc5a1ce2fea6d932cfe5c1ce7a9235ad341e581ce8f6635ad31d985b6c3db60bf30ff982fac183653b2a3d9c366c3f360bf305058206c3fd653b39e7087a32c76708d306499e272fb670dd30bc58212c1816090b274e950a4d03a0a3b1734566ce3e0a7d92b4d9c5fd4b3fa0a2505649db64a36941b3849682ab42d5a0cad3c9953ace18020e250fff832dc10ee1f770f3b859dc18ee0cf70f9b85edc1aee17773ff1970cc16aa0bf90fb2825943e0a17050682826dc1b6e220d06418f804d2a60c6705338599c12ce0b35045d82aec3d760bbb048387a1c3f8e0b2705438205c1b767e250f1a85adc61b21e95282983604e1ba1eb6bc99c5ddc144a4bd3059287a941b4a3fc106ce8362c1716178b042582fcc3fe60c0b048582b2c2db6163b0b5582cec2f360a3b064b960ccb8670e25065b821dc3e6e17b706bb82adc3e0a7fe2ac19c3894196e08770f3b87cdc2f6e0d772d3e85c141a0a09b706db9627416ba0dd33f4e85d8c1ac6603ca5e9c32dc10ee38ad36e9950f4192e1f37223e5b74e1c4a72d30fb28325cd3a6090f0f4f85cfcfb2569d3a0e99874c149e425d19085874e2f6e7fe2a0e9c23c417a6096d05b685dfc3f7e3e0106068299c11460abb05aa82c9c19e972d38600823c417a65b530f36825b41ada17d70b4785dfc1466173f04df87efc1a063e0106338299c12ce08bb055d82eec194e0da70b73836ec62220d810faa8db62b6a7794339a98325c9aa573538600823c43f22085105278243c84ba2ef0a6a9c33dcaaa575538f4a98972aaa70c770bdb9254a8aa70e250b8282f442ee16953973c8309a92a70e253ec982fe411ca0c6504b285c141a0a5f930f5b879dce4a630d9055b85adc136e505306db5c94e180208f111f099f747c02374d0f4087d543d620c670533822ec15765fdd043d837c4da820ba0a829c28942d0a1fc9372e990f2bf271e7711f08340c7c020a670b3382aec3d761f0705c382a1cd5ba0d9905aa9c374aab17d938fd885ddcffc56d939ea49db64a72240e2aac9c20043ee20b5d06e987db4bffa57b9360e9f274ac3a42033d0e8334ca8526c4319e687b6c18160bf30ff98592c1336175b049d8296c2e960c1b0b2e952749812091d065987cd43c8609f13b7182a342fba4f590ba8825342d02172930e15fc4e144a0a0531115bc4e2fea59fd20c19884cf62676d92a895ec4e144a0ca50f528ff041b16178b05f98302c2db6163b0bcd9db8ca72208d2aa89c2894d07237c91ea48eda496460c0b0b4d87a6ca7221f250ffc85a2c2fd60d1b05f987fcc1c1a08eb0b75878ecb4c60d353b719778c16a56213840087db4182a6eb530098df247a9276d90b4d87a6ca7220bf30ff982f5411d616eb23315804e144a1ea530c15ff8e144a50a30f5282814180a1ff93c3185b542fea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab7067b9621aed0f7f072b43c325c196e17771c5685edc10ee1f3706bb833dcf90e0ab6a143c375489b17c8787129066c89b217a10b3b879dc3e0a09ad1fd093302b10f0e2524cd91364136e17a105829936c1b6d7f07851287ffc87f65723298385d143eee3d9d0bdb835dc192e1777361e9641aa60f0a2506e99181c1b0a0b8504198f3ec2e26165d3d3d8266c41124622ac83c28941ba6092505628331410665e07050e9d81abc0f165d3b389281c2d357607a9038e0f4fad65322a303c28943f4a5d910bd59281e17e60d9b29915481e144a1745067b87cdc196e5e7128da837543daa6007046985b6c17e60a8b05f58386c9e966108b003c224cbce217a128da83754f7f608772bfdc2adc136e7b6b0b3b5efee16ba6a9d066985b6caf620bf304a189cc287f70b5d06f98382c17e6090b0b6d8216ca722737113668234ab3f757b93ed990beccdf6165d3f7d85fd483757efb863b95becb0860a1d2ac9984f2adf7445d0f3b59bee2d36099b05f98302c1b3617db04ed9a0746b5a4472a17dc7dc4144a0b5d04ce87db419da08ed20dd827c418ee0cc528bd879dc96f617db0fed820eced3a0bf30ff98302c13d6617107159a0746bea0bc30bbe87b6296f70dd304199c5ec1a261f130589821cca0ba0db7340e826dc1816092b06f58d7d43db21fa9153c5c5ee3ffe6e7aa8bdc374c3ffe6c1d041985c4cdcf74e9d0605837ac2e761ff50be1825caf4f70b5d1cfd8374ad4f71f71051282d741ba60df30bf98202c1c1657b905f987fcc1816090b0bd585a6c3eb616db064d820ec10b635ad39b88334c11a617dd3e929c89416263d7d0b7151eee1aee17b73df98354c19ee789b0b9a956eac7770c970bbb956eafb770e250f729ffe463014dbb851282814cc7955bb8512986ec140a1f37307e9a6eeab360ab6a4ddd05b417a971bb86058346c119961bb8f9b9faea83777cb5342e5faee1c4a70bb041c85b9414ca0d650fb2834e43c7260fd0f5b9776c99766cbb0b6a97e742cee09fd309e5b2eeb36a0c76a65ddf3e487b64fed1ad68334c11a653db31ed995f43ced70bbaacd97ceaa1770a950bd6878d48aa67e78af9ddd8ec156e0c771f008320c1a063e792b6a8319c14ce1e6704b3822ec157609bb05dd82dec3f8e0ca706738369c2dce08a706dd984ec2e1a59db0686836b4ef49613b8712859dc90460a950bd685c1482f1763b851285b54d1360ab7331e9ffb4f96a685d0b3b879dc147230d904d6908343d6e16c3381e82c8cd50a0da318c082d9c2ece1f67045d82aec3d761f3b06bd8361c1a4e09a7057385f9c2e2e17fb04c38389c122e1f7b0fd39db6aa7b75e3d2fec58f6e143a7a0aa1edc5b6c9bb209daaeedc37cc10160e0b05f98302c1216169b0b6d9336ab3b71e770b3b9c734c7fa6439360e8e0f418165d1d250e5bb6e2e6a08b726a55db6e18020e2504d68b2c4bf4a0c6504b28a47c5fe21fd906c08c2641b422be916ac881c299b7083b042d8d6b486d564db8600823c41c4a1e9d05c19330418ce166704b3822ec3d760bbb05bd8221c118e17a70f7d8205c1b7631812fd28f004e9c67c5aa9adc23c41c4a1e9d04069cac417060a8305819330418ce0a670b338799c12ce08bb055d87aec13760bbb05fd8311c2f4e0ce7059387c5c3df608170423836ec63025fa51e009d38cb6d6086ca12dd11ccab717c5b8436826c448c609d10b68836042fe21f6906e285a6410f209e4a42dc7ffc15324f9b04ab8203c2f3e1f9f062f9cfaa9f3738ad064b8225c3e6e0cf735cd859fce7d56b9b8bbb9d66a97370aad0b968257c167e0cd70b4f87cfc2d9e600b0f1f5d66e2f6e559b86bb9266acb377cf929c89f46af3370dd3041985c4c5101499b8fdb9066cf7e60b832a1e5066e144a429b047b9a2acad367bf2bb4dc2fe48a55569b86a9822dc16ee729b0b9a9f92ad53708010fc0981b2e537629b05c1878fac5370b832b8d50a6e2daa7c9b847b82ddc144a589b34559efcc1aa608b73c4dd352c14ed589b8b9a95c6ad1370df304058382c17e60c0b048585a6c2db6083b042d94e4486d5571b8512838943e0a4a212c559dfac2d4a7bf306a9950f411ee4d1abe8ddf3e4b0da7af9297c5346e13fa4cc105818319c14ce16670f338259c11760abb0f5d826ec17760b7b05fd8221c3d0e0c470bd382d9c19ce0b270f8b87bec150e084706dd8c604609208b73c75859dc7b3a501b04db87d8c19a616db04ed82fcc1816099b1ccc5406e3d3a5f150436901acd9560da3059196caaefd748ab2cd5823dc116e7bf306a985adca7d673eba6108c122a7d70c010478828941c4a44eb0b86827f499820a8305818319c14ce16670f338259c11760abb0f5d826ec17760b7b05fd8221c188e17a706738385c1a8e0b270f8b87bec108e0dbb18c09d3ac180a1ff904db94eac1b6d74ebb0b58f674e4d609b6a275c59dcf1d709fd266090364135a1e77341c8302c13b6776b04699a6ac1526476abbb5c2894180a1ff923b5c26dcf6d76e0b06db56dae80d609b110998918c148a16d115b950daec03a0cd2beb5c28942db61edb04ed82fcc3fe60c0b06c58226c2fb6171b04358266cf0aa60d8b0b5c28942d0a71b10fb18334c2db609db05f98302c113617db04358266cf0aa1fa4b935c38943d3a5f150436901ac42660d3305228ab24168a586b04ed8e0346431586b86698234c2cc60b6330789e1cc2f65406b85e98a1ac2e46089d2bd582dcc91a157ab84788389490e23fdb041282f142fe208b9241854eaeae9609b11231827442da20d810bf887da41b8a58950b4c85ee4559159ab8b61906aad357683906058276ca35708d3354e8334a835708f7045b9330416060c67045d87a1c118e0b671ece9bfd47ffe532904918270c18220a110f5b9b504c4816cab871287ca4fbb208450b4c82e6413b22ac8ac55c2894d1570af33df9522ae125a543d2b3696fccd93940ab8512822dc18ee1eb70b5b826dc15ee0db7060285a14b2f15b2b9c6882892d6570e2504b28f9e47c02220d06338259c1176) (ReplayFast.packedGroup 6 0x6b77840082d74f96a496d14d6945b41a326405058c5b5de2cee4d778b86989dc125a0cad0696822b43ffe1f77065b82894a4ee1f490f52836942eee17b706bb87cdc47c25a77055f82b5cd4ed5a7784c188f82d4ef0e25069f82214ebd95277ab3688f82c4ef0a25363b82bcc2f4a50cab63bc2edc12ee0a2526db82fe43d4a38ad067b976dc196e0b7725db82bdc144a0a050b9b983f42f6e0897064b85ddcb76e0c4f28eb56ede11ee49d739db52ede2e6a769ab9dbd8edc13ea69bab1dbdf6dc8a560a76bedbc5cd4d6ad5db786a9832dcacd94db7851296f5c11920cc9056482c94194a0da5047b92adc715a1fb7045b85cdcdd6d5eb7b7f687dc2dd6f1f71044b82bdc13e2178b06058202c130656ed063b52ade1aa60b770fff87ddc196e080105ae85cdcdc6e0b9d0bce9fcdc1bca17e505ab82c04699e0d8b05f987c2c10365a78bf9bc225c3ee209f106c582e2c2f16084b05f987fcc1816090b04f585b6c2c760b3b0bcd828ec3cea08b705ae8374c3ffe663729c887fd42e6a600b2c819db8c16c609630bee820cc14fa0972b71bc35dc2f6e1777067b918dacc6f409705ae518de116e0c970fdb821dc3e6e1f71071299f5cefae60fd053b8225c156e09f11f1087c142f160b830605831dc1016179b34fe94e44cfb20db738d885e84a6b609b6bbebdf6cc112e3fc0b3ebdef5c112e72bcbdebc225ce3e55bd78b9b833dc11ee08b728658354c16ee1fb1044b87edc715a7ad72f6b832dc2eee0a77040685edce6ad49d7854f9fb5c16bd51d7847882fc41a1e7ed784069ad5abdaf1735376d9689c1bea600b38f99f6ccb0157ad78712820e415ca0a650fb2834e412721e390f9b832dc10ee0c97346b829dcc0160ab73e4e918a43d6d68d78b9a85ddc8eae60fd2bdc906ec18ee0a0d23dd85edc1aee16b72cfd87ada8eaf17a1055b827f4fbf16b57845b87edce6af087705129055c17f20a05060287fe4156e0d77064b87cdc170649572da38258455e1495784db94d6c1b6d51579fdc8c784a34d4157a80b85c3494ae17a106bb9695c2daa663d28e69216c156d5a57863b8fee44d594a57a10b835dcc7767f173a4b87fa4192e0c77040090a1c89b209d5264b87cdc972e0cd30b6d87b6c17e61ff306c58792c17d617db060d8f384151a098d0fc085a042f821fc11a2152e5e16ba096305b187d8cb10e69fd2ccb85f6c10760bf3060585b6c2f3620cf04695665e10020a2505ae8374cff7208330b6d87b6c3e2608c505f987fcc1a560aab05f58366c18360b390bbc8f3842fba0b790fe0835f42d023465354d5325ec92e0b5cba4bc31dc9b760ab6b24bc37cc10160e0b05f98302c121616db041d8216c812f425b06695fc5e3c9a67170ff495ee418ee0bf528e359c5e192e5b172143831dab62f0c77226c87cdc13aa1ed5055b838943e0a72b1266087a7418ce166704b3822ec3d760bbb0bd387bec1b76086d18c097e9416e217712f8a836dc14620a5104db82a4c3ec6282f366387b6c133a1ff3060d83632842f16d504fe87ffc3cea6f7104698334c12c60b63307882fcc13d61ff506bb98eeaa02f0d773e738325c85ce0ab70f9b859dc18ee5b4721f385b0ced720a1106089a4043d6e764136a09330287cf0a8305819330418ce0a670b33822ec15761ebb0bdd82e1c3df60a870478838942d6e0d99297382c8c41461fc530ce85f6495b217190b48826542fe217d1040883702a5cf1eb72d959031a85cf0b83055b5f39e3fd209fd064b9d39a99cf6a7b20dd5d39e9f4e0c772be39f71c3e6e16770512838943cee09ad3ec29159cf96a0df304058382cd4f60bf306058242c147230d90b6d820ec10b61eb704698334c16464f1d3912836dc136e090505e8934128acf0a25071291ad4d0ba61bb051c8c364841a1eb70b6182c8cd50a0da33edd82d9c2ece1f670473822ec15761ebb04dd87cec1af60c0706c382f1c1a4e09a7057385f9c2e2e097b0bfd8261c1c4e09170fbd87e9c2d8e5c85152f821946f323e2ea7d3c5b547c02096705dd836ec3e6e167718f082a5417060ab73df9827f47c020c67045d87f1c2f5a56d53ce38fe843c6a09b7359582e54d44e1e76a8d3d5b547c020c8306338799c12ce08bb04dd82eec16f61fc706538339c114e0dbb285d5ca9e1aa656270b3b9189c14ee5ca78400830043ee20e2506e99802c3c9a63fd30e39ff8c2f5a0d050b82836dc136e0a933b4e93a741816164b04fe8f804190608d32d638319c3cce09670b6d822ec13760bbb05f98329c19ce08a706dd82fac1c360b0d07068ecb413e270e50b7685a04f43a0bc10419836041a6609133aa95589e156e0b832313c29dc18ee5a278bfa9162ad44f0a2506e987ffcd35651ab0b6d8276c17e60c0b069582fac1c360d9b066d85f6c1bd60e0d3ccd87fd42fa6098506b182874ceb26dc70fa685ce48b3957c7bff696f1cb58e7cb51e9f56f1e17ea7cf93d7c961b4c78d53c78bd69e71ac78f659b29c89531afb8f0bf52eed93fb2db8f282f054985b6c17e60beb070d881b2f38f0e250b829172ad38f173526a585fd4884551c7be5a91ad2c38f63fd23638d6b41b36085b05f98242c3d160e0b200e51b1eb58e3b11329256b1e1be6080b070582fcc1816090b0b6d820ec10b66322b663c5b3416a625c9070d5531e100258c70bca87f04937558c785fa9dad4143a1795341c83834e37540c7b9c385db42f6e0cb7043b8325c156e1fff0fbb87cdc968d5b478bd09136490b54b478bbb96e1c1c4a1677067b835dc14ee7c9b28e687b541baa1f0505129f21c3c9a7647065c95fec2e8a0a93046985b6cbb220bf305c298c92ec8f40ab05419330418020bd306338599c3cce0967045d87aec13760bbb05fd8241c110e0a2706538339c3df608170453836ecaf0e3c01058683604132a0dd1296c85934559209b3048955e1e18021e810fb485ea42d315b878bd09216c1aee44d8b9c3dda1c2fb6083b05f98302c2db6179b29c88234c19a6568705499aa74192e17b7065b835dc2eee08770fff87ddc3e6e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc970bdb832dc3e6e0cf70bbb9da3c9b1e0a2526bb93bdc1aa60af3043b90e3cd31e40f30f5f9583c3c7d438f851293bdc15e60aad2b135363e144a4ef7057987fa4d31e0aad2d13829dad31f0a25277b8354c15e65e8f25cd9a71c3c7d5e8fa6bb821dcac1e1676bb47c21dc2e6a7a8f2b079b5daf51f0e253247820e41a720ab7051293bdc140a0c77051293bdc15e60aad3ee39339ac91f0a25277b8354c15e60c7705569bbdae11f0a250f52836947f820d8b0bc58212c17e60c0b048582d2c1596096b040585e6c14761f3736bb85ddc19ee550f2b7b832dc10ee660f063b5543ec1fa0cb7043b9483c144a4ef705799783c125a09ad063b95c8c3ced5e0f855b8389410ee1f0523be5583e176e660f871285eb4d41e1f652c125a83e112e08b70b9b9483e16ee1fb704bb823dcc81e0a0d0bdb93bdc1aa65156b207dcfdcb7ee680f0fd8947dad01f0a25277b82814144a4d77277b8354c15e677f70bdb9729aefef0a2526bb93bdc15e6099f395356fde144a4ef70579937dae7ef0a25277b82bcc15921ea51fe09d7dc9bef5c2b053b5d7de144a4ef70579947dcc7fa6e7d39f98267ca78e1feea8fbc28949dee0d5305799ef5c14ed6ef79ece9cd5a9def08973d7b8e2b2adef16d52af682174d6ed7af7b44a85b5415ee0e2504f9835dc196e0a252b3687d2411920cc90f52836942eee0cf70bdb85cdc176e0b7707129fb34110a08f7045b87edc3e6e09772f5b8ff04165a38490bc58302cffe5) (ReplayFast.packedGroup 1 0x45b87edc176e38ad06bb82ddc11ee09770bdb9e13c192e1737044b9c23af09f1737044b8e2b41aee)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| neg 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| neg 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| neg 116)) (b8 : f 8 = false) (b48 : f 48 = true) (b72 : f 72 = false) (b76 : f 76 = true) (b103 : f 103 = true) (b116 : f 116 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 97, 144, 153, 207, 233] := by
    by_contra hno
    have : (pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| neg 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 97 ||| 2 ^ 144 ||| 2 ^ 153 ||| 2 ^ 207 ||| 2 ^ 233).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h233 : (2 ^ 233 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h97, h144, h153, h207, h233]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 233/2=116 by decide, show 233%2=1 by decide] at ek; simp [b116] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b48 b72 b76 b103 b116


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1303ff42ffa07fc1bfd05fec07f83bfa0dfd02fe0cfe827f700fe0f7e83bf42df80dfa1afd82bf07e341f1a178c078d0dc6f05c601c68763405f81b1a058d86630263439fa0cfc018d0f46e068c1a8d0546813f063f4051b0e4606468123411f801fbe1f7c088d07be85df01df436fb05be01be875f401181e1a170dc3618161a030d0e86068681436190c090d00868783038340c1bc3418141a020d0e060606835f6040c180d000687fd03fd42feb81fd06fd417ea03f41df506fac0be80afa19f50cbe04fafc03e812fa017d0f7a0f3e83bd616f406f50d7a82bd00bd41cfb873d019f434fa0a7c0cf5013ec09e838fa08f5063e023e861f787dd021f41eea177407750dbac16e800fa03750fde06ba865d707de0bde839d40f78377a1c75831d011d410ea00741fb5f07da05de85ed40f68376a0bb580ed076d41b6a05b403bd0cdae09b401b50f5a876f036f41d6b035a02de86ad41568056bc3968337a0cb504de0c5a806f608b41ebd005a87cd03af40d7b83cd06af42e6a07341b35059ac06683a6a0abd069a029afe19340935009a878d038d4057b031a0d1a828d40468386a0c35c3978086a1835041a001a832f61fd40fd50bea812f01f5437abc17a8317a08bd005e01ea87cf61dd40dd502ea8675027541e7b807507b541daa06d41ad5056ac05a839aa0cd5026a0c6af8235003543eaa0f54175503aac36a816aa03550eaa06aa815570caa04aa805543ca82e7a0e5581950695414aa0254073de1b3c1c55062a81150615410ab002a059e80cf43a781a7a1795c0f28372a0b9501ca0eca816561994053d0c9e824f07a57e013c02950e4a832501254312b044a004a87c541e282e2a0715c3628162a03150e8a068a81456191409150f1e8045078541c2bc0c28342a0e3d050a010a870560c140415031e868f028f4047b870f030f4087a081400150ff2c1fc82fca183d041e001ef87f701f941fba1be403e50ef2c1bc80bca19e504f200f287b970bee077281f7435c815ca02e586f70739419ca04e40bdde18e403dd0eee823907d941ecb0bb203b286d9416c806ca1d65c1ac81bba05dd0cb20cee82776096401650f32807703997f81990699414ca02641c650632c08c830ca086500320fd287b7707d2076e81b7435b815ba17a581e906e94174a03a402dd0ed2f02d20cd28269403483d4a0ea581a906a94154a02a41ca50652e04a418a504528029073743e4b07920b92833740e4809bbe18dc1b25046e82c900c943a4b02920c928249401b8024a1e25c1c480c4a1a2505120112870960c2404250c128209000943f8bc1f882f8a07c50de205e280f161dc40dc502e2867107d74138b807107b141d8a06c41ac50562c05881eba175d0e620662fc0eb8098a18c50462006287d161b5c0f450ba281d106d14168b80d1075141a8a0544194504a2c02883c8a0e4503220d2282917809107114188a0b5c044501aec3088108a1d5d00220fc283e170bc203c286e141708070a1d858357036140b0a055c1985f04c200c287a141d080d0a1a8582a100a14390a0c8404850c42e088400850f8283c105c140e0b0d82058280c143a081a0bc0a08320a090500820f028381606041a050502870103014080b860102014000a1ff80ff90bfcc0ff037f2195d04ae05fcfe03f81df906fc817e067e413f300fc00ae87be43cb81cba065dc1df02df206f90d2e0d7c82be602f81cf9067c813e063e411f3c01f03ef20f790bbc052e81de61b78025d0e2e82de00de418bb8117061743af20d7805790cbcc12f002f21e79073c033cf869e0217414f202781c79002ec3f3818f20f9d023c0c3c821e7003c0fdc83ee42f702f3a079d81ee06ee4177203b81b9de0b9c039d0edc8767036e40b730cdc06ce816741370333a099dc0d7035720ab90e5c00ce832e61e9c04b90c5c83a7002e7e1f380f390b9c81ce01a743673059c019c874e435381a720a9dc0a7032720939009c0f1c838e60638029d0e4e8327008e43873c187008721839041c001c87f660fd817d903ec812702f6407b38776037640bb219d809d900ecc31383db20ed9044e036cf86b602b6405b2009c1f1d078ec39b02e3a071d0d8e058e81d670dac05ac80c7406b03ab20d5981560656412b201581e59e1d1c0e59068e81960147434b3052c012c8647438b0123a0c59c08b030b20859002c0fcc83e66011c179903cc878703267fc1c3809321899044c004c87c660f181719030e86c606874143b808707074183a0d1805190c8cc12300232041d0f0c0c0e838678186068641432081c02190e0cc003818321fed020c0ff483fa70bf403f486fa417d007d20fed877a037a40bd219e809e9f0bf603f686fb403d01dd20bed81ba06ba415d202e81ce90674e04e818e90474803a07da41ed30bb403b482da406d03ad20d69e0568196904b480fb079a41cd30ef60334869a414d004d21c69c18d008d218690434003487ea60fa80ded0bd481ea06ea7e0ba803a90ed4836a016a4335304d400d487aa41d500d521aa9c155005521ca906540254862a605ec08a90054867b07ca41e53c2e500e5209ed0d94059480ca61d280d290294864a024a40253878a038a434520a2802290e14c1850105200290fe407e4f85f201f2437920bc803c90ee4c03d81b9205c90ce404e487bb700e40f6483bb40dd80d921ac982b200b2439920cc804c9e1aec18c905768232003243e9307a40ba481d24369016920349c3a901a9205490ca404a48792602ec0e490324869202927f0e760124833b409d831da08ed87120312401da1f6c04490c24e0848004907b687e203e242f130bb603b681e2436d837120b89e0b6c03890ec483620162406db0cc404c4875b403103d120e89c0d101ada056d0cb604b686a26016c1e6d0736819b00a27c3910191204890c440444802261f080f090b8481c206c241613869b00c2414da1d08026d0684c0a1038da190904840084f0f04070481824341014120209831b0702408da186c086d0204e006c18090fd68202000241f5b0ff807f885fc40fe037e3f05f801f8877c41be00be217ad867c027c40f5a01f01ef10dd6e0ef016f1037886bc02bc405e30e780678813c431e011e200f1e1f700f710bb881dc06dc416e301b80eb8835c40ae032e20971c02e03ce20e7103380d38829c602701c710638811c061c7c10e000e21fb107d80bd881ec61bb00bb101d8876c036c40b63866c026c403621eb00eb10358c3560156202b10e580658f02580c58822c401603e620bad80eb03cc42e621dac073106d6e1b300b310198816b074c41a6302980c98824c402603c63fc33581c6206310d180518808c60c3009ad0218806b07ab4306383ab000c40d5a0fd01aad0be8c0fa037a20bd10556015680f478774072b4195a19d009d100e8c3da00da21ad1056801688734706680268812b431a0315a08d1803407d441ea217500751f04560da882d4401583e5a0f2d8754035440aa2195009510b96e01500e51032886940294404a303960d968714418a008a21851e08500b2d002887e403e442f2301960e96834b40a583b22192dc12580b22199104c800c887a460e90012d034886a402a47e02901c910f16812406244112300480f88838b41e202e220711c3620162203110688028886446091001110f088384018443423c0c58345a0a2d01080e0883046041018110ff083f805f840fc386f802f8407c2022c1c2d0616c3bc01bc205e102160cf0f8278007843dc20ee006e10d70c15c0305a02e10e700670813870c700470803843ec01ec2176181d806d8416c203601d61e0d6005610cb0820b000b412c30fe600b083f341cc00cc21a61c14c004c21c6106300be681f361bcc046105e680f307737f06e60c30821840b98339a09cd87e803e84039a17a007a10dd0e0ba003a10ed083680168433430f66076681b34134003421ea1e1acc0ea1035086a802a8405430e500650812843140114200a1c1598059a172103900d9082c8603201d210690873306487c124002421e21071003108333604cc18cd0d108288070841843810806084104208cc00210fe0c1f80019a17c103e00de0f05e00fa680f043b801b8205c18670027041e9a01c01ec10760e06c01ac10ba682b000b0439830660026081d341180369bf00600fa083d041698069a1d4d8353015342e8207401b410ca6e0b4003410ea08253035040a8300a60ca0825043c981c9a0141e1e400e41032086900290404830e20062081104308010820041c3f001f02178103c00dc082e0603801d8106c0816006607c130003021e8103400d4082a061c800c8102408620022040c9b802007c041e021a4c17010380c3600160203010e800680f02800526809343898189a044d861306404109a090001010f00e0e0006010d008280008043803060002008600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eed1c844eaa63b0e17871954c2d6c29b61e6704d3894a2695317351254cfdc4715308950fc04a2a63f6a1d41048a482a62d221f809f94c761c2f0e0b5b0a6d8799c134e3c409994c2cc4290123298a6d85e1a7a5316250f9c8735a6a5314db0ebd494a62b862e4104e14a4a63eb615bb0fc4484a62aba36b10f4c8f0a47f921f7d0a9a856f4107922298e8a85cd278530c011b5887a647f9215350a868770429421f809fe4c30042aba15550eaa8ef26107a17a90fc04cf26144a1e930ed982ecc18a535c98a78825ec16f60b5b056d852ec3e7622a10e8482ac42ee13ac98600855742b5209a91e64c20f42dd21f809a64c30046d621e990e74876a43f0120c98600875843cc21f809ba4c264c2d2630d118e082b0a66931c6d18c448d2612ba1e93046e8537418a525498ead82d6c3bb529498478851c410e21f090b2482fc26c9308f10f4985c74163a324985f8877b418a53c498ead8236c2db60b5b0a6d87b6c2d4e15670e938be26780225889bc4c756c11b616db05ad8536c3db616a70ab38749c788125898e468f10273130c530e9985692631316db12808fa263ab608db05ad8536c10ce156719b04ca26124e3d711e44c536c157622a09a44c2d6c4913086705494e226180214bb055d82d6c29b61d3b046d89c263ee23b098fe887e0256130b5b0a5d4cc263a3a151d1e84c23c43d2615ed04f68e42617e20c53058587dcc28b53e098584874225c132c090bb88edc4296214bb141082d6c10ce33609604c74ec11760b5b0f6d8799c2cce33609004c23c43d261ceb0575829cc3ce61e0b05cd87aac17e20c530ef6876d24be30c010aae8dac42d4216e91f78cad843a692ef18546822543a6a32f10f168563265e3099304ce8de8279e30a250f49878146b2217fd0b898c3c63ea620f18f198314a7ee3155d059a85cd43eaa2b609db8c53c42ee21f710a588ef027ae30c010a788589c124e1d2705ad8536c3db61d3b055d85b6c2ee21f7105e887f4444e31d090a5887e0258e3155d04bd85a9c4761387186008589c3a4e0b5b0f6d874ec12f616db0fb887a64676309c10fc048ec62b8609c316d8cdac43d3216bd0fbe820f253630c010e9d825ec2ee21ca11b58c58943e7216989d58c5d4c11052ab185ad8536c3a761d87055d82cd445420aa10bb84a2c6166a173504e18570c2efa0abd041e49cc6180216a704d382d6c29b61d5b0a5d85cec2f0e37d09c98c30042c4e09270e9382d6c29b61edb0e9d8761c157616db1be8488c618021e670ab382d9c16b614db0f6d874ec3b0e08db0f5d8df462e6a1f8111508fb4257a30b5b0b534cf461802086705338599c16b60adb0f6d8756c3f0e08bb12204fb462b821f709768c30042e7617871d68c5dc415420b349968c5a9c134e0b5b0a6d8589c3cce1c671c504a346123a1cf49868c756c11b616db05ad8536c3db608670ab38749c714123518ead8236c2db60b5b0a6d87b6c10ce15670e938d2427ca308f10f49874ac2e560a730ab98782c173616eb1fc8879742cba38518f7685bb460a30bf10f8e8314a7f2308f105128772417920bf09dc8c2ac43a112b918576879743b6a314105754b64614e60b9a9ac8c28943c0a17fd0aea87c4c3e563e9185b98566a5d2309f50afa82cb24d230a6b0f3982baa552315730b754ca46180214f10be887744634134918aae88384132538918600853c43cce156705b382d6c29b61edb0e9d8236c3d762fe09188c300429e208670b3382d6c3db61d5b0a5d822ec5fc13e118aae85a4c15261ee30af18af84107932118600853c42c4e09270e9382d6c29b61edb0e9d82aec2db62fe18bb887dc43f020ab112504af862aba09930f5e87a8c3aa61e6705ad874ec3b0e17710a96874d27dc30b5b0f334bb863d6217550bb88c10416692ae18f6d87ac47f0122e18b1282094153a09c89a70c7274139124e18aae85a4c15261da31210483862d260a930f718578c4ec31d530f51820f256c31f15041e4cd862aba09930b4982a4c13461da31cb0ceb043aa529618aae8264c158638a10ba18750c64c1266194508264a74c316610ab087e0264c314670ea9820f43eb61fa30593876f270c30b5b0a5d88a8260c3155d0b4982a4c3b4639c09bd0c5334159a1dd30b0e4ae862b4a33a1856282fc247430c010a7885dc43ee20ab105e887f4463431d090fc082aec29b608da9b50c799c50420b5b05588ca863a7617709150c53c42c4a1fc9041487422494315d10e844e286578209929450c5a9c134e0b5b0a6d8799c38ce27218b4982a4c134634209990c264c2c4e092705ad8536c2d4e08670ab382b0c2d260a9304d188f026c4309930b538269c16b614db0b138799c38ce29c09a10c7b8c3aa524218af1820f270431c83041e4a08629e21e6705b382d6c3db61d3b0f5d8ab0277830bd10e844af0615263dc111e0c22cc3aa53dc18aae85a4c15261ea31ce0c2df4107929c18b498c7067d8221c18ae98754a7d83155d0b4982a4c397a3ac18b71820f255831d0905e887dc2458314bb055d82d6c29b616a704938be042b8530c18f49879ac17361fcd1ba0c547418a527418f39829ac2c992b418b768314a66830c0104ce822843d6214b1055087a742a1929418ab9859aa62831e730f55485063a86083c9f20c2d6c3a752e418aae8264c390616831b804a9063a3a0bf09920c570c730209c29e20c570c5f0209c29a20c72c43a1124418fc087dc42b8217349820c7cec15b61f869fc0c22ec2ee12f818ea1855741326083d0a4185d0c3aa523818ba185a0c3aa52d8185128231412d21ed89cc0c557413260b430fa1820f429061d529b40c28943b0a1729052c4aa062aba15c304e182a0c1686083c9a40c28943c723b009c40c5574132615c304e182a0c3d063701841e8550c3aa53b0185128231412d214d89180c30042aba09a90ad48e0024a031edb0e934e40618021e670ab382d6c29b6097b046d87a642d3209a90e7487e02440315730a854f0062c4a09930fd9821cc3aa53801841e8a0063f0230018e9387b6c2db5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d90aac4c6563d061d5290cac7dc42ee20bd11dc84da563f0226958ead8236c16b614db0e9d82aec42d12c959b58853a4107924958b12825ec16f635c905ad82b6c10521d5b0a5d87cec74c92b158afd8581c39721ef89e8ac58942aba1fff0e3f8295c17ee0b4f048f8217c297e0bbf0f17820fc127e148505b08255465123b651f7849056391a08c304aa8d9e44ab1201584d487e027fcb1d6306294bf9616b61efa9bf2c72344fcb30f919448986257cb1f5b0f034cf9616b6160691f2c72346b4a29690ead8236c2db60b5b0a6d87b6c2d4e15670e938f00455013ae585f8829cc3c1532e58bb482c6245cb3fa50efe87b7259cb0c010ae0877043af138e584c985a4c152615a31a104fd962c4a1f0512dc895924ecb0ab90f3c4ed963b0e1f8705ad82b6c3ab614bb0f9d8959645423a649cb2c756c11b60b5b0a6d874ec157622a10bb849996168a0c329d32c300429e217710fb882ac43d621d090ae887e0270cb09930b4982a4c3d4634209fd2c25742e32147d0f0c49e963f3633c89dd2c234439112ba58e9087e02674b1d450aac48e9618021d210b90830e26b4b2559175289564494a2c6898d2c2d6c2c4d21a592ac8b1a45d4b1d871b52cfb84780126a58a5a82432754b15c30b2387d6c3d4d22a58ea985d0c3d852ca59f708219a694b25591252c589c16b61d869452c29cc173633c89052c75247e4b1ec506294bc9629e2162505a4853243ec92b258a78858942d1217890fb24b4961326169305498c184134608b304938754c5c4b14db0ab34d8962dae1639056b4e896144a095d0f4982f0c2f8608230e5787dbc28de1f2f046287fe43b0a17790adc89f162d960a730a654af1629e209930bb6823b411992dc58512871cc12e60a730ab985f2c3f362a849f62c260c158616a704d382d6c29b61d5b1162c589c3af638689662c7f6c28f616fb0e8888e12518b232904d34c316144a1d850b948e5143c31374586008589c3a4e0b5b0f6d874ec2db617710fb885ac4761139458ec582e2c14e61e730ba58732c6c8b14b90adc499162b4a3a45853985f2a548b17850ad24c91613c61d529122c20cc3ec93c458b6982bac3ce60a5a9222c799c2ace0b5b0a6d8219c124e327897c2c314c5b221cea93c2c52344a513b858512825a4118a258491c2c557412b20b590b5e829a24b0b0a250ec285ca43c3221858ec585e2c14e6157305cd820ac550b33c90ad24ca1639961e7305c54f2163ffe1d371a42c589428e61dd71442c7b9c610b39f91bdc8f41445421537055d87aec29b61edb04938ace27a0b15371c824b4162c4e387105ad8a6c2720b3d7111b44a41629e217710fb885ac439620bd11c4487422740b0c010aae874ec3e760b5b056d8756c16f636b10f4c8c01639d20ae91de44ffe6150a1f0505374dfe629b6092693fcc5894150a14850a974cfe629e209930f42826147fb135f985ad87b1a4bf33e410b134e7e62aba099306118dee42d253ef98402823142b4936f984bd85b6c69913af986258552c437132f985e08520245f308010ad085e84290134f98b1285d946d423c00947ccfde42c4930f98ec38e18461d13f798f418751416b1377984c98589c124e332105ad8536c10ce1567054985a4c3dc621c094bcc77f45bb131798fad82cea42f3173b1f3cc536c134d2e798a34875e26cf3160d1e348761a74f308950fe88533264f3155d05498fee42d252c79859f826b417bd2479860087dc42ee215d1103cc5ac43f013fb98ed18bee63bc6083c9bdcc300410ce166705ad87b6c3ab614bb045d88a8466d125b98600853c418a20a5105b8486e6133214d89f5cc5b8c13652eb98b538269c16b614db0f338719c66c122b98a5d87aec16b61edb043382d9c692128b98aae85cd4166a175505aa89cc4107a0abd0ae14ace616ce3360999cc55742e6a0b350f8a8c1a26a7314bb1c448e4e616b61eb119504c4e63fa22ef105b84f8e62c4a1d6505b2879943dce3238951cc2fa415f932398f1b880e244732ee104aa895643b0e0b5b051d8551c2b221e0c901cc775c47b13fd98b578bf662f4608310b49879e457b314670fad87fea47b33b1916cc8a3625bb31efd0f6e4d76611e20a250f4987e14108a390890ecc2d6c39cd3ed98a31830ca5db30a25056285b147a113ad98fc28569255b31f5b0fb3830ca45b30b550e31820f259b308a90f6e4d3667c821d5a926cc7cdc135a0c36946cc300429e21c8d12ac8bb843b0e1f8705ad82b6c3ab614bb0f9d8bf825ab31667157088c424ab31c8d12344e566151a155d0b9a82cd4162a3068972cc799c39ce1f6704d385574132620590e618750c2e86083d0ea987e8c2fda0c32902cc557413261c830b41820f43aa6149d11d44ce66103a0c3291ccc2ca43c313d99858887e225b330c010a78831443ca21ff10aae87dc416761f3b045d87d6c15b61edb0e6387f1c3f0e16671f088583c135a0b77190c8cbc43e2a083d05aa8723416693b198600853c462320c510fbb852b4155a0b770b078b0243ee131199d0c82ab4135a22e905ef4d866391a26199a748557274333c19110c82cfa64330a8d111448866703209929e0cc264c295a22e90b1f8e066391a3be91398888c467a216931c508c70439853be98eaa8bb44166a14db0fc382d1c144e09a70ab382b6c3e760a670bb88e28466823ec10e614eba63d260ad30a698296245d3155d0e468c3a469d31735059a87c5451d31555041e4c3a618021d870fc382d6c15b61d5b0a5d87cec66d33b71138448da67d122c0906008b8244e11256984158569272d309550f1a4a5a674c20c0098b4cf1a42d4d216991508f9a676e223a09734c557440d229a89334c799c134e38809534c26f41079326984788daa43d253c6985ad8551a58d31c8d1f94891a612aa0b349c34cdac450d33ac90f4c4c1a616aa083c9034c5e1c108e14db0f6d8269c2ef623b095d4c540c2a4616d291d4c5f8c2a8609b296d4c31142da535a98400825742dca1e8c94d4c2eb42e6a0c0105d6892a25d5317150fc04daa62dda) (ReplayFast.packedGroup 6 0x15590aec87d9245fb25cd0f4c4f3f6396209f8967ec25ec15f616a70f4c85564437a25cd05cc8236c29b614fa93bec52342b853b7d84c1820da56fb16a704d382d6c29b61d5b0a5d85cec4b9a3e6894bec87642d4d317d8e4c85c843d313e7d8bf68fb625cfb24950f4c4d9f612f6157b05ad87d6c3ef616fb05cc8556258fb098305468570a48fb095d0f4987f0c3d19307d8a7887424152227bc97dec7974657a165c93dec53c42c4a155d0ead852ec3df616270e848eb24107a17c505a1830e2437b097b057d8e654393136bd84ae87a4c178617c305894caf63dda16ed10f64f2f62d4e1ea704d382d6c3eb614db0afd87fec38ce1e790a498778c15713b3d9f1e820f2567b3d3d0fea880f410693d3d8e9585cac14e615730f0585bac63b9313d8f48857a418713e3d8b138249c16b614db0b538559c78021ec2911ec58942bf616070efc82fe42a0a1cb8941ec30e43d221f80901ec200428e208710ba08248429013bdd8a788589413261f651b9a85f143aa61d09060e87a8c186531dd9f2e8797243bb0b9905ac4fb7610021f0d13364db7652ba0c00936ec2894170a15ed0bf08722245bb088d0b2e4f37629ea088c966ec59ec2c0e17e90efc4e37639d633ed186ec29cc13d520dd8512854547aba14a90e8c85c6416d2172511aec52e413713d5d840085d042a29355d8b86876543fa9395d8a8a85f5252bb17210bf44c57613263c0111524f9765292165c972ec5a6c463a099a932ec7a4c15da1e5d0e7585bac14e6157305cd8266c70bb17130f898c17612c6205d8e918314a7f3b1771123c8d1026f3b3c011e2049e7651521db49dcec247418aa1fcc99cec589c3a4e0b5b0f6d8dbe26b3b155d04c98280c2c0616c298cec7ffc11be083f05368f4526d3b08d50f9649a763ab608db0b6d82d6c29b61edb0b538559c3a4e38809c4ec5b9c2eae080104ae89ab4623a14e50e72877543a56172b118ec29cc2ae616eb0f2e85974723b15ed04f6887b2623b0a2504ae8235c67da1e5d0b2e82bb42bda09ed10f6829cc3a561f1b0b4d889b43dba16fd041a87f542fca1e7d1eb68744c2c0a16a299f6c200412ba1ceb0b75829cc2ae61c730b958f9b263db16330f21487b611e21e930f0582e6c60a126ed8bca87f5275db1e9304f5877ac14e615730e7587e6c6ed924ed8f49874ac2e5630ed8539855cc173616eb1bb6c79742cba09ed1ba04adb63cba33090b2e48db6665a1e929eb6c200412ba08550f3e8520452db17130e39885b614e6169a9f36c89b43dba16fd1336c7f54106a08550bf28520244db0be50afe820d258db0be517964d1b62c4a1627049382d6c29b60887055d8beb645421f649bd6c200412ba0aed0ef28ae443cba0ae5045a873ac4b5b0a730a554e6b63cce0b6705ad87b6c3a761ebb1150875c24d5b08f10f49827ac3bd60a730ab9873ac2a161f9b1c56c79742cba15ed04f68c1427e5b1e730a954bcb6144a1e930bd9857f4106a332d8e9585cac3e560a730ab982dcc173616eb0acd879742cba171304f6883c24c5b25f505124e8b65eaa0c009516c23c429e21ced0af687e24685b0bf1042487422705b1e73040d4a0b612ba0b9b14e687e6a7f9b149d04d94bf363fae1cad051b49f36116a1db49de6c300429e21625059088e943ae217c51de0497361802096113aa4a73614e615730ec5877ac691a1edc9b66c30042c4a155d04c98d88413863d8d04338519c38ce166705ad87d6c29b61edb0ead852ec2cf61f7b0f7d8739c2b760aa70e43822ec4542200d0fc08fc3412c21cc10a60876643ae2204d0ed287f4c2fb208390ea982e0c3bea09dd1426c26cc2df21fe89026c53c42c4a09930fb28bc943f8a1d090ea985f4c3f113d8d8aae8264c511a248d0b138789c124e1cbd0ae982d6c3eb614db04438729c13f60abb05c188a847e19348d85fe8bbd2491b1625054285a4a511b162504c982a1453813f0d8a788589413261e830ea987f143eca15450b2c87424132208389286cbf942d4d390d846d8a4365c4a3c009886c219c2ace1d2711064b836100208f10a38821c416a21751187a488362c4a1c851ba44b036114616a89a06c72f41079240d8be2830e2701b162514b482a1446a1200d860085894132617210e9088e943fb21fc518ca876627beb1ced0fc44b7d613d60a730b0d497d63b0a14589cfac2fc418a60a4510fac7b142b493ef5845e85c625deb1ca90b8c4dbd613921d08937ac27b47e4a0bf0957ac23c412ba09d10af685c2428ea09150b9e878f43e2530f58a40854c417e13f7584ae88b942e3137758b128264c3b4a0ba50ae287f143aa61e670ab382d6c29b617fb0efd89d9242eb09ed0b694f9d63a120ab90518879e24ceb16271d3ac799c4b112a758400825742c5220749e3ac55cc13352c75851282c8c2f0a16d29c3ac56943dd61f730615481d61002095d0514878643c1d27b58a78858943e0a08310fb2875c43c8a3b909adac230c291a16c29cdac300429e209930b708578410ae1557044b8754c151a1d150f3385dd416b60a469a5ac754c107a38b59bfc8559a516b3aa50bba4c2d616b61d5a905ac53043ae20b210fc04dcd62c4a1f430fe282b0c3eca15a7056d82a1a5a6b0c010a7885894132614650ed28d3547daa1f810fe885304506a17ed0ff68754c3a121f43055882b0c42f21d70941ac264c67aa1d530fa182b0c3d4e1f5b0b238af56291a08f499eac53c42c4a099305a282f4c3a121ecd05588731c62f21d709f6ac30042c4a09930b9087484474a0bd90fa1876643a8a1d529a6ac30042aba16c10e4a87e04107a0b4311d24bd562e421d2105ec49d5614c21f809daac5a9c3d4e09a705ad87d6c29b614bb0add85cec29e21fd1192a82ac43a121611132ac7fb43f113a5585ad8589c755132558b1282dc412ca1570962ac5894160a09b105b84e15675ca1cea942ac76642fb130558b128521476c93f958ec382d6c2c4e1e671e008eaa2572b2ad90f534ce5676ca255891cac3004651225f11b4a4d65616ce1edb0f5d4e6561586))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1719058c8d8ac129a1e4d045e85bb415da1edd0b548314c3c2a157d04be859f43b721fd50f128567416652feb8400823c4144a095d0f498a8ac2e0214e10570858043a0216f10f78898ac2d361e9b04cd8566c3b360a730f39855cc16e61f7304c585d2c179615ab0fd5827ac17361e5b0ef985a2c399615cb0b15829ac105617ab0b7587e2c3e56160b0b8c82c646c5632ab0b7682bb418a631ab0eae855f412fa0b690b3e85aa429722bab0ace874cc2a3a1fd50ad28d6a43c2a1eb904a64aeae144a1fff0b2e82ccc3dea1e250446876e4189a17d498d5c289412ba1edd0e54829142b4a16c50e6287da26557095d052e8bcac3dba1ca9045e85534149a1cd10f4682f3410e12f2b8512825743d261d5d05b4875a42d52312b0e99854742b4a35a90f5c8793262570a250f498314c138a2a449b15c5c8c5819262b8f8985c8c68152a2b84ae8b22c60560a730ec585a6c1632171304be8e1ca60571e930e398782c3f5609eb05cd8cd2c7b961f1317c5881727b97080104ae87a6c1336159b0f39855cc16e60a6b0b7587e2c3e560a5d0b8c82c64619614810bb4854843dba08bd0bea885ca619708010f4982d043e82164d0aa687a343a46374099a5c200411e20a2504ae87a4c3dda16ed05f88314c3d8a2f8b0f4d8266c2b361e730ab982dcc2b96082b0fc5856942e320b190522872a4409714a91b3187b725f17171304b18e1ca4f170a250f4985d3c54ea1d8b05c585e2c3f160a730f39855cc16e60b9b0ae5820ac2dd6159b0b8987c4c3a4608a316794f22e3d8a23a29645c200411e20a2504ae87a4c29ca16e50a2f854042eba340b0b4d87a6c1336159b0539879cc2ae60b730f0582e6c2d160a6b041587e2c2e3216a9045182534149a1f090f5c85bb44365340b851287a4c2e261f130e918228c53e616a90b8c8762c1716178b0539879cc2ae60b9b0ae5820ac2dd62cf294f9c28943d260a8b0b4587a2c14e61e730ab982e6c3f960aeb0ee58b3ce18a609330f198569414ba1eed0522483ce117a0aa917b9c5f542a42148093b9c200411e20a25052e87934149a17410b54853443d720bf10aa48569242e724331c3985a6c1336159b0539855cc16e616eb0fc585c6416322eb317de4e1ce11e20a2504ae87a4c3e2630d30b918748c11461eed0f6e827ac3bd60a730ab98272c2f96150b0fcd8e7d243670bf110fa8314a5d67080104ae87a4c3ffe169b0f4d8266c3b360a730f39855cc3ee61c730f05852ac2b561fab0f35827ac3a361df3053585eac2c162e0d0f9a87b74111a1ca90b91822f4155238e30a4087a342c4215690a9087884123a1ef518f6858b2486708f104ae82bb461a6169b0f4d8566c3b362e5d0539879cc16e61f730586871cc3c1614ab04f5877cc3d560a6b0fc58582c5c1a08b50f6e85c6439521723045e82cf41552154d043a85c2439a130d384ae87a4c2e261f130b918748c3dba09eb0ef5829cc2ae61ceb0fcd883c414b9395384ae89e4c11ba14dd19298b94e3f16345305b98748c2b361f129929c25741632256304be8a5b268a71e930ec587e2c14e60b7305cd8566c18a609630b8949e4e126e3e129dc9c2e543fa92b938ba1826ca672714bb15e882aec3d7614db0f6d8249c16ce252898c9c2bb43e1a1e5c9f49c26c410da223d0efc82d6c3c0e1d3b0fad85d6c397629691fb24924e3ef61efb142a4a24e180216250b328f0043cce156705ad8536c2ff608db0ebc85f443f012d1384d8821b458aa3e41111e4a44e3ab60b5b0b538570a7c27080104788289412ba1e93107185c6416321f291171829cc2f961ceb0b4d8daf42e261f130f6e8748c2bd61deb0bf5879cc2ae61f730e458542c3f36177306298520412661e330f10858842b4a0a5d0ea48522417e122e384ae827ac166e1edc9a71c7d6c2eb61f809c71c2934129a1eed0e684838e12ba1d8b0fc5829cc16e609eb0acd8daf43db923638b91822a45ac71f131ac185c624ac7216304004e58e2fd614810fb985dca42c71719058c87ca46cc717690a404998e3cfa17d49d31c29cc2ae609eb0bc58266c58c71edd058c8918e12fa17129c31c29743dba3063986e873aa40c7148d0ba18730a5f473b3d0aae4de8e2fea25a293d1c23c4144a1e0b19d088e8e3d260b9b0f2d82ccc18a525a38a78826743aea177505c4828727d471f9b0a408da8e2ae609729351c5b1418a53aa3851282b5c12721cd69151c2e8c3cf13ca38ea18778c15f934a38ad1830ca49470bc50ea94e28e29e21d750bba82e245e453f238ac48af525e47099304ce8774c14393b238bfd8ac8e67ca15f89991c832470d12323843485d627a4709110fc44b48e13260911060e89d0c3aa529238ab38536c11b629691768888c26c472ed113984988e2aba09930ba18750c69692223855085432784739830eeb87b9c2c4a14d70beb87d5c106e098313e1859143dad27c38b12854dc7a861fa50f1b87b5c186e17371ce14970e3e92150c9ce1c5574132622a11a36852ec2d761ebb05ad82b6c3db60afb0b5385d9c39f60b6705618f9f43aa61f430aa182e64107a1fa90aac49d0e6e6a3b830fad823ec2df621dc9ea1c78dc4a86277c9aa1c799c3aa525438a7885894132616a70f538569c16b61f5b056d852ec3cce15bb0fb382a1c3eca1ed7061b85cdc7cfa1d53041287424146232029bc1c2184290127838ee2874227707162504c98521c3d4e1f650b5982b0a6b073e910fc54960e173209589cc1c58942cca15371dbe89c0c3bae3a83041b49a0e17da1e5c9d41c535c2fae1e370b9b8f0043cce1d6705ad82b6c15f616a70e7d8ac0c2ab235b505cc49c0e29e2090916014ac0e3bae17370f6b855743f52220305ad85a9c3c6e3c010ab38536c124e3a03041e4980e16e61f8a9d01c52343a8616c29901c24444ca922038f33878dc78012c038600853c42dc209e10a848555c40070b591e008fb8415f537fd85ad85fea4ffb1e670ab382d6c29b6097b046d88bf25bfb16251150897347d8a1e990abd875ec6cfa1f5b0a6d85bec390e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x230f041a4cc3e6aba1edc9187cffdc12b93d0f8e758dfdc2dd5350f94b48d8da4a1f0c010a788589415821fd10a6085b043ae2296105588be043a1236cd0aa28960a581f0aed05264d03e13fa26ec9207cd6dc462e09c31c408803e594a2d249ffbc2ff413fa1edc9bfbc29cc2ae61c7306058b7da67ef15690a4048fde53ee2c709efbc2bb46f6d2df78400851c410e2175119944a7de16b63a7498fbc5a9c134e0b5b0a6d8589c3af63af7906489dda55ef1d5b046d82d6c29b616a70ab3894a249ef2b97163882d6c3cce252904d38536c3af627779b588dc5c3d312b778b138cdde16b616a71ddb4f5de1802155d0b5387a9c134e0b5b0fad8536c3ab6147b0ebd8a5a46d621e9919918e1dc107a16690e7e877042a693877860082c542f522e370a9a4fede180230050aae4dede161a091d0e2e4eede13863f170ae14cede76ca28b891dbc270c470215c296dbc7b9c4b6d35b79d1b8264a4b6f1f5714b44e6de656e15c30b538269c65a20b5b0a6d8f8f43cce1c6719ab4cade6c421c831e5bc5a0c4c4609c29a5bc793c2e9e2a67153a4a2de2aba1d5b0b6d8a44c16b61edb0b538219c3a4e09c30b4982a4c16fa340c9a9bc30043b8217d1053c4a4de180236b10f4c876a45c6f16a10fc04d8de13263fd71d1bc589c124e0b5b0a6d85a9c10ce1567121bc270c2b86169305498574c47813fd78aae8d55c16b61e6712eb8719c14ce14db056d8269c3f0e28b092ebc5a4c152638a11f6b8a31413853ed78aae85cd45cae0b34936bc835c18013ad786008589c124e2ab11c984f35e1802355705ad852ec3cce22a119ab8835e14ce166719e882b6c3db61f87045d8eb4266af155d04c985a4c4cae0a929aabc55743b0e08670b9a82cd42d260a93172bc7af411fa083c932bc2e8c2b463960952bc5574132609e30ef189d8258af1fff0e9b4d15e138630970ae14e15e150a28579ccb8f21260af0c0104bd8761c2d321735059a85a8471512b978ead85b6c16b61edb0e938b1c26b2f16a7185a8ea5a732f334914b44a65e462e09c316928219c16b616270f338f102752f16a704d382d6c29b616270bc38e25a692f0a850b124925e3a6208709c4bcd2a4180128978e8e830b2612f1e8305418988a7e2f16830e418988a6e2f0c010aae876a417523cc8998bc25a439b123179b108bae465a23e3c9a8bc80243cb925178aae8799c2ace0b5b0a6d85a9c124e36179c108570a4c2f0a250f4987f2c3d3623db0ad24f05e12ba0b9b0fcd829cc2ae61d8b0ef58a59c16321719040b875a459b13be78ab9820aa57cf095d0f4987d4c2a46386296f3c200411e2169b0ecd829cc3ee61c730f058582c17e2147104388ab9e2aa233289973c25743d261d8b0fc5829cc16e609eb05cd8566c18a61f130b898548c16c61edc9db3c5c641152080104ae85c6416321f290eb4855a474cd296784b985e2c3bd6171904548e31a6ccf16a704e14999e17821f809d33ce58c3db92a6790c28289264cf08f105128589412ba1e930f78873c47c4e159305a9821142b4a2dc50be5820ac14e6157304f58726c2f16099b0b8c82c642e261f13059485ca411521e6904be8248c3ea638c7052e87974162e1c7704c782bbc133e0b9f0e2f87abc618e1d1d0e8687c1415c609690a57874e411863775124982d6c2ff616a717ed875e27c4f0a251413856943f96082b0f39855cc1136178b04cd85c643e26172911e34a09e144a15850ec28f71c14e61d8b0f8d85a6c2e321f1311e3c22a42d453dc78f49871cc29160c4b0aa5827ac173621ed0629829742cba1ced0e868831c2b360b730fc585c6411520bd71c63c25744ac61edc9863c20c4393d20c78f4985c4c3e261e630ab1858cc3ac6096304918c9ec3cd20bd70400830042c4a095d0aae87b74187a08a90b9e854f42e320b8b0f39823cc3c960b6b05f6826d43e1a1c590acc823642ad21d490a40824c4108208c104a889a1c7d0e15290e9485c3c111e15790a828ec8a7d0f33fb15838c21c760d26878600855743dca09e50af28227c153e169f0b6682eb44df614c69843c300429e216250b28876dc4a0e17b69d83c54dc520d2b078b128557413261e230e37823bc4a0f15051591899ea520f0c010a78858942aba20070f7085784112e0c17050b85a5c2a0a0955133d82d6c2a8e162710a082432400f162516bd8ebec16b616af0b37854144cf533fb8a7885894132608ed0baf85f7c3f5e0b6f0f1f85414175a0955133d89bee6bf2172c9d7dcb5ec16b6087b0bfd85a9c38d21ed70b12899ec2af21e650ab2854143cde0ab90efd82fec29b60adb0ab38549c4b112d7b8600855743ab616270f9387e04107a1fd70faa8750c15f9267b843d85fec38d21d78993dc200411e2095d058c82e2c3f161e7305b9823cc3be61e4b05b58226c14160bed0b5182ad4136a1eb50bae822a438b215990f6c831243e2208710a4085b44118126bb84008289412ba1e930fff8ba6c46c6259b1c1d828a43c521de704808a9d43b160b8b0bc587e2c14e61e730ab982dcc17360af30f258546c105616eb0acd85c4c3e261d230629824cc3c6615a5052e87e1415da1f030608871627077175719ed4a0ee3dba0c530ef5855cc3f352fdb8b1285994138527db84ae873ac74c616ea99edc2f5c4ab523db849985c4a7bb70a250f498b36c14ba36db0b89878cc18a635d9132282e6a6db70a250b4d8266c14e6157310f6820ac75b12cdb84788289439d61eeb053987dcc3c160c2b17adceb6417e1375b8478828943d2615490f628be1414b93d5b8fff8d56a5ab731790ffd4d56e1122088c92adcc56c5ca616e719294c56e100208f104ae87a4c41c61edd058c827ac2bd61deb0539879cc2ae6169b0ac58752c3f3617130f898748c18a609330b198758c7c2614e10e70874042db21f6892cdc257415ba16dd0b2b85fdc29ba3e12974dc9e2c166e269b8400823c4144a095d0f498bfac11020b910fc8821443c02262b0b4d87a6c2b360a730f3982dcc13d60b9b0f2d85a2c3996162b053587e2c3e56) (ReplayFast.packedGroup 6 0x9b10b58874242b1a1f810f228b394159971218f4985d4c1545612185128733c2f661e050bfe89aec54ea1d8b05c585e2c10960a730f39855cc3ee61e0b05cd858ac2dd608ab1c3785454106974218b9b91082a843162505428524a88430b3738e05e0868f826820ac10df70411e16821840085ff43e2620e30b4d8566c14e60b730e3987cac43de1480abe0cc64c4d22381ea3e0c20042ffa1f13107182c642b36152105b987cac3fa97dc18f05879ac8b820bf0a6e0c53d4116975c18a6d8719aab831595048e87f328b831d31144b5e70628da35b71ef78fa3c4a5171c19e77825fc126e252f110f858dc3bae42c0a760c2a94144a1d2504528cf2454ce0b9b0fcd829cc2ae61d2b0ef58817a85830c010512858945fbe6c810bfc82a94164a080505029e5043aca1c650b9c854dc3dce1f570f1b8275c3dae0ad72aa0830dc2cda17a304188d2146312248d0a338599c3eb61edb0ffd822ec3af21d710560881e2aa833e5131c097904d48179418a9b878dc106e357f0f6b8e6dc7ca263813f20c51b4146d5e41840082804102a08350eea827f4461e1e551f96857aad483080104ae892bccf0214812220829cc13d6230f0fea820d410aa1fe50f6e511063ffe1cf30ec58592c14561ceb048d87974575e16ed0f7682ff42c321f03060882962cf031c7304b9829cc2ae61ceb25c0c7e6ce7031e5d13d785972c703095d32c08d03c495e6a81118787b743fca0834b2c0d86043c16150b0539855cc3a561deb118791a02c3036a81118791a043a56172b0539855ccad030b9b0b759f2028d03095d1a078f33c10696a8184f5877ac14e615730e7590a063f367c818f2e9dc042cb96c81968f8d0fcb40208411acf829cc3b161d2b102f877ac2ae6150b0fcd8cf243cba165d13d79ec046afd7701847887a4c2a3a1d1d19245ec06180216250f498264c2f4a1e650b9c8e5fc2a6e1ee70fab878dc186e0ad70b368f2143e5231890f0c87e043cd2096905908275c488a7a0105f18278c146e1d533300c547416a60c52bd00cd22444795a01840085894495e1481157f82ff4461e09eb0ef5829cc2ae61d8b0515874ac3f3633c90f2e859743c3a27af0a8a87754132a15210f0c82ca47dfe1c650f3285ce4186e0ad70b3685ca43dae17a30418875e457b2248c9f7fc78dc4b7d2eff8b498733428ce1f5b0e634abfe16fe2fef0ab985bcc1496094b0e5587e6c116a33c90f2e859743c3a27af18bf822ac3ee6084b058c855a472fe357f8f1b895fe2a6e39be9cbfc58943a7216d698bfc20042c4a095d0fea820d4132a08550fca8548416321d8b053987eac13d6168d0f6e822f42e7a1d3d155f896fc2e720ad71edf887b418223ae89edfc23c411121489052c496fe437e39bf8b12830dc7fde083690dfc5574132616030f018d67462d2160c955fc53c4144a09930476853b43dbe17df0f1f855fc3cfe1fad047f875fc29fe1cff057f85bfc3dfe09ff0aff877fc17fe177f0bff8260c3efe172f0bd187ebc4b0a30c51316823142b31323f9acf829cc3b161d2b10f74d0fe38e61773053987dcc3b161d2b0bf58817a5fbf0a251def89f7e3c0a1f369defc20045a3e2b9f12578e97c14e61c7304f582e6c2902230f19e4879742cba32bd0400825745abe2f5f0fea821542a421edd058c85cf43f160b730acd87c4c3e6d2f5f84ae82cac11561e730fb9858ac10963ef50a8a4b57e100208350f95822ac16e61f730acd8212c163215211e7887cda74bf08010ec5828ac3a56205f0bf587dcc2ee6148115d785ff43e6d205f84ae88c3c411e0b190fea8ee7e2afa1edc95cfcd67c14e61d8b0e95887bc3e6d359f8400823c4144a1e930f05827ac1736230f19e4879742cba249f05f8877b429120c530e9989c7a493f08010478828943d261cf10aa4887b415a6271f8ad28a99c1056314f0b8c48c7e11e209490e484b47e10021ceb0b75829cc2ae61c7304f585e2c2e56230f041a8bfbc2e321f410a404887e49de264f1aa7873ac61ba236e9c0fc7794581d281f8b94898b2603f155d0ade85a527fdf0a8516c74bfbe1002178b0b9582c642a421fd499f7c5a0c183a08f49ef7c5a9c134e0b5b0a6d8799c38ce31ef8a368d24243df08010512878142ffa08350fa085c6255df0a2504628cc5a45df24ef1bd74f3be126e37af0b1b893be40de230f11b78bdbc3c163b6f12574bdbe70de2e6f05cd8edbe2fca0a730e95820d246df095d0e7585bac14e615730e3985cac62df3edd041a82f943db92e6f84008e1bc17361f9b0539855cc3b160a2b0e95825cc575e14809c37c23c43d2633c91c56481be3bd626ad17d7c55cc4f4937af8a46820da4f5f08f11c2887a4a575f080104788289412ba1e93041a87f5410aa1521058c85464154a08bd0b2e879743dba1deb1356855cc2a2a1f9b1c284d2be3e3a0bf09257c200412ba1e0b0a85829cc2ae61d8b0e95825cc3bd614811187820d43faa08550a908d13a4a5f080116678d53c505e262f15e78782c645e150a9317c200417361f9b1917c29cc2ae61d2b04b9877ac2902230f1dc94a0be639e2bcf05cd87e6c14e615730e95877ac479d2bcf99e48d73c3cb923cf91878e73c5b9f0c15041a4d73e679236490b2e4e73e12ba230f19874c73e12ba1e0b0a85829cc2ae61d2b0ef588c3c106a355d1e67c30543db92ccf84008257439d616eb0539855cc38e609eb0b9588c3c106a1fd51aae82e54469f1edd060a852025a9f36cd05614d53e11e21e930eb682db438b9314f8fa0855cc2e5608349727c722417e1364f8edc85aa24c9f08f10f49875b416da173f0e2e8c18c461d344f8f6e822f42a31384f8f368f63c52d21d5b046d85b6c16b614db0f6d8219c2ace1d2719ab4f63e75ae3cd696c7c59b4462e35b704e18803c4a51318f9a4b879b46a1d3e8f8f338945c16b615e312444ea3e144a17b31d8785694791f3a4504f54b23e14da29690b9a4923e74aa1d869c47c5b6c4a022af69847cf2dc2b85208f84ae8762c3a56370f8b8c822f410693b0f94bc82572561f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x845062987e6c782e6d898ab9877ac461d75898a78828942c4a1ed711508b63c3eca7f090fa285a0cf5121d09060e93a2491a20ad6a744c24447a462bd50bac85744603d7a898600853c42c4a1dc5056487b242f8a09d70a8685b5c173214d51dc287e0415ae1e1105ac5e2262c4a15850ed290c245b1e7f090ea282d14ee117f0984c98754c2cc616e30a495dc262aba09930ecc85d1417a614930ef1853f413ae17d92fa885b5a861314f10b128264c3c8a09450e848754cca13169d1f5c5142629e2162531a88de24a9a2680925048561414ca1da52fb88eedc4a2e16a705ad857ec39ce1cb90f228251481614a098aae924c42c4a3bb70b538269c16b614db0afd8719c15721cb905d18524c11f22facb404c53c4144a162504ae983c43e8a1da50fd2914c4187a1c831ddb8945c2d4e1ea704d382d6c3eb614db0fbd85e9c2df61ffb0f438591c3ece1c671dee85b5c173262f1056b99bc43a1261f13e6887b5ac3e314f13d6882e8c18620a310f4485624b6a21678b378c589413261dc504128754c3d46169334788524ac5e314f10b128557416b215590488826f43a1216930a4987714104a68f18a368784a91e316830ad183074186560f18b12966c45f5a5f718600853c42c4a09932ab8855143a8a1d09046487324776e25170b538754c16b617430ac38551c39ce4570bab8c988c5f4555718aae925c4926145718a86826cc154269718a968735292e30c010a78858942aba09930e418eedc4a2e16a70f538269c16b61f5b0a6d8561c2a8e17a705838591c3f8e1c672dd89e7045b1e6d312fd887624168a2bd50ea982a543d7a17430fc08524c11420aa10a5985432bf6314f104c9874242e8a1cb1052982f4c3c261492add8c300429e2162504c987914128a0ba30e848754c292608c90e6485d0c3dc6150d055087352b36314f10b129e4c493a27ab11ddb85a9cf5a20b5b0ac2829943c8a09450f338739c81617ab18b1287b5c8a621c831ddb8945c2d4e1ea705ad87d6c3ef61efb0e738591c3f8e7f3117d6853c42c4a15850532855143a8a40b1bc1887422fe630c010b1282b5c3b3222a116c787d94da6243310fc085c84745a2b150b6b8ee1413ad4331860082a54298208f4b698c53c41326099d0bc4820cc14394531a49885572f263155d27e89c4c492632b77041e5c4c6180214f10b128264c39063bb7128b85a9c3d4e09a705ad87d6c29b61ce70f1d82c9c38ce22a10fb28561413121d093c1882f4c2d26166d0f1885704dfa1783184c98754cc3a217430b4e82644136616d704f197d4413ad6fd184e0876f29fa33bb70aae85a9c3d4e0b5b0fad8589c164e083d0e4182e8c45420c010a78858943eca1e4504a2821e43a121dbd30e882a54415169d19150825c293a316252368829949da161d184c985eec3cce09c93768c5a743aa54ed19ddb8269c29b6173b04b851b465f5a1624bd68c55742d4e1ea705ad87d6c2c4e1ffb1151820f2f9a325850ec2875a42b4a3c8f0f6e55346150e0adb0ad38eedaf1a31e7b0f038db743df148d18ec285ca42b4a2a670be59ed442e315f5185128231412d215a5153382c642f967b51986e88c3ab6a3301f047a5ad463f0a4b518f7687222e6a3150b19d08a99ac6a333770a5d50d4611e20a250f498a59c782e157306298542c105616c517ad565462aba1d5b0b6d82d6c3db616a70e938d85afca3080104ae87e2c3e560b190b8c855f43e8217d4bd28c200412ba1e9321c8858a42e9e0901058087d7439ba20750e678762c1716178b0fc58212c2ffa26bb0539879cc2ae60b730fb9824ac1736162b0b758566c115615150f8985c4c2faa1e550ab185f3418a61f53052e50e46166e7e910f9b5764611e20a250f49856743dda16ed105282fc2f3232da905125664611e20a250f498314c17da09330a4485692fd23080104ae85ff44d76631125889b2442e320b190f9e82aa43e26169b0acd829cc16e61c730f958bdcad92308f1051287a4c3b160b8b0bc587e2c14e61e730ab982dcc17360b6b041585bac2b361f130b898548c18a61e330499829742b4a148905f652c4612ba08bd0b9e8b58ac623095d13ed98844163266113c8885da483c21edd186e828aaf223080104ae9df8429021c730bb9829cc3ee60a2b0b4d85fac2a2a1713133187b72cc23095d0e9587cac14e60b7304f58566c48c61edcb108c23c4144a1e930ec585e2c3f1620e30539855cc16e634530fb5820ac2b3615930f898cb9c802308d30fa98569414ba4fe18aa482272efc3095d39f085c643f1620e305b9825f42b361712b9f0c200412ba14a90fa085f542afa1edd04f5857ac14e61e730f8d85a6c2a561f130b89879542d4617cd15f35078610020a010a908e572ddc30a250b12825743d2665a10ad9851cc99c20add0b6e82f0c3b2617f705ae8537414fe1e053c1053386126e7861223082f5c91c208f704278b47c6a9d48e1840082574bec208b7048087d74c2415f618400823c412ba343f32b08780415e20a0f0bfe89aec8d4249a10e9587cac11560a7305b987dcc13d6159b04258b18acac308f1051287a4c5a3e1e5d0b2e87cdc2ffa26bb2d308823cd94246a10539855cc29121ded05cd820ac73115a618400825742ffa26bb191f9268429021d2b0455829cc3ee609eb04258cb943db9446193ef82892f0c30a25203087814137e165f05078733c49dd4061840082574f74214e50e7287a7c2cbe1dd50bfe88db2f7434ba1047b8213c443d4ba184009b684fb4208b7048098482fb4324ef1c4e8283adb43095d0fae8b1b4141e24eeb2d0c5d5ca14145a198c982bb43bca274105755268612ba08350fea854541456162b0539879cc13d60b8b0f6e855f4163146a184ae9b2842ae616eb0f2e952843e26159b05b987e2c3e56370eb650c25742f16172b1b875528612ba1e930b9e87d4c106a0bed0595879cc16d550a185eb9828611ae7420a050c300429e216250b3685e8c106231890b498219c28ce166705ad87d6c3db614bb0ba387fec398e08bb1150875c43962) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3b04a387e042a221f750b4882724101a1cc2b07cc200412ba1e930f768297439d60aeb0539879cc38e6154b04f582e6c3e16230f06298722417c21481313c855a411521f990f6e8210c39b1457984ae87a4c4cf60c3d0ac1830cca8421ced0f318297439d60a7304f582e6c47461edd04218314af4f3247d0b26879343fca0aa2b93cc23c4f9721e92b13cc200439d616eb0539855cc38e6178b0a40991e62ad21518a23cc200411e20a5d0e75829cc38e61e0b2fdc852043e220bf0afdcd1ae411e16fb984ae879a42fd2151905de8b3628f73301f0b4a82e8c3af16bb98400873ac2dd60a730ab9871cc2f1614810f94854629b731fff0e9b85f5ce97165b9844382a1c16b60adb0f338569c62b971b9847887a4c2a3a1d1d062982e6c28b60a730fb985c2c16162e4ea35cc782c29165ab98ea482fc2d57308f10f49873ac38b60a5d0b699f2e62a3a1d1d1c845b2e617e21d1d052e5d2e6bfb21ee70fab902e2897316250aae94264107a0bc504f18789c57ca09f8a05cc7cdc3dae09d731a888a84ac7253390ea18778c98721ec30ad18269ceb821492a99cd5344c67314f10b128557413263bb7128b85a9c3d4e09a705ad87d6c29b616270fb38719c107a0ba30a498278c3aa60945247889e0c3ec956398b12855742d061c831311930e4a132083d05e28278c3c4e346d0fad82b9cafb14c398b128264c3bc63bb70b538569c16b60adb0f338739c150e1d5305e295f643ec95fd98b12851cc3e6d4fd985eb9df66126e71d8abecc53c42c4a1da50f22826cc2d3a1d08a5ecc200438e6154b0a40855a415b17dd98a78858942d4e1ea705ad87d6c29761f7b0b7d874241732154505ac5c7662bae175720ec587664fb66210a0ecc2894deb21d250452858dcadb176d98aa285d62adb334b7059b8cf2454ce2dc505cd87e6c10b60a730ab982dcc15161d2b0ef588c3c2e320b190b739136612ba2967206c943643dba7e510b5454366100220f304ae503661002282d0a548d98adeb314d70beb9c562eeb308310b12851cc2f46166d05668531c398e0ac70b6382d6c3eb60adb0f6d857ec16761467053d8281c3ae21c930e34825e415f20ab8b8acc7ffcf0b21d36b0acc77ac461e2966bf2cc53c43c4e09270fad8536c3cf61e07055d85fa43a121cb10efc529663b0a15a4b92cc9a6c46c63952b12cc58943eca1e79047c82ae2d8b30abb0e845316611e20a490f2485524bb220a5cbc2cc5b9cd0b158598fa285692d0b3163705128589413267a510a3995d243aca17a50e32879943a7217391cbf85cdc2a6e1ee70fab878dc3bae0b37041b8235c15ae4a693bb487b5cbe321e250fc282114e7120a3320e4873b42b3a5099234c8754c2b460c330fb387d6c3d4e14672e4c51a662aba1e670ab382d6c29b616a704338249c107a0ba32e4cc730c292617830f3189e8c16660a7304ad8762c3ce63b670af588c3aa133155d04c98720c2d0634b4af8cc23c429e2155d04c997d44c99209d70e7882c24d2320b532b0c8720c2986083d0f138249c3eb614db057382aec2ace1d090ea985a7488316919851287a4c86a2230f04f5877ac14e615730be587e6c4d4615a4ab0cc7a4ca7d229671db390d442ae61d8b0ac9877b429d616eb05398297413d60c1b0f0e82274c83350193c0c5106613c609b2bc0cc264cfed21cc30ea98fb842d4d501984ae8264c2f06174313118754c187a0ba30f3387b7416b61d690bca875f410ce73e98f318524aa7d314f10512855743d2609931187827ac3bd60a730ab985f2c39d61f9b0ad285b1418a61ded052e87874fed21d530f338259c2ace0b6705ad87d6c29b61edb0bfd8291c2f8e16a70fdd8236c124e1ebb0e61820f43a120ba306008267481421cb1050e827242d220a0d0fc08b3943ae97f698ba18278c40c6297d04d95dda611e20a250f4987ffc2e521d851dc29932439e2696905fe88c3c13d60beb053982dcc2996091b23d48232c3e0617531b225a5a611e21e9314b38ed9c86a215730ec582e2c728a094b0539879cc2ea60a590ba58732c2e12235ca534c28942aba09dd0ea198ea43dae1d851dc29932413ae0b090ef197ea416b616a70ed38219c39861493054985a0c2cda1662afd4c53c4297615fb0b038742439723cfca3d4c28943b16164b0be587864503e1f590ad258ea611e214f104c9920a4f6525ea90e84852ec16b616a704338730c120616830ea9828cce71264c90e789d4a2bd5309930424982a4398616a70f538269c16b61f5b0a6d857ec39ce1ffb0e33994243aa60b530ad190d442926230f0ef1827ac13ae0ab90539825a42cf21d8b11cc582a6132609030b418754c2dc6169d04d98739c16b608673a945eca629e21e6705b382d6c3db616a7043387aec39861d09048182124ea536529271488c3aca530a2514b390d442ae608450b2d97d44c99209d70ef68778c2da609230a49538a611e20a250f49827ac3bd60a730ab985f2c38b6150b0fcd82fc43f0a5f510ad28275c2d8a1de320508314c29260c370b768248c2da5482985128264c161264c904229ce24146641c90e7687744d7921cc30b4190f246b2a1d52b5e4c264c2d4e3cbd05ad8568c6a8543c984c985a0c3aa61e6704b38559c16b61f5b0a6d874ec13761d4706138236c3ba262c90fc450726cd92230f14b390d442ae61f1d0b7582972cd9308f104f5877ac14e615730e758542c695e0a5cb164c30042c2215750fc08cd0429aa69d10e9082432c99308f1051294324461e29671db3855cce6a150c984788289413d61deb0539855cc2f96150b15d055d262c4a155d0b9b854dc3dce1f570f1b8775c166e0837046b8d25c8a1209dd0ea18eedc6f1216a70f538269c2b4e0b5b0fad8536c15b614bb0fbd87bec2a8e1e670e73856ec2df60b070f438591c174e1f670e3382a1cf112758917d6853c42c4a155d04c9941243a120825056487b243aa6150d0ad1823f4292550498b128264c91e21d53051982f143f8a09d70b6b82e64bea27389056b8260c12220b58b9c4c28943d26) (ReplayFast.packedGroup 6 0x1cc30481968d43c3a159d0a8e9ccd4177a083d284c8789c13661f5b05735ccd61002095d249a85b4c38b60a5b0539879cc38e609eb05c585204461e1edd0ab49e8d2926b095d0f499fb1418a6156905cd87e6c14e615730ec5877ac461e1edd3d1ac22a42a315a358aae99754c02a7bd50424970d4177a7e59041e570d611e2095d2fea829743dda0bf10f058542c14e615730e798592c3bd60c110f6e822a414b15fd584ae873ac14e609eb118787b7411526278bdeac53c43d26099d0e84872ecec2a1f5b0f3d8781c184e1df90f4e9e354abab0a33062959756100208f1058487e24f7ca1ced355c829cc38e61e0b0a4085cc417e16ed58f498264c2cf616070b138799cdd8a1d53152b8787414661df93c6a8314c2dda0a5d0e7585bac14e6157304f585e2cc1a978d585cd87e6c14e615730ec5877acc1ab230f37dc5035629e2155d04c99195416b60a3b0b038551c3cce7ca50ea985fc42c2209e30ba1856443bf22cdd0e7e95954a842090d0a33879d4525145558aae8568c2d06465505ad8589cacaa083d0a3482a543af21dbd060382b6c2e4d56558ea18f2f4398546558600874ec2ff60971252ac2b043af172558a78824c4396209b1051b92254872a0b533c2a92a543a1266950a5d5e156100214f10f4985474e4f20c53058482e6c3f361d090539855cc29761d8b04b9877ac16b61481118785fec2ad21d79059485462872b0801047895a5416124a950f0e87474dd8a0bf105ad8782c2a1617fb0539855cc3af21d8b04b9877ac165214811187991e2ad2b7ca5334ac2d6c2ff608670f3c82be429254a95858485844f7ca44790add876ec17761ced0fad8536c15b6146704038251cc44a2ce515ea522562aba1e9304c98248c2b4617a305d1830dc4c466d1505ad8589c3cce6ec53e52820f43aa61e1d058482ef4146644793ff28ad02da2b09bb0b539e45413c61de3284c8730af22b691504818730ad22b08f10a789c8543c3a159d0e8e9d8543a120b091d729aae2ec2b09930e5d87aec3eb61edb057382d9c13661d52b90ac53c42aba1e9304c99ef943a120abb0f5d8536c3db6092705b3820f43aa60bbd05199ff9418a660158b768f11414b97fe5840085e6c3f361e730ab999d9412e61f950a405ef96161216111efa911e297cb0c010aae87a4c132646c52db2824c42d621cb104d887e0465220a370ead85d6c11b616db05ad87d6c29b61edb0eed874ec10f617fb0b538219c114e0ae70ab38749c2ec21f710ea9859b4146609e30ba1830dc13661e1d0a498248c1746083d0e348730c177a0a790481853e47946099533b2879cc2f360a5b062985bb42da5676584b582a6c29c6162cadb2c3004132679650fc092d146522175b046d87d6c29b60ae70ab38754c13c6169d15c95e5963ffe6b25235294e94870a0a5d0e769c19416b617db0e9d85fec2d0e0a470be385a9c10ce267b0eb8875e4c44a0c3d0b3682ca4603e55c50e6195084186e08f5058485e0c3cc616ed0ef092e144f457065860085574132616070b138799c3aa609e30ba1877e43bd21721041e825c43906173b1f3c8730aa74b155d05d19e6943a760b5b0b038589c3cce083d152b916963bd21df8bcd2c30042aba09710eb885c843e4208930efc8781c2a0e1f5b056d8789c294e3ca3041e51a963ba208313e5282d6c2fb61687052385f1cb84a64a4be52c53c4132614bb0f339bb14dda21d08b252c264c133a17db0bfd85a1c148e17c70b538219c2a220a1d3112957143eea301f0b3c8730ca8421693103199892d64b099304ce87874dd8a0b5b0bed874ec2ff61687052385f1c2d4e086730128774410620a1d0a8897094c44a55c50fba8c07c2cf21cc32a1085a4cfed26625850685fd439f216710ea987a8412ce1f5b0aed58896a84209e30ef194262b84b0ba30fdc85a544c4655c5225c8778c3bd214d5057e877e4294e0adb0a8358096180208f104b8875c42e421f210e90859b428da47b9051b87474f38a55c5058482fc41216150b0f39855cc14361deb118799062ab8b099d050e8544411e979c58a618720c2a1a267b05a38224c29b609070efc5fb16100247450f495bb1613261e670e738754c13c62b92a362c53c416a615a30b4196a14a28a1e1d0ace9b514968a0bc1286282d6c297617bb0f639e414146e72790584874242d2209c8a862c20043d261d3b0bb3875c47cfa146d061b828dc2a3a4745b93c9a41418a608d11f5152d1618021f810ead82d6c3bb61d3b0bb0825c2da8b0c010a7885ac4396209b10fc0828dc11b672790a6d82c24d8b151458600959142d621f810ead82d6c10ce176722bc5591618021fff21c28297439da0c330bb387d9c11ce14e705ad87d6c29b60adb0ead82cec3d4e1c7b04038261c128e1f8104b8875c43af217210b3682ca438d2301f111e830f411ea1e630e61877842f0623a325c2c29cc2c96091b0f8182962870b0c010e7585bac14e6157304f585e2c461e418535dc8546417820b290fc0875e46ffa1d5aa0c2c25742aba1e690eb487b74187a267b05ad8589c5f72223cad42c200429e2155d04a88774410620c37388287424652214bb0e5d82aec178216b105ad87d6c29b617670f038271c124e0c330e769d41414ba1ceb0575829cc3ce61c7304f5829ac11361481118782054d772154d0f3482a8c3bf20c3d17dc5d4163c3a7905051b9a414e4f179058a3682f8c6d39690584009d0143d2571058400830043d2608490e5892be439da7af90f0e987e4ebf2780504e485eec3f760b5b0fad874ec2eb617710fc0851b417820a373a02dc6e42a3a0be11f518314af00b0801060087a4c2e2216910fc08e59428da0a3738dc8547417c20c5305cd85e6c3f360a730f39855cc3b161d4b04b9877ac2902230f0ab4854643f3214d8bafcc30042ce269f90b4887e044a921760b4fcc27242f760b5b043385a4ac3f308f105f89c9e443da150b0539855cc38d61f1b04359e9e2f5f308f1307c8e15414b94af98600830cc2ece1f670a7382d6c3eb60adb0ead85eec3d4e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15c30b5382d6c297615470b1387424107a1ec90ea1927d2d2bb615d24aec5b0c134e35290b4c5857629e2155d0ea1820f42c4e092705ad8536c3a760abb0e8485324d3a16a5d860085844183a1f890ae08af5284bb0b630b895f176180214f10aae8264c2b8616a70f538269c2b4e0b5b0fad8536c15b614bb0b3d87dec3df617070ac38551c2c4e1e670e738591c164e1d7b05438766439321e990b608530457aa6e9d041e8750c39fa0ae90a7485434c33a2b250e8485a743e927c6d0ea95867629e209930f5987b2418496e9d8b1285574132609dd0ede8774c3aa61743294e87f14178a0818a94ec53c4564a08390e84820642d3a150d04d98204c39a9649d8b12821942aca176504398f0043cce09670ab382d9c16b61f5b0a6d87b6c106e17db0e9d825ec148e16a70fdd8236c3d7616c31311974742f5222fcae8ec30043f02317d0aae856f44b9a0c010a788dac4394209712f0e85dd457aa080d0ac48dbd2bc3b14f10f44854429c3b0c010b12980742aca08731e008799c2ace0b5b0a6d820dc12f60a470b538236c2d860a0d1311960743f0214a10e9085a62b03b0c01054a85ea42eea14c10f4c58076180214f10aae8de24ddda08c30f48826447c7a16c30fc0820dc2d4e1ea704d38569c16b61f5b0a6d82b6c297616470ebd82a1c3a12161129b69c7b4158217a9164a5c7b618021c990f4c877642d822b2515ea5bbb62b860c010b5387a9c134e15a705ad87d6c29b60adb041b828ec2cf616270f338739c160e16470fe382c9c3af60a8731b6943b43f0214a10e90921b2a1db0c010a788589413261c810f60877043b52159115ea85fc41592174929b687d9410661744a9b6c52142c49636d8600853c4f0da1f810ac885fc4159216c90ba4965b43a86466cacb6c5574107a0a950ede911b42c4a08190e8287a643eca7c6d21989b4c438c61744a336c58942aba09932236853f413661d533e36852143d317c6d860085894132614c10b6082264448a2bd4a236c97341531786d8600852843a420a98a436c5894290a36b0a836c300429e217d70b9b8735c3dce1f57041b8260cb45a09110f08924b4e35a6dad1e008570c2d4e0b5b0ead852ecd3596dad8600853c42ace0b670a6d87b6c11b61ebb34d6c7e042d221d08b8d6c5894ad5a16c30ae18559410e63c011311856a44ff956ad8600853c42c4a155d04c985a9c3d4e15a705ad87d6c15b61d5b04ed852ec3ef615470b138799c2df60a870fc08742417323c0127968750c2e86083d0ea9856a467494f2d8600858941326532d0532876943a8a1d5330e885a744445532d8a78858942aba15590ad48eb24107a14d50a8687b243e921cc90fb2852643d41492d8600853c42c4a08c30b6185a9c16b61d5b0a5d87bec3f021d090b48823a448195a2d8b129ff3410ca16651e009d9343cce09670ab382d9c11860b5b0fad8536c3db63e3d057d827ec11b61ebb0bac98d3475920c38bfe6c570c1802162504c985a9c3d4e0b5b0fad8756c29761f7b0f7d8561c2a8e16270f338739c2b7616fb0f438591c3ece654d3da69633411866acd0bac826a42b523ac90fc08c1f418720ba50fe28b48c3aa608f506198f48c3e9a1694b566c53c42c4a09930ed2855143a8a0c390e848754c11d214e930e885a74136669710a86563361802155d04c982e64fbb228f90eac8754c135215a90ba185a743f02083d0a6a85432f69b0c0131a682e64fbb21d590b4888052c69b0c010a78858943d2209910fc087424135276d8b2a6c30042c4a1fa5053282d642eb20b9904d48eb241186283cbf26c2d6c3eb61ea72d26539362bfa60f4bb26cf004989a1d6705cc82b6c39f55a4d8f338f0042b854a4d851283064c6ea0a390f52852943c7209372a26531362c4a166510015513629ae1dd70f1b854dc1802162504c987ffc754608d70b1b85f5c2e6e15d70f7387d5c166e0bd7041b874dc2dae098304618f8f4f7ea1ec30b5387a9c134e15a705ad87d6c29b60adb0ead824ec297617bb0f7d8561c2a8e1e670e73878ec2b7616fb0f438591c3ece173b0ee382a1ca91a1da50fd287f14f9ea1d530488830747a4633ef0bac9cfd41865548d91508300429e216250aae8264cf61a15450ea2874243aa609910b4e830e4c3a2150d04d98728439fa6970bd86c300429e2162504ce87d94a41a0c390f349583412221e110e8487e04627a17210e5085a845f4661d104e482434393a0975061987a8c3f46086304b6878c464a9560d8b1285d64b5ea0b2904eb9c834150a1f36b906c5ff4d3e9520d8600853c42aba099304ce826443d221d090fc0824442eb208690560877041382083d0bba8cfbc64060c0d0ea9826cc3fc623a90b7182ec412da1570bdfacf0043cce0b5b0b5385b0ae7eb1f4d0ee08c07ac7eb0c010a7885894132615450ea2874243aa661d10b4e994243942284cb4fadc7d43a3149f58e7e85432e3eb1e930ec587e2c14e60b7305cd8566c3e2617130eb185d8c18a61523107156bd61802155d0f74827a43f02083d0ec188c8af9eb14f10b128264c2f8a1fc50e84852ec3d760b5b0f6d85a9c16ce31950f61543d629761d08b07ac25743d261f130b8987c8c16461d630bb18a0eaceeb15730ef551dd612ba1e0b0a85829cc2ae6169b0ef5945d2c6eb0a25283a87294baeb080104ae8575c2dce1757049b858dc166e0bd7046b9c9d292eb14ef0f4f8fe42a2eb1f130b8987c8c2ec61edcaf3ac200411e20b910fc887adc2b6e17290b8c8ca1413716a7584be87b7294eb1cb104e45c9d67f221e0b0a858742c14e6157305b98762c3a5609730ef588c3c2e320b19286c87b74fca23662a83ac28949fb217f9055282494164a08050f02828143bae1e370a6b854dc2e6e08370600858942aba1fff26dc8759416ca17a50e3285f5c2bae16e70bab824dc3dce1f570b1b82cdc3e6e0bd7046b874dc3dae09d70b9c874e472fe0ad725f287204108217d1392a9155481aa09230bd182e8c186e2623376a82d6c3a7609bb0b53825c43ae214c10a368224c146e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb730fb9871ac39d6169b0e2d87e6c28d6177305899578cfe860ad70a409b78c4ccd43e3972e89ab4bbc73b0f0f895b78e11b6290d134e5d78e69b23896aaf1c28943d2645c328618297484460b12a4f1c26643c667f430b218520455de15690571878643b9a2772ab71c2004144a1e9304d09dc8c140208610b20879041882606321b18ec3c3dfa0a1904f5857ac3bd60a730f39855cc39d6169b04f98752c16360a4b0fcd82c4c13324b63118f8724414ba0ac504f6873642c660c52a5b1c28943ffe14d92e6182b6286c70a250f4987c4c2d361e9b04cd8b97414e61e730ab987bcc1896154b04f582e6c103616eb04cc9530c297a1eb50a8182974d9860c52a331c7d5c2fae0c370536858942e6e1537056b8d65c2e7278630ec38c3e416b615650b138799c71017863860082cd46c321d5514005c18e180231a10a785818eaf463b0f2a6187c4c16061e9b1c16852f2af471e9304f5877ac17d626ad0539855cc16e61d0d0b25871ac39d6169b0e2d87e6c28d60b133fa19170c13da1eb506298da043ac615630f738535c3c6e16250fff9f28c17ee091f042f8237c10de176f049f820fc14da09550a828ed9416697ca3b451827bc2d5e166f0bf782fbc14da255904188c10458a968a38fab87f5c2c4a17d704eb830dc146e0a6d05828ce529e470bad1ad25dc8e10020a2504ae87a4cf8463b0f0f8985a6c3d36099b0acd8b97414e61e730ab982dcc38e61e0b0a458312c2a96174b0fd5879ac3a360b9b0b458732c14b616eb0fc58520410421fc10be08308412324dc32d61829743dba69c328619088e4d4636dabe11c20043d261fff04f5857ac3bd617eb1356829cc3ce615730fb9873ac2d361c5b0e458752c1636150b052587e6c2ee61f130589852043dfa0a190fe085f049b860a5d22e1878cc13321643056c5370e11e2159d0af68bb64b57145c38f4982974a18620f0b4e1c289412ba09990b548ebe497b234810f12871f42972407d0edc9320c29a2168d051656b0e144a095d0fff87574115209991d7c92f64b98716c50b215b30e2a66231f0b6285b62a987095d1d8787b743e261d690acd8980c123170c38f868887aa1870a25042285c0c2da57f43857685854149a0a5d0ee687a32ae8708010b4d8566c14e60b730e3987e2c2e320b1905548cfda8687080104ae87a4c3ad215690f6e827ac3bd617eb0539855cc3ee616ab0f8d85a6c395617730f89822d4290214a90fa0855042d4609ed0ba9821d2b4870ba11bc15a90e11e20a2504ae87a4c3ffe73830f8985c4c3a467b83053982eac39d66a830446878cc3cba0c53193485e6c3f360ac504a4879cc2ae61d4b0ef587b743ad21c7d0f6c5ee0e12ba1e9304f582e6cf4f973838fff85a6c13360a730ab98782c173617ab0b7582234e70165838f49871cc12e60a730ab985f2c3ad61ceb0b4d87e6c3e2617130a9185c8c18a659910f19829728d071deb1d878a59ab50761d91db35aa0e3ffe0bab0e7588b72a507506d0beb9dc0a85071f41052c5f20e11e20949044e5b20eb0fa0a24a641c28943d26169b04cd9d1f480fa0a730ab985b14158a1f6b05cd85bac113a650306295bc0e2e863fcca781c8edc132577038f7395c0eaa061cd6b381c2b0438d1470384ae87a4c3c16150b0585829cc2ae61f730b4d877ac28b617130f899d40e1646467caa81c7d5cc20565038ef6829728a071d3b0b9d82d6c29b616270f338269c6f39610385128557413266a7d0b9b8575c2dce1757049b858dc166e0bd7041b8235c15ae536d0e4185a0ca80615b30bd98de24e0061f36aa01c58942aba099331fe87cdc28e637893801cc23c2d4e1ea704d382d6c3eb614db0b138799c174e1c67041e8754c2dc6567d12e68b63c49ee1662b1fec28942c4a095d3ebe9cbf43f663c01284c8799c2ace0bbd05ad8536c12f608db0493965f44b9a09d71b5889ddc29d21ed70b6b876142c7208c53a3e93934aefa1edcb97ec55746f12308f0b538269c16b614db0b13875ec107a25cd0512893dc6d621ed70574853a43b0a09d70b6b823142c72747d307a929f4aefb09eb0ef5829cc2ae617cb0a858fe442b49737d8ecd90df43ee6160aa1bec925c5bcd7d7d8512830142c0a09d70f6b965f46f1225cd19ce893dab2fb16250fd98f004a1321e670ab382ba416b614db04bd8236c4b9a1698ab3ec589428e61492a33ec7c8cf4fb0c5304b187b72d4fb173735de529f612ba15fd0b7e87b72c4fb0a2506028581411de34c90e37531f62b6234e0ba3ec28941336407d0ab982f244ad1587d8462983d48eea099b1fc8855cc4ad1407d8478828942d36099b0539855cc3c16082b1fc88ae82f77b216d307a56ef63b821668b5ded3874c93a37892cee94db4ab7a15c304d38536c3af625cd1b58556f6ba7a08c30ea185d0c106e61bd0ae18269c6a52703cb0dec300429e216250aae8264c3e3215c3128b85a9c3d4e09a70ad38754c45820b5b0fad8536c15b617bb0b3d85c1c2c4e1fdb0f1d87d9c2e760a87041e8dc5c7f6e17a90ade826f410321ca13d9e87694184a0c330bf885fb43c6269d0bd9ec53c4867a1d090a8885dd4101a22a104e450cf62c4a2b251332574f6180214f10b12855747c7a16c30b5387a9c134e15a705ad87d6c29b60adb041b852ec2cf617070aa38799c3fb6147b0ebd82a1ce07a1f191b8b8fedcebba17a90ade87e0411d216a10a8698674d07a2b25047a82a243b121f64b41ec53c4ffba1d08b81ec30043d3217213e2e87e02ffbb0c010a78858942aba09930f8c8dc5c7f6e75dd04ee85ea42b7a08190a888af542d42150d0b4e87d24448a1d52baeec30042cd21ec104e08770493b959dd85239f9342c8d49dd8a7885574132608f5266e996e44c4675711f1e9257458e23fb70e7e853a416b614bb0b838551c3cce150d0ea9986742d3a2b250e84533762aba099319f7820cca6ba70dd24ae8750c68da083cb86ec53c42c4a155d0ae185a9c2b4e0b5b056d852ec2a8e1627054387424107a1f650ea1873f44b85535d8a7885574d2ba) (ReplayFast.packedGroup 6 0x1e0b2b4051f2e3cba165d058e9572ad7970973110099e02e797080104ae820d43faa08150ff28520410aa1edcbae5c2ba4107955cb8b8e8c9a2cb97670306005172e3c160b0b053987dcc39d6145b19e485972c3977f09041e5072e12f632a90ebd57b2e10ce1c672765c2d6c29b61e6704d393c0a8d971fa10ed085202b597087d0f6e5ab2e3b16178b3965c29cc2ae61e0b05cd85bac70dd5ccb9f6e87b72d9971f2305919ee0ae99708010a408abd489971fc10fd85e32e38e609730539855cc39d6150b0fcd8e1ba819731a504bd5fd2e3d3e4d4aafa5c2e5c11e20a250ef88595c3aae1f170a4b85ecc71396b4b841d876ec7b31734b8e318518c1705634b84ae85c4c162636bd0b1e85a8a9a9708f7042785cfc397e09bf1aa782d7c71ba16dea4a5c5fb42d062bd4a8a5c53c42c4a09930ed287e94178a1dc50ea9874242d066a5ca325c59b4a7157a4b8e8687c34a0da5702a525c2c2ce49708713b45851c2c4970a410a405092e14621f88be25c7f5c3d5a1cad0ad69812c2c4a14731e0082cfc2c7e15671a7c8536c11b625ccb025c5894cf160bdf0b1f9be2e91164f8bba4593c2c14ca7c8ab3c5d4e2c3e6d478b8e938ca243db616db12e652e2e4b9a148d1c4754e2e91163c84b1c5cca24492a26951c345762ee9164f0ab6c5c59b479094d8b8bf08ee92eb1715030a5185b4acb170b631dce5162e295a0aed1efb89f32d317095d1d878fdd4a2a61713058c87cf4d4e95e8b851287f843f0a1c88bb45c200411e22497157382fc2f51708c30bec56a2e2c4a08670e3382d6c29b614bb0e438beb2f91716250fd288a8468da22b8ba45c74ec11760b5b0f6d8589c3cce16671a485222e4b9a1d5b046d85b6c16b614db0f6d85a9c62194f0b96ac85dc43d6232111c488d242f6170c010560853042eb14b0b86008730415821d71053c826c415715d0b8f56872b43dce710aba85c2f8c136209f8b285cdde449c23c85053382b6c17b61760b885c58dcf4e6560ab085c5e8c106262590e495782e17a24e0ab705c26c4f1a14e0b8600882d43f11560b8b128264ca7e616270f138249c2a4e35b705ad87d6c29b60adb044385a9c3b4e08670f838271c15761567046385a4c152673f305ef82634454238650f7182f8c71ca166305e98574c3eca0ac304618309415622e90b9f9cdde4146d53f3bf39828dc457245f2bef9cb48c9d115df38a7885894104a0bc51f3a557ce59ca16310f66517ce9f6622a11ef7830dc49c22c091e428219c28ce1c6705ad87d6c29b617bb0fbd857ec2c0e1e670b7d87fec390e417305cc9f5cc754657730e5c82f5c11ae1cd7051285b5c15ae4b730f6b98564770a1d850ab98275c10561f9b04d882f8c6792585904fc55dce2c4a17a313da820c481421da513b252dce144a080505028275c81421ed6beb9c30044a1e2ba50600853c42c4a250f0fc082c843ae20bd1041887424598a1da5263e505ce11862d4ebf39c756c11b6318905ad8536c17be08670ab38d242f4e7587311a8989cc124e14db055d921cac4e722b91150941caf8e70c010aae85a643d3214e904748ef22c8e716930549853f454d1587385ef9a1ce63126fb2a439c8a844b9a2d04a839c973474ca2d590e9d8fb8463dd6fb392e68f2129f67148d1ddb986cc6b6e3def05ef5eece13060c010a7885234c6a23bb72ad99ff34711e09110f0887424415256acaad9c5234ff9a09110f08924b2b367155d0e5e82af4578971b38b9a82254f0c561b38f1b8775c532d7eb38fa582b2c6c896eb38418910ca9d671e3735595dace1002095d11878d2342e32204b058c5aace144a503318c487d5ca8667a33060c828142bae16e70bab824dc2c6e0b3705eb8235c3fae0ad71d51876142e5257331fc88f2142a1609a10ab998562ae670a250b1287a4c94662fcd13308f214134261590ab98292c1296082b0fcd8596c679215a52f19874e472fe7769326485b145db21fe106299430c2ea63680af19c570c4afe0903052c8a07c3fc264c90acc5e8ce2c4a1cd70f9c8a65a9467523304d08a212a467543305eb8235c3fae65a138619bf4a98671d0d1c378debaa8671ee714b48c212886714f104c985db411da1faf0bd18bbfaa06716250b9c8903a806716250b9c82b5abfa72a91052e5bf4e2e1a77d8a7e9c7a543eb61e86abe9def4c144967d384339cfa43f997bd386229e6442b6a1c88a5e9d0f8c3a1a1f0d058695b8c82a651530ab98542c129616eb0fcd8596cf2a63b0f04f5829cc2d360b130f3185f5c29ae1e370eeb87b9c3eae66d2ab69c7b6c3a0d66d38478858943d262c570b9b854dc3fae0c3727c99154c3aca17a50e32879942e720ad731899578c146e09ed0af6826d43d6a0c5305f88da043ac608490f6b8275c2ac20c0129a982d6c3ab616070fc0876c42e421df8a9a9c53c42fb609bb05888a5a411b614db055d8742414622a2ca2a9da44c52d179538f8995d0cc422171921a182c62a2a71deb04cd9778a82a708010f4987ffc15da72591d8787bf43bfa09eb0af5877ac17d617eb1071829cc3ce6157305b987dcc151617cb0e35873ac2d361c5b0ea582c6c1536150b052587e6c28d61773052e82c4cabc649e2a7c9c5894ab261d650f3285ce43fae0ad72341855cc2dd61f9b0b2d9578c15da0c373189828dc175a28d8aac9c7f5ce226084124c9830dcd2265712a4c9c20043d261fff057689aec761e1efd0efe827ac2bd61deb0bf58838c14e61e730ab987dcc151617cb0e35873ac2d361c5b0ea5823ac1636150b052587e6c2ee60a5d05899578c29021e3304cc855a42c861e19056c89dcc3b9a7c82ab89c5894112a0a6d16478d65c3b0e30f905ad855944ce96313847887a4cec260ad6ae89c52ec15761ebb05ad8536c3db616a7049382d9c6f396913846d8a4346f117113847887a4ca8260c372791828dc8cc617993b09d1a0c2ae6150b0b7587e6c2cb655e304f6857b45db20c5305f88558c64ce0b131d878c3742d35541384008300415da26bb1d87827ac3bd60beb0bf5829cc2ae6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b1055c879e428c61c630ea9820f43f8a16b30e598a8e2dff714f10b128557413264cfb14b48598416c21d5b0bad8236c39b616db05ad87d6c29b60adb0f6d874ec1376087b0bfd8221c2c761d47055d8311c2ace0bfb0e93875c44f6a0ab104d88742415720a790f3c8518c38c61d53041e9972c3f8a16b305aa8c80c2b2226a4b67dc7964d6954cfb994489a5461f229a8b27dc2d8456fa478b134a8c3e46b3a3896b87dd29342c5e5282b07dc58942b921fa50fe4820a44542346d0a5d872ec15761ebb05ad87d6c29b61edb0e9d85fec2d4e0ae7046d877ec16ce547b05b88268452d225cd2f3d874343e6e1cd70feb85c342b5a1f0d2526579ee144a1fff0e9b854dc2c6e16e70aeb824dc2eae0b3705eb8235c3e6e1cd70feb85ecc2ffa15ad278d8debcba25547b8aae8264c3ffe1eb104d89c18c15720a790f3c851a428c677bb05018580c15860bbebbddc55741326083d0ea985f8c3ffe6f030e9b52eee18021d710fb887ac4eb760b5b0eed85fec94aa1760baddc30043ab615fb0fc085b0496161ffb050387d6c3db614670b638724c125a0accb75dc58943f4a22a12d45852ec15760b5b0a6d85fec3bf67f3ab95dc75c417a25fa905ad8776c10ce0c0104d882f8c520a1d710e4987f442e9a17610f9085c842e5a1df92b698571afe7708310bd18724c3cf20be3055c55cee150a5d0ab39dc53c42c4a16650ab285d94780234f90f338259c2ace0b6705ad87d6c29b61edb0e9d826ec3f761d4704e387e9c11b61ebb3f1d9db6c772239acbf1dc300429e2162505e887f4438e21d090fc0872743a4208d5263e8543445c21f2d0ee28750c14255c3b8600858942cca17651e008d3e43cce15671cd682d6c29b61eb10e9d85fec11b61dfb258587e02dfb708010512825743a4a08a519e48a99c5b8a0b9b0fcd8216c14e6157305b982a2c3a561deb30ac9dacc461e1719058c913643f3a69dbb0ed87d0415523b9f05ea5876e1002095d0a4085aa42a4208bd05ea5db6e3fda5e0aab6dc30043f5a3a651de69ec2c3f016adb8b1285574132608c30fe29f3d43aa6091119f79a9745a460c330bac856f42d2a146305345a36e2d5a724aa46dc53c42c4a1f650aa287424132263f5061c5bd6e12ba1e9339be87c4c2e260b630ab187b742a460c5305cd87e6c28b60a730ab987dcc1016097325255d56e3a1a795b056a85f5ce335795b8e4687f5ab2b72c753cc8851d4e2b709410e685456e1802155d37cd87a642d3225f1292d82d6c3ab6167b3e398fedc3f0208190ee0873f43a69525b8b12874ec298e17c70fb888a8410521fc9055d9c18c29b61f47189c5616e10626f9b13bb8756c11b60b5b0a6d874ec15767b9ab7cdc25ec16f60b5b056d852ec3e767b9b915087dc2b7371fd70546820da973709271e448b412a737097b0ebd82dec16b614db056d8589c3cce09a705338e284511a0ac2accdc5894701a4f8aa4cdca15c186d719b8a4695a6aa3371d2b0b959066e14e615730b759fbaadd37355d0fea82e54da55569b84008589412ba561b0feb9d26c185216290ec79ffac40de6acb103a852148fd6661aba4dc8bbc6f5e206f278d929f44ff214d73ff59986ae13709eb0ef59826e14e615730e758542c3f362bcea78dc257440de78cb11b7879742cba391d0539874ac62dd731b84ae828542c7a0a4ca18dc997461a57d1b8ab185c4cda37080104788289412ba1e930fff8314c2ac60b130b918200c18aa17bd0b1685bd447460a21062485b142921561ba29587f5acc371fd7046b8f3bc3e6e1cd73395828dc49da7fcb2e15855cc10d6741b220d918aae837464b061b5506e7ca2462b39e55106e12ba1de50eea856543b2a247d0f6e858f4af81401b8b748dac2ffd716250a3999faadfd708c5364185694791e4a7cb3f5c7cdc8fd737af1c4e87f5ab7d7168315ca8730a97d7086d04aa915aaa7d770eb2d3558fae3d260a4d052e859342a26151d04a88314c12e2179b0498879cc12d60a2ca4f5c5934149a08a30e68587ae2c4a0a8528d55fbae2e1a522aaf75c558c18a56eeb85d68e5a29dd7170d25265dbae3d261f130b898748c7fc97aeb8e919c9e2b5d7095d0f49871cc12e617730539855cc3ee6169b0fcd85fac761e1f130b8985c8c3a467a7cac75c5c8c3db968eb851282d44d6a170eb8e8a82554fad61e34a075c58942aca3c010f338559c16b614db046d8c15a8ed7536b06005edae2dae0ad7049b8275c770a1ed6a9b5c2cd42e6a175517545f5ae3b0e0b870bc382d6c3eb614db0b138b9628ad7155d14918a36452d21d5b0bad85b6c16b61f5b0f6d8761c2d4e0ae70e93878d440b20b1510a08730ab4d71d152355961ac2ac229690ead8736c16b60adb0bed8531c118e15112f0e856343fda14ccac35c557413261d15053691aac524629690ead85b6c16b61edb0ec38291c2d4e1d270f1a9252c2aaa1d53041e8720c40c563ab9d6b8886287570a6d190c5f6ae144a1e0534c55b6ae12f64ecb0ebd5d6ae2aba0a6d0e8a878d4516a15551c105a6ae761e26baa4d5c21b46b4971ab9d8791c0aa357318f0f368a2da83571d5b2ca882d6c3a863666a755c230c1072250d04e159aae10da28d8a355c29b461f23ad71b0c5aaae815652aaa555c7454591d72ab98d285a9aa557248f1ddb85a9c3d4e09a718fb82d6c3eb614db0b13851ec3af636b10f4c922ae70ee3fc90b3485c542a6940ab963e85a9c134e0b5b0a6d8589c3af63322b395dacac2c49472b85948fedc3cd23a24b595c51b4df154b2b8b1287aa42c8a2cfd05ad8756c29762dfcb695c200412ba14810f6e929f45b9d452b8b12828e416ca14d72495c589458ae1f390aeb82f5cfc5717d730508735adc574ec10512538ae7ca26380bb15c51b4bb15562b8f4c8dc5c2d31462b84ae881bc3bca37ad0eea828f4b595522b8f0582e6c579d422b84c985eb44e415c2b840082574df967fcb041a87f542ae617950fca825cc3bd6234eb815c79742cba16ed0f769c9e2ff97150b0b7590a02df971d2b0b95829cc2ae6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ddd05ee9975a926f1fff0a6b874dcf46e5e373f1bd742c882d5e378600855743dca15e50b4085774eeb20a9ebd1bc7ab43dda70c3283387972e46f16250e3285cdc3dce15370a6b87ffc3a6e17d7220b9425c3d5a2fcd061b9a0de2f46083125dd5c0de29e216250aae8264cf7ae0c230aab8923410ce5a8b05ad87914a1e97bd7860085574bbae15290e9487f9c2a9e09812b4b9e15abbaf155d04c987ffca3ae1ddd32ebc280c2c060bbf220b82b0c3d5a571704d35475e180216250fff9035c3eca09450f2298b5c3b020a57236bc2a043d0244170e5687ab42d2e650b054b58b5e180214f10e84852ec15761ebb05ad8536c3db60867049382d9c2d2633570bdc851e42b027856a06bc7ffc110e1c8705ad8536c3cce1c671c729f69ce92e1717042f85a7c153e14ad27159c30ca0cd7d578fff85a3c2dde091f19fc9505aaaaf16250532875943f9208290fab878dc3bae6156a8abc7ab42fbd61578aae8264c9cae0c230aab9ea5a9caf15370f73853c42aba09930e8496a2cad2e346d0f5d82a4c2d261edb05d182d9c3aa616e30a6b85f5c10796457962b8535cb52d78578b128264cc72e14bb0e5d87aec16b61f5b0f6d874ec110e08670a9d82d9c3eca0a930b498e3943aa61c7904f182ec43ae163978a78858943a121e450a788264c3a121dd1053c85fec3ff60b5b0fad824ec3cce0b3b0a338e3943ae20a930b4982ec42b463244ab4bc5894128a15a33d4bd6a2c49195a978beb9ca5c3e6d4a9785468e23ae52f16250542851cc3c6e1ee70eeb9e25c3fad4c978ad196faae92f16270f338cd5ac92f155f0a568757af12f1e6d3b8b9c25c181e7b16b84bc7d5cf22d50978e9d822ec16b61edb0b138799c2cce3356bb8bc72349acd57178a6d87f7c38ce7da6bd8bc300429e2155d04c98308c38de248d04338599c16b61edb0ead852ec1176296911509c85af22f71170f6b5645e2c4a599b0eb29699ae22f1c8d1c275445e3a4e5e170f6d85b6c52d15e178600853c42c4e09270e9382d6c29b61edb0e9d82aec2db672178bb887dc43ba217d111385f05e144a16b90502878dc3bae7816aa0bc2fbc3d5a4417bc339bb82f02f1fff0e9b854dc2fae14d732f3874342e6e1f370b12851cc150a1f570b129e56c15aa22ef0f56822b4f5ce1d650bd2874e45f9a0c370f739edace9160be304d89caeacbcf17372cf35179e3cda2969136b5679e3eae1ee72d739879ca1ce1fd6b0f3c2b54dfb61f0d3c3387ab4115a42e70b12874e4eed2397ebd73d5cec2c495ae7a8739d39c3fae6ee1045687ab485cf16250f9b830dc28e60a8530d95d39e2c4a0b650f3287f5c3e6e7e2b045687ab49d660c36a873c5894bece1f370a39987aabecf16250eb282d943cca1f370f368a48cc75629690ead85b6c61a20b5b0f6d85a9c10ce1d2714468730a9acf16250aae8264c140616030afb821fc28e60a850e6185a9c134e0b5b0a6d8756c2976296911508d88aaccf16250ab285d9452463c00ad33ce034ec556a678fa889b7294cf14ad051b5c99e17e214d12fd35899e2c4a14731c2b5f19edbc6296919448c3e4712d74678a7885894160a3f9ca233c2ab4146d78678e8685c343e1a7858a433c9384716a422aa833dd56c9dd560678ab985eac3ffe3cdcafd3c2894170a4b50a7d3c55742e6a0b35058a8a3a28f4f15730bd582232b74f155d0e4185a0cc39573a785f8826447c1163a784d98a5f413857da78b1285e8c110a1692a6d3c540c2da575a78589858f42e2565a79a2b85a9c134e0b5b0a6d88b12934f080104ae87a4c56da7fcb0e7582bac2ae60a730f39853cc17e61e2b0435855ac293614ab05cd87c2c3d560a5b0b4698c9cfe4e1713058996084c696163d0ba9857b43dba74cb32c5831043c8208b5043a5fc9e1002095d0f498558c16c65627062987b743e2609ed0a81878f428ea0c413a6558c9e144a095d0f499c49cb042156305b18314c3dba09ed0bc28aea2b24f095d04f596b2cbc4d71278400875443f6226dd0fe087182bc4f1fab0b468c3029c4f09ed0ba9876d2ac4f095d0f498558c16c65a2786298548c3db94a27b7ad827ac3bd617eb0539855cc3ee6080b3a135309e8aa635a4ba13c542c2ee668dab213c202ce5960c0abc13c2574ea061e92b413c761c634a3f28b813c7d942c4a09930ebc829e428c624a3055c53f1e3d261e5d187885972cf8f3c010f338559c16b614db04bd8249c4eed53c78fff9b51cab8e08db0a6d8559cba8e3c010e9b5571e180214f10b128264c52d232891a9c87dc46d421d3b059d82d6c3eb615fb0b0387b1c2b761ffb0e639751c10ca5f4724638754c3e6617333063874b43d620ab104d887e043a120ab9053c879e43d821d4d21255231e13261ed304e987b32c18f09930f9985ccc3e595f4786008557413261f15044a820f43f021eb13ea382ae43cf2146305a68754c3e660b2cbea3c304c8b495d47b3239f61ada8f0b553ca38a5a465121f7116ad9fc1af28f155d0ead85b6c4d2a0b5b0f6d828d43a7614c70e93875c4107a1e2d0e3182b32cc8f5447327d933ec52d215610ead8a44c16b6388f36f18761c394e734b0f1a87c544cf55447860085894151a7107134a8d4e43ee230f91b50874ec1676173b0e9a82d6c3eb614db044a857ec3d8e15bb0ffd8731c3ece1c870fc087d943d626c86bec3c30042c4a1fff05df9bfece20e3289134a8d4e43ee230f91b50874ec1676173b05ad87d6c29b615fb0f63856ec3ff61cc70fb38721c3eca47073f839b21c3d6209b10fc082ae46a6e1d34b643c53c413265d070ea98518cc4b21d790f9687b243a12081d19cc9092cabe66cfabf83c30042aba0b550baa820f43f021c63173c51c1e2aba09930e8a9d41c860e1d532ef988b64ba0d43078a3185fb43d995d0784c987acc39661f2cba83c300429e21eb1055887e043a121fed0b089092ae20f16250aae8264c52d2166105b0858d43ab6175b046d8736c2db60b5b0fad8536c15b61edb0e9d85fec110e1e7b045382aec2ace0bfb0e93875c44f6a) (ReplayFast.packedGroup 6 0x95d278f820dc3bca206f0eea820d410fa095d051b8235ca8361edd19e4828f41736085b053982dcc2d561ceb05559162a9e3f08012bf782572ae3f1d2b14528f9428e3f378932d35ec7e1802155d04c985234db565ecb1ddb9587c2d4e1ea704b082d6c3eb636b10f4c8589c3cce164705d3876a43b821ec10bd4820f4b74e14fd3f848af543ba65420ab0fc300429e2148d36d597b2cba263bb73dd99140c711e16a70f53897343f020b5b0fad8dac43d321ca10b138799c3fb61e3b0f438591c174e3717180f9a744b74e1e312f0e8fc8aafdf14e50e72877528fdf09a1041b8200411e2095d0f49828dc11ae0bd72a7785654123a519b22e59d3bc39d60aeb0b75829cc3ce615730a55856ac3cd60b9b0535853cc3e6a28d1057a85f0428c208150520857542f7a646f0b1e855343dda16ed05f88314c189216330b165d3beeb9e0a24aa77c2004144a095d0fff8debc83566dab1ddb9eecc6d621e990b5387a9c15ae1e69059482d6c3eb6167b0b13851ec4eee7c731fdb87b5c2dae09d70ec2858e43ff208c53a37876cc176633c905cd85e6c3f360a730f39855cc2c96091b0ea582c6c3bd64a6f0eae830f42c8616690f6c821042f821480a537c200412ba1fff0f8187b7414b20bbd06208cbe41031746f85128e1d4e055646f8fff9466c2baa1ffd0b0d9066c3c35706f8400823c4144a0b910bc887e4410a215f10b7b9e8bc12ee148d20d59b6ac776e7bb312e68dac43d3216a70f5b879a416520b5b0b1389ddcf8e63fb70adb826dc176e1d850ffc82314137227c505bc5fabe3f56609b04355babe2c6e56aea757c993cbf1e73caab57d18bc3a1a5aaf0f5687f5ab55f0b370feb87c342e1a1e37215758abe29421e0ca157c5894150a1dd73b1787b9cac5e09a10f6a85b5439ae086105d0902bc2aee25b910bc8eeda815f0801041b8235c17ae15d70b73824dc2eae7a8f3a7b85204bd963bb7051b871cc2ce609730b4982a4c134e0a730f39855cc12461e630a6d871ac12d6150b0fcd85cec3ee2177104a8824c42a9a27af0b165d8be18325282ab17d2934139e70faa317c2cdcc45d7a2f8576877948b42164d19e48b64438d5622f8bab8d25cd85e764eae17d222cfd9d6c2fb41787d5c3c6e1ee70eeb9222a885f14f10b04878249d9d682f8f1b8775c839d702fa6c5830842901602f8512825743ffe0bb319e482e6c10b60a7305b9874ac2d561ceb048d82aac2baa1c5d22c5822d4e4f20a3d044187f84176975cfa3e58af3c3b66179b042d879cc16e61dab04b582c6c1556554ea0e7d3b3ca59d7ecfa9cd8dac4b99e1e98a767c96e4a7361d3b045d8dac43d320b5b0f6d8589c2cce60cea967d4e6c6d621e990f739733e18024b9b30678219c2cce0b5b0f6d8756c297608bb115087dc4851e1770b067d91cc2ab940cf8400825743d260aed0ef2876d4176a0c410a4082f043f821f950aea828f43dba0bbd0fde88c042c5a0ad70a8e85c0c18a5554f8478825743ffe1595048e8f7dc38ba1f3519348a34415ea0c490448858b438fa1e42bb27dce3c1342778f0b7382f5c2bae1fd7049b9be3c11ae624fafc78735a849f080104788289412ba1e930520831042a9a14750ba9858f4e2420c530f6e9a99c3f0608e31e4582fc2bf1f5a4304005be3e12e62faf35e55de3e2c4a1ead0a56827bc3cee08970baf93e2c3abd738fbac787ab413de1e770baf87d7c3dde1f173f075d63e3c6e0bd7049b8775c2dce15d70feb8235cc31d718fa46d87694d5b5618f85128735cddc2252f0f529af2cd51e0a373d47881bca8357a8f841b8debcf3816a8fbfe59b624b855728f86299d62c3db9628f99449616a851f1ca119d85f23e3d3216993647c2ea4eb954c8f84c9878d43b0e17870fc382d6c29b60adb0f338269c14ce2436b047c8a848bcd408faf878ae5cde1d5f0f9bc488322de1f31f719ce88fdaee1f0c193c8755c3e3a8e1e0cb387c53c42c4a1e9304c9821243a3a1d09052e8791491e216ed2aea8754ada1f08f10a78828943e8a14c539d393aaaf21f7c1727bb8535c3e6e1737162b8589428e6660ebf07c22b4a81d5e0f8a9b87d5c3dce499b2c8b9299acc1f6ff70e8687234f01e720f0eeb9b03ae41f1faf0baf88bbc3d5a08ad375985f7ad81f640f0a9b937dc881d540fbd7387f5ac81f08ad2207c8bbc3fad780f8b1285c5c14ee16ef0ecf826bc113e22ef045687ab4efed6ff78eeb854dcd7ed77f78e5682a7cbc6e169f053287594dd756bf7acfb85f5cc7ee0ad5322b58fdeedee4df70fd79bacca2ae175ea6fbc7f5cd1ee1ead0fab87b9c96e60c36acfbc22b43cda166d0a369dbdc113e0a9f0b4f9c30cb1ee6e2b27155dbde3fae44213861963da8def16252e8995344c6721f650ea182514987162f78a7885894297617bb0e848771494e974f78b1287594f1ed64f78b1285d94f1ef33931150563de2e1a5074b47bdbf6cc2b215730a85820ac2ed614eb0b7587e6ceeed4f779ffc85892eeef1fff213b9e5dc3a6e16250a398797c2b7e0b57053785c7c10fe160f0b3f949dce2ee163f0e56820c4b8760b3ebcbbc58943ffe0b4f0a3982b3ae2ef0a2538619d9dc986615a52d5b87e14108a2682bb3bdc30c8cee1d0d2d5b519de11e21e933e408af3c2cba1d3327f0549de3d5a786739c0509de3e6e7d570f6b87ffcb0ee164f0ecf852fcdd665157220b561de11e20a250b12855743d2609930fff9f2dc3e8a1da50bd287e942b4a65370fc28211417e20c530f8e9d6dc2fba1fdd0f11871fc882e2fd90f56828faeb6f0c010aae87ffcd56e61b70e9487f9c169e2fd92b5b85e3ac36f1fff0e9b830049d6e1d81236b53adefc6e5e372b5bc7ab4e186755b0b2e96ade2e1a71d8b55bc300429e20b810bc08314414a268b6be5bc300429e25557245b82e042f020c510528857dc181e68b7a84b875c2916f08f10a788557413261fff391b9c0dc1812084905f8994dc926e17dd0fee8308c38fe44171246872b43d5a16670e9f828fc3db60ab10418822ec3ae165378aae8264c3ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44cae160c200438ba32690e98875243f6217c131256b306100208f105128310414821641347582fc43a621fb10a5282c9410b1b8c18f4a854d3b18308010be08524429021d31052087ec3e1830a410f20851d42a9a153d1d58683064b5a08b4e060c7904176980c18478828943d2615ed137a67d0672b2300123b56bd071902f8410456b4d042eae1f571a4b8775c2e6e1e3775a061d0618021f710bb887f443d621f80f5a0c2cdc3faedd810aeb824dc2dce7ae6e9a0c200411e20a250b12828e43aca17a50e32879942e721f390e9cb79043e0208810ec882e443f2215e70fdb853dc2dee17f70ffb859dc3aee0ab70f5b872b5bb0217773a459a0dc2b6e1d85050285ca413725e753da88532bbc830b370b1b87f5c395a1e370aeb87d5db88216e71e9482895bb020937412082f5d410217e705c787e3c90ce748b04339a0dc16b60b0f0afd8581c140a1cb96a2060906391e0aef3c87874bbb8831e570fa78547c38be17bf0497822bdbb02770eea20c7e3c3a1e0b0f0a879d42c770a1f0efc20eee05ff0209a11e9485cdc3bae1e371a4ba41042d6e6d8b0fe76410780826d8b054b9d06b8083878105bb601063f36785effc0c7f5c2eae16e71e94878dc3baeb78147c0c74343e1a5282dbc0cd25c8a561dd70e6b85cdc3eaefb80c3c0c59b4885dfb818f739d06b770309370aeb878dc11aed2810eeb87d5c3fae08f10b12a360414721e650b9cb76053b0209f132d0776061342cc80cec0c2f5c166e16e70b1bb82031b03fe8178c085cdc17ae0b370bab85b9cbf1e1c7304b9829cc2ae61ceb0a8587e6c6a9e386f12bf7c6062eae1737059b85b9c17ae16371abfa06076d020a24ff40e9a042eae0a250b7382f5c166e16371177b5a046f5db681b861b5a0640de1ea5118793c6b4d030bd7059b85d5c2dce5f8f0e39825cc14e615730e758542c3f36354f261974a063a1a1dd70fab87f5c2c4a1f0d0b86929341342173712bf8799599036d8b061b632063b1a173740406d2063a1a1f0d2775652062cba16ed1ba0692078102d0811bd792934df1e571f39e5827ac3bd60a730ab9873ac2a164b80e840c7c343bca55def040c235d4103770f2019702062e1a252ec040c5894bafe0a390eb285e9438ca1e650b9c87ce43a721fd70f56878dc2bae1757059b85b9c2c6e09370512825743d26099329bf874342e1a1f0d0e6b820dc15ae16d70f738775c3eae08d705eb98dd4174209a12fc787b542daa09d50e39859cc12e61d730bb99d8ac14e61e730ab982dcc3ee60a370a6585f2c39d61feb0e2d827cc39161d4b0f65825ac1436095b0a8587e6c119617eb19e4aa0042c4e1e27049382d6c3eb614db043385d9c15ce15676a009affc3aa609030a61828cc18a616ed0422829742da61e1d04918528c394609b3311287b7411721e6304eb82da4100a08c50bbc75006144a1e9305a985a0c18a6151d0b6282974f7fe1ced1a5187b5b50030a2504ae855743d2644ff35ff82d4c18a6151d0b628297439da7bff0f6b9325c2f061d430599953fc10797bff85128281494b16bff8478828943d266eff0f0e854743a3a231f06298d76417e279ff3c0c8fbe413ad79ff851285e0ca0322d810f6b852e4140a17290e518534417716eff8478825743d260993052e87bb42dda0bf106299316414661d530f3382d6c2d4e1cc30bc18988c166654ff861e8238c3db944ff84ae855743d260993048185a0c3906083d05de87b74115214bd04918528c18a60a330a8e8754c14ba1e6705c682d6ccfa5537fb7c78235c17ae7d7fb127924aabaff6eaf0456878dccafd757f8aca9bf7c3ba9657fa73f87f5a8aff14bb055d82d6c29b6097b046d8249c70d1617f84bd875ec16b614db0b13899a29cff603f0e8687c342e1a0b370bab85b9ca4fe4a4d0eeb94a0aa4ff09d50aeb858dc17ae09370b12910fc1832086105d087b9c3bae0a850fab828942c4a08373a7b8235cfc8254d11ddb8ce4cbf1e16a70f53871cc2ce6097305ad87d6c14e61e730ab9859ec3ef61efb0f338739c2b76147b0b7d82c1c3d0e16470fb3873cc2e161d8b0e75827cc39161d4b0a858292c3f3633c9369f94afc3c723aa30b6b8260c1186718ea95fc23c42c4a7d3f05088266415ae09833b9f87b5c917e1f650ac28b71498b27266a45fc23c429e20a250b1287d143b4a2dc53ef982e146859773f8a7885894ce1e16450e489f7cc3eca1d090be2877142dae348104eb5f4fe2f321d992a9f5b4fe144a0a050402902e2aa7f08f105129b8fc3dae670f05f887e145b8a1f45237b8275c118a6d0f0b6b5b8fe11e20a250b1285ae43b0a172916e2824643e8a4c590f3487d9417e27a8b058487bb42dae1745052e85b1416a67ec4a21fc735c2c4a1c850eeb87b9c3eae7b1f041b580fe3bae1f572fef5ff7e8d960800afefc7b9cefbd6fdf857687794b6bd77dfbb6f85b9c126e45df05eb85d5c11ae0b370e6b9377c2bae0a25285087a94d51e7e40a6efd7e3c2bae6f8eaaefd5c7c40de2b0ea2efc23dc109e1e9f0e5f8d53c185e1ceb0b75829cc2ae61c7304f585cac9d5d76df8b1283064390a17b13395858dc166e706f049b8575ce9bd62df84ae87ffc147a1edd16fa87ff299bf0a410e685d37e100208f12baf8238415c248df3d8f8525a91bf0aed0ef282ed42d561eab0539879cc17360aeb19e48c64aaebf6f8f2b8f853d4f63e6c5eadafc2004144a095d0f4987ffc6f6e091d0aca873ac15d645cb0aea829cc3ce615ab0f358746c39360b9b0f8587aac14d6089b052d8cf24849e14810fe085f042c5a16f50b1987ef43c860c530f6e8538c29460a3d04629e644bf716c5fa94f826848fde0aed0ef2881bcb0bd785f99e49ff2ab0bf0bd70400825743d260993051b8235c9d3e0a730f05852ac3cd60b9b045a8cf2470de37ad05758240c3ce61eab05da9033c18821e990a40825ec3af61f950fe082d6c29b615d50f338269c147a0ac30f6e85d0c3f7a1d533300858b29d3f0801051285c2c39d6702b0e2e82ecc114a602f38179c9e2a53f) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6b04f58726c17360b2b057587a6c94fa76eb0a2e85c4c2baa1e33044e8765415c5cf11f38887a642d320aaf04d8ac4432e231f0d538879c4756222776d388c2bb440de2e5d253e90c6b76236a4339c185c8c3e25eb11857690c6b56231d5b1cb282d6c3d620ab10e9d8ca443ee1e3118512876141272fd10c188c5ff50fc1fd118ad685ff58fc25f8f0e39859cc14e61e730b4d8985c3e2660f561f085c4b4a233c750b7571446135a08a30576881bc5cba0b130f2e873ac15d60a730f39b2043622339651fdb744462c4a1485058287b3b422315ad0feb704465cba60f4c088c26b571c1fe118e5a87f5c2bae0c010b12825746f5e388f3a7b8ce4c2c6e16e7046b82cdc17ae1ed7049b85d5c15ae1f3704c185ff42b5a15c304d38536c2e7684e13a338519413ae3b5538fa983d43f02169b0f4d8566c17820a730f3982dcc38e6174b04f58732c2c561f2b2fc79b4ac106a1d5d106e7a0462c4a15651a7c7204617360a5b65707c0463a76173b05ad8536c2c4e1e6704d38f0047101ffe186008557410da3b6546908bb84166a173505aa85fa4107a1e7b0a4a8d38b4fc3b52105ab71f8781027e90c3f0d6bacbf1ea480ddf0deffde7c217cb05399b32b57c31c8d2b33aa38317c30a6d13f27cf86144a1d850b949effc77ce7eb2d1f0c5e1418a5c3e18b39825cc2ee61e730ab987dcc15361f9b0bf59e09c39c5f5e18b76b57836bc309511689757861002095d0515871ac39d61c5b3815829742da61dcd0526879342e821d3d0b5a8785363c31deb43307478617361f9b0539855cc2d361deb7d307fb86100269ab0b7685b4c3c9a0a4d0e81829043c29f6e19a4ba31836dc31f230591a5b8612ba1e9305b18558c507586e185768748ddcc1bae1f470b3383b5c308f104f69e644d971aae1850a8293395c30a2504ae87a4cf04e17630eb187b7418a609ed0bc29369bf9c3095d6c7087a4bb9c38ce1489087ffdc4c20c56e670ed3843fad8ce185f3852dd2241b4e18b73a9383a9c31e930b4d8c3b41335a4e18baba448389c3562728a9613863f5a353972906e38615dad160ec70c5d8c3ac65a26f470c7c343fada8e1f870b238652d26de3056b7c387bcc20a36d870ee5842eae0c370ace87ad59ec20a734fb08ea8c14da7c66cfb0c29b4f8cef361056b73d8611e2095d0f498782c12561fab0f3582e6c17e2168d0629a03042ac623a31860830b414fa17310b2a7cd8612ba155d0f498762c2c961f1b0b4d8da04c6960b630ab18314c3f3615730ef59f6ac3dba09a1061e8eb5c6b2e30f9041e8270c2efa0b34dcb0cebb4761e175774b0cb97487c62b6d0b89873ac5b225626e8b0c797439d616eb0539855cc13d6099b1d8790c6bbcc3086d1d6b8cedbdcc31e935d308314d1cc315630a8e82975acc31ceb0b75829cc2ae609eb4330c266df4c33b0f0b896e98617361f9b0539855cc2d361deb59308ec3c84b9b26184ae877acb1d65152f130ed4843aada261a7e385c4b84c30c011c478923de84220c90b9a82cd42d321715171b631861226bba15bd0a5183a8c322f9346d6518750c2b8610a6b8a2dc3dce1f5718c76e186180287a10aae66186d51e8ea140206a186144a14d75a908772417921ca50b52a7a843fae17570b738575c11e208d70b1b824dc166e0bd747d0fc68417e1f7a1afc7894bb6f4314d775d0b1e85fd421f574b5071e8759422fccc3d0c7b9413ca4c8eddd0c7435ed421c8d65d07ae8629ae17d72f0772e86144a14d75a9082694394a16a54f508bf343fae16e7059b82f5c2eae08f10f49ba685734215d71fc8875b416da084f0a2e873ac5a3e0a730e3997e3b73431e930fc98214c7f21e9a18a85855cc12e608d776507c6863c16150b0539855cc3b161d2b04b9877adb541fea1b24b872b43d5a0bdecf50c7d5c3dce1cd70bebb50831d4336a32fc77da8759421f570a6ba5a86144ab5210e5285a9428da1ee75d50c5f5dd541daa1afc7ad20440bdeaa1ac8b8575c11ae16e70bab858dc17ae1fd7061b8fe443d5a150b0ab9825cdd942d4210e6b7b286bf1e5d74d650c28942f5a14d75a90857243b920bc90e5285a943eae1ee74c5085f5cd0e61cd6cc50c306596420ad505eb85b9c2eae162579908782c2a160a730ab98762c12e61deb4b909d22c11ae0937059ba8c8526421ed7619082b5b2e430c010aae87b942bca1e8f0bcf8297d4642932104d7a8484165dcb218beb9645c3fadf3218478858dc2bae0bf0c990c25ccbf1e6158d190d7e3ced65c3218b229a0db06431625059ca74837a4316250a9c9f1cb3a4328690b4c7b4863c821480d690c756c29767466c690c589c72723210da90c589428e617d7631079486432a14f0d290dcf2ca8361dd519e485e541736085b316f829cc16e616ab0e7582aac3bca458ac890de32cbf1e8180d090c58942f461645041882b34298e1cc70b6382d6c3eb61edb0afd8521c28ce0a0730857988638e6609b04b9718862a6eaf410f1bb688374435e8b05f8768862aba099366108308c3ca615570607872342c4a0a850f368923410ce0b5b0ead852ecc11ddc21ca4087973384308f105f8874c4bf71cc218eeb87b9dc841f42184bd8c6948395d4218b1287ce4b85de4218e46a90863eae50e6e210c200411e20a2543e09c0acff961ceb0575bef042ae60a730f39855ac3c160c4b0f858792c14b615997f60ab30417e214810e8e874c42f820c212fdc820b4124a375b0fd882134a18587c1d0e082893f78308010478873ac15d60a730f398782c29561f0b0f55822d5fd82aec105f8852043a3a1d310be0afb03bb83080104789ff2c56da15730e7582bac2cd60a730f398782c1896154b0f558546c13328ec10a4085f043f82082168e087ec416a2c1c0e8e0c2894294a09250a6c68706154ae6c0e0e0c2fc43a3abec0ff60c7f84d1d5bec184788289417e20ac52fdc6bb0610020c41606063b061002095d0f4987ffc1882f0c0f360c2004144a1db305d987494114a33c905cd85e6c14e61e730e758722d85821d9d393c9fb1416a2) (ReplayFast.packedGroup 6 0x1753059182fc4b506a9f11d878c3742be5f9f1ead8b67c373e3bae105e7767c7c3e2bae12355830db53e30801051287f84bd160939043a90a0c3da1e1f18feb8735c186e81f185368c3e48f16389720758ae5bdde308f104ae82bb525621d0d0586b9dc41736179b0fcd8516d74c20a730f39855cc3ee695d10b85871ac39d6169b0f65825ac12e61f4b0ef582c2c7f220a5d59d8874742a3a08a30b918748c17e208b90f6ea5b84177a1713043e8b15c3daed5b10e6bafdc46bb25e8b3f6282544109a0a2d049887cc413ae339d1d02b7b44d3a22b0904bd6fdc61002e471056ba61c41782f01122bf82f34290222a10b0a98fabcee30a2504ae87a4d3ae215250f928fe44173a1e0b04858542c14e61e730ab985a6c38b6095b0ef5aa4c42e461d232b13b64c43db99d718fffb0ec5cae2d5710e9b635c6144a1fff1d87bd1c3aae3ddb14ed8b65c3cae31e930e91a56c418a6099b0a8e97f4bb2e3080104788289412ba1e930fffacec414e61c730f0585d2c2d9614ab060d8746c116affb10f4d8266c2b361e730ab982dcc3e16168b05358296c2dd61f8b052e874742a3a0bf1062983114f3224d8b2be99430c575216b50a40853442d521edd052682f0414aa08b905de82d8c179a98717238bd1c62ed209190ebe878e41285e4718e6b82b5c3dae230136f187a64cf8e617ecc38c2575fb62147d0e6b87f5c15ae1ed70fbc8275c72026de319ce8f005a561ffb18400825743d260b130f898558c16c60c530f6e828f43c7aebb10575879cc3be61eab05358296c10ea9d310aa67aec614badae10ee68596c5282731ad9d8c257438d61ceb0b4da44c414b9c3b18ef5888052c61fdb1ea18a58c4761dddb1e6d8858933b631625162bb56c59b630a391e9487ce497a6397eead8d154c3fad95b18512825743d261fff0491a1b84114617230e91a57452dc20c530b898547414ba1ceb053985fcc3c161e6b04f58796c3dba0bbd0bde821f41666fe310b168dd6c398a08b105e0a1ac43a6ec8e10feb61ac658ae1fd70e6b87b5c15ae09d719ce88c0472026de31449b4ac663ee3880c958c25743d261fff5948a42c5a16226ad172e9ff2c56daeb110ab9873ac15d6156b0f0d829cc3ce61ef30f05852ac2b56151b44589589c2c7a1d23569887b7311630b130ab182d8dbe61d0b1e7988289321630b9b0a2d829cc3ee61ceb05858fe4456d9df31851287a4c18a6bb316798c2f243e4a3f910f058542c14e615730e7585a6c38b61deb42986ecc61002095d13568b974ff962b6d758887b742ae60aeb051e878f417e6166b0f39855343d560a5b2cad674c658ea799138ad6b4c618a617bd043e854746182fe310bc68220c57227d1b045a614c615daa9313d7585173b2630c53059985ef42e25a93184ae87a4c16261f130fde8558ce51d9131858987c4c3f7a1dcd398d87b73fc6308f1052e87f3439d60aeb0426829cc3ce623a30f858dd6d744196318478828943d2609eb0ef5829cc2ae61ceb0b4d87e6c14ba1d1d0a8e82fc418a60c450e91bd7841625a2318478a1b8415daee6128a9855cc111616eb0b2d82974afa62a40fa18daa04761ee960ea18c542c161615730fb9877aca2a6b1e10a2d9589bb06309cd74a885cdd3fa1a8318f86abb43906309b10bb8620c63c16150b0585829cc2ae61f730b4d877ac28b64a7d0f89bf3842e259fd18512a6b4415aa1f0d576882685cba215c90ee482f242d4a3f910f058542c1616f1a10539855cc3ee615f30b4d821ac3bd6145b1ad4929f43e2617132381bf3852ba2d5d14a488b15c39ae0c370fd691e2c492acf10eae8d337c100195d18fffa6743cba31fff4890a5c444d5a2e5d253eba74533a33d290e9b7a7463ffe1d370e6b830dc3f5a478b134a89254b0b636b10f4c87b5c7f6e60f504eb77b462aba36b1364787a635da3b6d11fc893c6c4d5a4a7cdb68c25743c16150b0539855cc3a5609730ef5889b494fa5ccacd68c589586a20a390bd28719556a209a10b12855743ffe1fd7043682d842ac2166114b48735c3a6e1d5b0bad8236c39b616db0b9c874e472fe403305ad87d6c29b60adb0f6d91a0c2ff616870ec3858ec3c0e1d4704e38311c17f608c70e93855cc296a150b0b7587e6c7f224c3325e9a1e441246095575c8878d4186e098d0f4a82bb42b7a0a5d0ebc8787438e20b2cd5a8e2d4410da1fd6c5a8c7ffc76ca1fd712ac874db26a316250fff87ce43a6dc3518feb821b43ffe855114b48756c11b616db05ad8536c3db616a70ab38749c5f121d36d2a8c542cceea71aac2a8fd6443ffe21a50e9b76546116a9951d76085203d2a308ad0ad6826b5072209a15828a79457ca2a11150a8c7ffc16c229691e24878bb7ca314df05b0824bb3ca30c197c288b15c2e6e24d90feb8a5a43ab6175b046d8736c2db60b5b0fad8536c15b61edb0e9d8221c2d4e1e07055d8559c17f61d2711508f00518a2bc510bccaaf8378a30ad72341855cc2a16082b1fc8a514318a31625041889ed43b4a53c6ca28c7b5c391a7bff192087d150f21f8518512824e43c721fff0feb874dc2e6e16d711f282b5b60a31625162b874e43fae17370b308a5a43ab6175b046d85b6c16b61f5b0a6d87b6c3b0e163b0ea38311c3a4e14b575c8893630f231cb93db59b82c13620c1304fc7ae4629e2155d04aa87234ddd61f15041e8750c121a160d0b648564307233b6572c87f6462c4aad910f9c824bc7c720bced6c8e36444ab214dec6c8cd6954221f59184938f2251a41d59191ca87f44a2b5e591ef4885895d3221d65469087ffc3a6e3e390feb7a64763228d210fff874dc434a1fd6d8c8c58942eca1fa505328d1b43ffe1d37163487f5b7d230831307d77a461802155d04c987ffc144616230e3f8537c147e269504aa87234126a08950fc087ac42e5a1ec704e382d6c3eb61d3b0e5d885a365231e930576a04447f221e0b0a8582c2c14e615730fb9873aca2a6b1e159308516c28ba1d230f1988d2329230a250f4987c3415da1de522d085934394a1c6b0535829cc3ce6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad54cd4874357551b069d75485893a0d3cda90beb828dc2e6e1ee70eeb878dc2a6e1fd70436bf2a565221d0d261363ea62abab3a933e38c7dc2a6a23f70ae18589c157a0b5b7ad4825ec3b521e98f5d4c30043ab61f270fc085ba415f9b3a98ec38211c16b61edb0ead8589c2ef6562afed4c589575c29da8eed4c5fe5d4519da9f514852142c5dada99c2e87a4b9b531f0d6514aa0c3eb53b9a905ad8589c3cce3c011bce8fca43d4e4fd30a9a6e6a62d0e1d875c60666a64d5a3b0f60886a6a613d60beb053982dcc38d6146b1ad487933c3531e930a8582c2c2ae61f7358f09454d64c2145b182e6baa6290aea28e754c7c35ad52a830fb54f18a46e8a3a04eb54c28942f9278cb3fef69aa6115a15ad0ed6826b50551baa98b1287ffc29ae17d70e9b828dc3fae17370fab8775c3c6e1537676487994984d82a98a9bbd2a3f95316250a6b85f5c3eae1dd70f1b8735c290acec8fa54c535c2fae2c570b12a22a542221dd70f7387d5c3c6eea290f3285cdc3eae3c4914b4622a62c4af7290f3287b9d01521e7704f785d7dd45180a9d794bbca4181e25b912fc8f8e3de531dd767646bca63d7e1e3f1a528f8e3ee5314f104c9a58a42eda1f6d0476853b43b2e0af70f5f828242ebe17df0f1f858958a5215650e468d2941802155d1acb8cce42b8609c30ec382e1c16b61f5b0ead87b1c398e3a792cd987e04107a175505be874b38a5334a50b1285574391a71b3120a888e46b2e0b870bb287d6c2b8609c30e63966cc4281a1298b12a78a42eca2b97182b8c6945cd19e2996828cce43b0e1f8705ad82b6c3ab61f3b43a0658a62e6e1fd70eeba68a38c5316250582b20c3f45316250f82820c43ee19a299ad2828dbd45317b10a9bb3b23945326ad3c65929f5c191b2298400823c412ba1e930576a88c4b5d6ba614370bb9852c628e610f899454d676232e70f4d855cc14e61e73044585bac2e36165b060d85a2c14d60a5d6d709430c3a3a1cd30b5a8540c17e2d4c9052687b749b1614d10ae6852042d528d70f7e4c28943c0aea08e7e4c7c35506290b16ce4b9f24f196b3c8f3e4c28943e4a1ca51fc88782c2a160a730ab985a6c38b61deb6a64929f42e25b3c985129ff2c56da26ad172ebd2242ae61ceb0575929f4164a0c050ff9821ac2ad60a730f3985a3429561eab052db1d24116ad4c945648744bb3930801057687794ae3edec915b689ab4f1961ceb0575929f414e61e730aea852ac3d56e748ef64c2894394ad0b0f764d237d41824e9ee764c2895a5121ca50f0285814180abb49056a87c342b5aa83113569e32c134295d1253ea532458ad8ac98400823c412baacc90fe0822c42c9214810fe6831043c8217950bda854f43db9acc98400830b4145a33090610a6543a993e10904ae653262c4a1cd75064b83242e6e88c90bb282994146e1ed7061b87eb57d2188c984eb87b5c186e93490fd6a3923c193bf49040068326139a17370f6ba4d2413adbf498ef28c64cae3e15d50e758308414e614810fd5829046b527a2ef3a4c56541842d950e3a4c2574cb16a1092ae06ed270c9209cd7bc48b15d2ba21cd70b9ba85242b5e1e6f49a4c300429e2162504ce8ce75bda23a0504bd855ec3af60b7b05ad87d6c29b60adb0ead852ec2bf61e670ffd8721c178e67c711509d19c12da083104b8872c42d621d090fc0879143b527026d0a4ff9243dadc14985368df9302930a6d31477f927f09209d6df24c30042d321e996324873a43b522800c724d785d8c92097b05bd82d6c15b61f3b569071926f91e155cc324c7ffdef12c2490e3f824fc11be1e2f043785dbc1362086d124abd64472ca93512b15709262c4ab4490e9f8537c125e08ef04d8821b43e7224951cb2989f3689395d167c4a91243fade4498b91aab834893d04905d7855bdf093339d6f68825ec3af60b5b0a6d8756c3cce09a733e389623a093086d124abd6445cfa1699678888a84157614db046d8ebdc7f6e0aaee7c4c20bc93560bcefbc4e68243fadb789845682ab4135a16250fffb5a2567121c7f0e9f824bc11de1c6f051f892543e7226951a646ce274222a58956c4bf624105ef5911db2bf643fb134b9b4ec48c155fb219d8985d79616c58f1ad898fff824fc107e1e2f043789255eb2226952b1569626180216250fff875942f4a1c656744824fc107e1e2f043785dbc60aa26954270820c413621d3b36a382d6c3a6a160718ce82254fa8e1f80e744c58943e723e394690820bbad13be5150888589452d20b610ead820bc2d9e1ecf0fe782d6d42a2083104d8874ec3aca1d70e944f60c488cea4890f86828dd2162f4891fc8b72263c16150b0539855cc2d361deb6a447d2264d5a2e5d6a44d29f5291317132b1387c4b491317375c44828db091309c30bbe8ad8371130801047887a4c3ffeeef16504a42c5d412ed0913568b974ff962b6d0ab9873ac15d61e2b0435855ac3c360a730f3985a3429561eab798485c4c1626a60960848200cb24e1cf10af69962c2b261753045a8a2a46a2df30984ae87a4c2ac60b632b138314c3dba1f1304f6828f43c7a4dc10eda7b426144a095d05e487c947f221e0b04858542c3a160a730f39855cc16e60a2b0b558586c2d361c5b04b5821ac3bd60aab0b46b0425c2130b635084f18243db9c1098400825743d261fff0b8982c4d4c120803043e9962c3f9a08b519849c9e42ea6279cd304dd69c12b9c6098f498558cac4e0c530a81885d334130b610e6b7a827a8623f917a18728263a1a0b0d7e048fe45a86295d16104b56c458adc2098fffb87c43a6dfc09962ba5fc4661209ed0af6826d43d6acf6105398592c2f961ceb0f8d85a6d9012d5b170f88306575c20c375870829b4accdc8098478828942c4a0a391e9485ce43e72397f201987f5dbb62d4311b40830dc5db20bf131a5856942a26282704d091aab2fe3f9f1051c8f4a472fe40330febb76c5a8628e61061b829b5e7e209a113f27cfc611e21e932341855cc1116094b0e55826ac2dd61f9b0b2d822d414ba0c530e8e8234c5752) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96398512a4f64166ec4d95d1cb45a3f47317f979ac6e8e6122608d7551c668e62c4a14854dac6a8e6126ed2390e5abc663e47320c9591cce434952dd2398b12852156fb2095f05b0af0e582921cdede1cc25743b1a1c8d34899744c454266ab056f9ff2ce05615730e7587d2c15961deb04cd829cc17369fd946ccb00e43b5e08a30589ac0e63ec60b630a5c87b74127abd98e01ce3ea4cf8e31f7149b9032c47ed9fd9851285814180a1daf04b799f1c811db7d9dcec82a3416c2e7d99fcaa9f66d2266aab1e0099f1c3cce156705ad8536c10f6097b049387a642d323869245564f6615aa0b37049b828955bb2c4d968b48244d3bb308d776ece5664106dadd98e5aae7639bb31c7304b985dcc14e615730fb9873ac2d361f9b0bf5929f5e5b1b9d98b128521509b2a4d95f6c92e2da3b189d9b84db9884a3366e9ae8ecf936576b237af1c47bd084776e72ab5e906fb679eb2e2d9059bb45a41226e6d912e6bdb662db61edb0e938debc55ede6d99bd78eedc6f12b2d97a1085a9c3d32169905ad8589d7a423fb747ac7cb6744c21f12d96cc5234776e72ab127b78b6613069cd968b470b66ff96157304cd85c4d6dc21f12ce6cc2cdc144a4b2b0f6b85815c9b209a112e69c66cdbc5e4d98a4691c7b49b30a25626cc5ecda2d184d98b12856cc28e63c010f338559c16b614db04bd8236c124e25cd13bba0c857a4216990f4c879a416523fb71d12aed651eb2cf5984569f12b1eb30a25046b87f5c2dae0ad70f6b87cdc13ae16050ec29bfab76b33625051276d66d04e71b2cdacc2d8460aa478b509489255ab21f3598bd8a496429ae1fff7aacba5642d0a1e170fdb8723c15de081f048f8747db2b2b5210b8f7d5663ffe1f610af385f9c122e0b170acb8295c12aea7e16cacc244c155aa6a8f4accb15c144ad1690489878142c0a0c050556856b4135ae799432ca79642ada159f552c67967acb2aa5904cb853dc189e1fef0b5fbe5a3acb31d170a3b87a3c39de0a5f7cb4619663b2209e70e5b821dc39ee080f7cb46a9676f1217970f7b8253c143e1f3f77cc649662eae0a250b1287ffd90b2156d0f4b8565c39ee084f05278207c3d3e159f0f9f822fc157ea5690f0285814180a0c2f0bd7875bc3e72e519407482d7b90b3d799048987b9c29ae1dd70f1b8575c11aeaf990aae877742f2e15f705cfbbe663f7edda8d7ccc7d5c166e17d705eb85b9d9d91d799962b8535da2d1e7998b1287ffc11ca0b170e3b8263c15de099f05cf87e7c38be1f1f0ae787abc393e1f3905b0a052347331fff06148753d6a421ccedeccc28943d2608a30589856e42ac6a3e0c6ccc7a4c3e2617130e9197bab2b33c8190a6b87ffde3320c57052b877dc17ee091f042f852fd7432b0690f177c6663dce1625670c830643e72b3190fab855741326ce990eee8254c2aa61797583473a661802155d784c87b9413ca1d170b778767c113e2e5d13569e32cc84eae6915b6a42c500821ceb0575855cc14e61e730ab58786c3de61e0b0a55856ac15e61eab052dbd26415dad0997e547d266153e9499458cbf2a329330a250b02826bc16c20a6d0e9a8761c3f0e0b5b056d852ec3e7622a17d147c2663c6e1dd7798c74266144a09051e87a6065ee32091d368d8748d526250c30f1283115bb82d8c14e107dc66100208f1045ab10855d821481061087f043f620b5105f8820443a3a0bb50fc6820b3163349a7346d7cc662dceb068d98cc200411e20a250ec882e442f2208510fdb851dc29ee1ef70ffb859dd4a3217f90b02830142b6e0bb7728cc2d85f091a519c28cb59a42eed8519ea708ebb592321d770b128521416c2c148e48cc257415daeb110f2e873ac15d60a730f39879ac17360a6b0f26b9124ac4e1edd043e828b39c33da19430c85b9d74321d910fdb851dc29ee1ef7790c618663cae1ff75d0cfbf255cd1da198b5b858bc145e092f04e78773de4330a250b73b6065a9c2bc190bfc878142c0a0c055da46f0662c4a17b10babae22456daefc90f82873ada22216cf0539b14443ec6c1110589a982416465926ec0cc5d5df2d198198576bac454a221e5ce40cc2b542dce0a2550f4ae7a5f3d21e050bfe8575c10020a2504ae87a4d4bd20bc30fe18208c172617f705ae853746d7a57c1107185a6c3d36099b0acd8766c14e61e730ab982dcc3ee61c730ef985a2c399616eb0f958582cbf1e1e5d159e820d43faa15ed0bf28520415a2152123e0874642e4a09391b27697a799c208f74db48d53bf3d3b1e974f46e7a6151e0a4f0467a3383d3d31fff0a3f877dc3c3e08bf6e706c7a74ad2c5695a9082c7d75c1a1e98fffb03a53dd20a8f0f0fad484163d9ee98b1287ffd0ad214b70b478293c2c9e154f05a78233c299e0acf04879e5dd12d226ad3c65a42c500822b6d0f9c8721449da15730e7582bad18c2166b0ab5829cc3ce614ab057987aac2a36f4e90b3685e3be9d3080104ae87a4c15da1de53abfa9484116a37ad7764abb05e6d214810b8182c0c3fc21fc10fca9c9e418a61edd0471858b381d317574074fbda4166e16370aebb3aa59f91ef69859bb9da35ed3c769134a892542d321e992c2daf4848e55e7698b1b8575df2d1c7698fd698e2b0ed36de34190825ec6d4a617ecdb4c73ac14e61c7304f597e3c67d9f3698400823c412ba1e930fff82bb43bca757f5290bbb246f5a8ec10408852042e121f950aa6857542c7a3ab0cab4c2bb5fb62b228d2b4ed484137dc569da90829fb0ad3d169162b7e5a6144a17b35734765a7dcd240330f739f9052642cb20c4b4c7ffc3a6e1e3748b4745a76a421f36c8b4e57443bae15370f9b85894692e14730b9b9f90518c1ee69d650a5a835cd3091353548b15c29ae1f574b34759a616c249aacb34c5895b4d21e650f7385f5c3bae1e377514769a6144af26904828781594d31ee70a9bbf2a3e4d316250bd8ab1a47f2217d70f738775c3c6e15377514bf2a43e0aa5510f6b6b1a62c4ad0690beb828dc3dce1dd70f1b854dc186eea297e5487eb43e0a0b055d7087b5c13ae) (ReplayFast.packedGroup 6 0xce44d0a2c55942e0ac8b8c0a2c58942aba1cfd0bbe8dac42aca09c2d722c55551671ce45e32287b9dac8ae8850feb7591639ae0c370fabbc8e596f1c645860cae9130c8b8ff978fc7e91652d2cb78dd22cfe55d70a1ee70febb5a14186e69132e89b9be43fae17fd40c287d5c144a16251150828dc3f5a673b1ddb85a9c3d4e09a70ad382d6c3eb614db056d824ec2f761f7b0f7d8561c2a8e1e670e73878ec2b7616fb0b2387d9c2e761dc70543bee15c6220ad704c1a5e14ac5e2fdf46fc878e42dae08c3169a95234174a56dacbc2c2684bf1e74670e399eef413adfb85c67c87b5c949a09a11fb27ae1615aab2390600853c42c4a155d7ac285b842bc20a970e8a829b43c6ae6f90aaa9d6ac107a1fb304398720c7369f5858fab92aac186dd58584bd8da95e841e5858489a2614186eb185041bae6162c4af9697542b3b2414da15656dac6261639ae918558c2c20dd830a1fd6c8c2c30dc2c4a148540f8706163e1ac818c0c2e61853d0afc852fc7929333d0b170d384d9466dcc42f684c742c29b5cd09f685ed9c929f56909d6858b86aabe5ef41e6858b1287c15f4525117187c9d78b750b1cb54acc87c3573e1ea85ea18a8a14761e09eb0bf5829cc3ee6080b0bb9b5183450bfc85117c9289b050b2db10aae7f21638e609730bb9829cc2ae61f730b4d87e6c2fd69488da42c2005490a15950fe0ba7e3490b170d3f57824742b2a7fcb0b46aa7e3310b7a4b463c7a2163dce14d70a9b8b15c3bae17d70fab878dc2e6e1cd73d25a58e3010b5aeb70d4a9815dc0a0a5d678287c35e3f1cf058feba5c15fb62091d5914aec432e0b0a374382b4c14396af968c382c7e6da3c215730f319454d64c208a30bb187b5c13aeffe11f4974c16144a1e936482878943a6608c506298275c3a4651530ab98596d4a0a1f1305898ec3c3cc6a9a97ff0ad7834a0b169b0f4d829cc3ce61fab04f5858ac14d635a97f707241611e20a250f49a041418a61f1d05f88f76c3f0a3a8ec082c2894108a1d231d479d1f43e25ee058e7585bac14e6157304f582e6c1336b2611d87ab6a34c0b08f10512825742b3a0aed0f7685bb5e3f20bf10feb82b15200a0a375a0282e6c2f361f9b68f0829cc3ce6157305d59aa0c3a96b2611ead8310c12fa1ed8da02c7a4c18a6d0050f318758c12c616335df08275d64c21ed70ab982d2c2f563d5b0f6c879a47d25d0058fffbffe3200b1e930fffae98418a615637ffcec7842ae617ab0aad8223414860b32e7fccde8c2a698ff984788289412ba1e930e39859cc12e617732d75829cc3ce615730fb985f2c39d61f1b0b4d823ac3f3617eb1d879960c3e2617130f6e9589cf04e0963200885a8bdbf31e370eebb45a51bf309130b9bb17e5dbb1d5f98f73854dd8bf1e5f98512878150621c5f98512a27e43c0a1f574ae8a67e751721cd6f4fcfb4842ba9a9f98ab9855ac105989f98fabac7e3e3f35f8f63f06c7e62c4ab6f9051c8759416ca17a50f3287ce52ba2aaf9677ca2f8497d680f8e77cdf5fc3fad8ef98b738535d6df317d70f7387d5d35f1e6f98b138249c16b614db0b538559c78023bb6cd7cc775c3c6ec2f8d57cc71cc12e617730539855cc3ee61ceb0b4dbf1e345f316eb25c070be7a6f2b8f90b1b82f5dd8f208d776ec872d42eae8cf98b128735c3fae1ed766ec97e3cddc283110f828f08c7545b8f9856aa71e417ae1637647c6a3e612820810e47cc5d5deef2f379041b82a347f2a82790e6b8235d01f30a37061ba0105a862702b5d309aa042ae6c4e16b307dde62c4a155d79bc829b596f21daf0f828c3e465125b9b059a85cd4acce3597424472de6151a3f9521d57cde6396a08d74acc74de62d729c790b1b82f5d3bb21cb572bc85d5c11ae1cd70feba0c4530c20c37051bb8c443f5ae8117f08795e6151a3f95040082574875682797f3c828a4125208b70fc782e3d0082702b0ab9873ac1596099b053982e6d7b31fe798f49b59e4156e17770ebbae984114651530ab985badb841d679c33ca9544146ec2d935408ec3b0cf3095d0fe7820bc11468041616c9c0ac2ae61ceb0fa582b2c3bd6099b053982c4c1736b038c13cc21b53e81fc798fcd85fac761ef2d8ce3cc58ddd8f317577a9c6b1e6291ab4795f24631e613429478fa3ceb6a4b1d5b47984bd8da94db5594798b1287a4c3ffef0790ee182e4c2f26165704ab8203c3f7e147f0f9cb62e3e0f316250fffa9ae59d7293b96fdc821dc3c3e151f0f9caf6e3bf73b7b904f3872dc38ee1cf704fbba2e42aedb7b98b128521416c2a1b92fa59fd2c17aef9b90f9caf6e42f7e1fff0f2b87d3c157e1c7f0eefaa0c5e33193b98b428785c391e0aef040f8587d3171bdb98b128264c290a0b6150dcaa6e417ae5f4b3fa5be6e523720c0304a98253dfb5209defcdcc7ffc3a9e14bf0edfba8a42bbda9b98b0b8523c29de0c1f0af7b03a43ddd91b9afa59fd2d5171a1b98ad682ab43e3e0b5f0f8b87bbc3ebe158f7cb48257b9d731f610bf38245c162e15970fcbba2e4392da6b98eeb85b9c58ae16250f9ca52e56572f4b90ab68565c39ee0abf515c6cae6122e08770ff78547d457325cd0ead8236c2db60b5b0a6d87b6c2d4e15670e938f0044f09f4b98f7387d5c2e6ed8b8ca5cc215c2bee25cd0ead82d6c2d4e148d1ace762e63baea8b8cc5cc77bdd173d9594acc6a2e63c6ef538e45cc30042aba1d5b0b6d8a44c16b61edb04c18720c10f6097b0ec385a9c3a4e083d04e187df42efa0a992dde854d3ae730a470b2382d6c3eb615470b13855ec170e2128ed9cdc26c94fa89d8f59cc5574390615bd0eba62ce63a86160cf99cc300410f60a470eba82dd413061c830f60859a3fa730c012b15876a4526e1e270fc087d6c2942570efa9cc2f5daa71b539a71387a4baa7396390456824dd0a72d6390b12614e75272a3990556826b43f1e9a3905c76a4e6144ad169048985ecc3b5a0aad04d6a844416c216250a4292e6dec72ce3967648737d34720adee71cc54fd5ed20c3efb1cc2a34accec260eb1cc5214f895))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee70fab830dc8c961cd6d04ac200412ba5f8f499088c3d46420b1934ed85c635e2b14d70f1b87cdc2a6e1dd7738a859b54e29e715ed8a830db4e2b17370feb87b9c3eae17d7313376c563b1aa9150456826b4295a1ead0fff874dc29ae0a25748a872942d4a15370eeb878dc3eae24d90b12851cd6a2a14df044bae4536a2b1625528a879942e6eeba0d28ac5cdc49b216250a39bdb83722b16250eaf82a157541e915da9089363522b0a25588a85ecc134ad798d88ac575c2c6e0a25690a85fe4394a2c570b9bbc85429ae09376d0a87cdc144a1e050baba57443bae16e70f73854ddf42a080f68b27e856166ef1654d0a76856396afa38cd0aea8543a1a99f8d50ae2855e6b20836c50ac72d510c9f21584898535d6a41d2158512b35943b920bc90be4854943e4a16a5059babb94126e14d7162b82f5c11aeede50a9b85d5ddfca1e37740a85cdc3dce1dd70beba90843fade8158b1282b543e1a1dd70f7385cdc2dce1f570beb87cdc106e9fe50a3982a152ba29de4cff2e3e8411e1efe58478858943c6e1ee70b9b85b9c3bae1f570beb87cdc17e2147305428782c2a161d0b0539855cc16e61cf30b55871ac39d61c5b04b982aaca1ce1fd77650a5745e3ca9de5bd8f8735bdbcb1d0d0bab823c42dce0bf10f058742c14e60b730e7985aac38d61ceb0e2d82aacf2b60ad578d0bc794396a37aef8f2c20dc10020aed44b48779428ba091d393c822d56a7250c305daaa3e42a99aee58489824dc3ffe1d370a6b8200412ba1757707282e742f3ad2e50a7285b942a2e150124ba8782c14e615f30e35927aba5cb16e7047882fc43c16090b0a8582c2c14e61e730ab987dcc1756169b0e2d8256c3bd6145b0a7a8235c12ba1e930fffbfd9494fa088d0e5abe5a55262d4c90b918748c3dba0c530bde82ccbc1cb1e370eeb854dc2e6ebf64ffb2e8e9412b9bf65846b87b9c17ae17d747b287d5deec98f65eeb28debbeecb08f10b12b7595faca95d1041b85b9c39ae0bf11f28852142a16f7a50ab987f5c12e61deb4418929f4e79609d723818268558f21ed6feb2f86a42dce3f90eeb2c72d55aca16e759486b5962dceca68e6b2c5d5c2e6e0b37046bb5e64122609370bd885b9c17ae2c575732b059429ae1537041b852343baeb064f8b2c5bbd42ca149ee8b2c53c42c12157750b2c523510c9c1658e5abcde5830a0b0d7cb4b29a5c3529568d732c589414721d6505b285e943cca1f390b9c874e43eae14d70beb87b9de4ca08377cb48735d0dc24bd30b6b7c996396a15375632a5744b5d6f1f90feb82a35dbf21dd70f1b82b5d010a16d6d632c268530ca1cd770d49a6ac3fae1deb0546855cd45f21dd76c32878dd50c9d8658a7ab869330cb0ad541888735b50cb1fd725f5828db10cb08d705ebac1962fae0a254bd285fe43c0a160506028735c3c6e1ee70fabb3e94d22625cce7d2c7b5d58f209d6fbd2ec8e44192e7d8ebd2ec8e5f48997a5f0a287635974a1e3775d282b5506228f81463c8735bd74b1fd7591c8b6db974bfda50f1bb57e5274a0c1961d264e963faee5f90e6b68e97e8f21f12e1d2c7b9cf4961fd6fed2c2b551df21ee70a788264d084aa1a50fb6823b429da0af70b29828bc29eae1a50f1fa09e410da09550ec382d6c2a8e1ec70bd3ab9143a5a0b2d04d88284bc34b1fff5b52686967f2ab239659287ffc29eae6f92e8993e9c10dafaa50b5b87ddd6d4bba6139c1822351b3217ab0f7e855cd64c1faa58600855743ffe64f70e6bb2294776e16a70f538569c16b61f5b056d8799c2b7616470fe382c9c150ee8a5041e8720c162a15350eaa87e05184a1ff505fab6c94146e088d04eb85eac3ec6157358f07a2963ffe0bbd519272296180216250fd9821cc78021e6704b382d6c3eb60a470be385a9c3a8e0c270453a9c942aaa1d431d01854d414ea17154f1287e034e4b155d041e94264162acff90b6176c96a29662f715928584411e9cb258b12825942aca0ba50a328ce4c3e0ac324d192d1e9d64c1c3258600858942aba9425737c93e9c776e16a70f5382d6c3eb617bb0aa38209c3e4e17a70f33856ec2c8e1fc7059382e9c3ece0b05413c829c43ce2ea25058a85c54186a083d053187e043a869e25053aa98933c4b0c010a788264c133aae450486852842d920afd0a5987a734c4b14f10e3a859d418661f890e8485a44c3a1ea258600853c42aba09930a9a875542aaa1f810b09820f439068c250ffa85fd417ea09c931d387424d4ba1d52c612c30042eea38a30f60876f3284b16b70edb8228cc0ce5152c212c7d5c29e209934412853b47f2a16250a42a9f63104b14f10aae8264d6f8a1d5b0bad85b6d6472914505ad87d6c3db6176d0fb6825ec148e1d470e93bc5136f8b14f10b128264dab8a176d1fcab5615cdf29bc50b828ebdb378b162565e2852150ed1cbc58b1285575db8a15651e0085a643d321e671c3b82d6c107a087b0e7eb67142a69edc58b12b971416b61e671294852147aedd5c58b1285215a389e5c5843d85a9c58fa25296ce2aa5144a2dd9c5860085574162a1715041e87e042cd216e9054c7471629e209937962902ad5d8a386943b4825ec3eda0b5b6b9cabd135d8b0c010a788264c2c4e1e27049382d6c3eb614db04bd8751c2ace16990f4c8f00413521f6d0fc087554c55df2c5eea2b43142c4e092705ad8536c2fb6087b04bd8761c2d4e15670b4c87a6470eec9450600853c42e2a1f810b349006d318a15c30fba8f00410121510cc62c53c41326fd390fb694264cf8e0ab304e1743175e8a0b5b043d825ec3b0e16990f4c958ac70ee16690b8abcce35e8b0c010a7885574132615477da282c542e2a083d0fc0bcd148035fb458a788557413261d7505ba8720c107ad34579a2f56143edaae44e9a2c30042aba16990f4ca0a1439fa14fd0f60baea3ba8b155d05238591c3c8e0b5b0fad8536c2c4e157b05c387a9c38f616990f4c958ac70ee1669041e85c55528b81450a9a725162a6a2937799c7c5163d32eb395722820f3228ba1450b12785163c6e) (ReplayFast.packedGroup 4 0x95d10a6b85f5d4aaa0ad543ca69556144a86950bd9ada5592aa08ad0fd687f5db9120a36e4aae1a54396aa1110e6b828942c4a86950bd985f5c290a1fd74418b722494fa09d7051b91c0ded521ed712e6820c4b876f6d8f32ac575d4cab16250bd8829b52f2a0a390eb282d942f4a1c650f3287ce42e721d39049b8235c2c6e16e7059b82f5c2eae37e504d08a5a43ab6175b0e6d82d6c3eb60adb0ec38781c17f684550e46a215308ab0a25434a872947f2240334ae88542c2ae64682c42ac28950d2a09130bd9b0154a7d6a055f51485f3b80ab0a25434a878159f2a1d150f1a969ad8f2a8790e7cac28950d2a09130bd9b4a24106d97958b738235c2eae8794e3cac20c4da8d8795849b82f5c2c6e0b3755ca8775daf49ab958e46a9655ab2ad3950bd8ada53a72b0a25434a87814144a8695048985ecddb2a1dd76ad8ae613db2b0a256d8aa1a542f661def22a9b9613ab2b0a25434a85ecd4329a5958512a1a542f6615c90be4872942d4a3f910f058542c14e615730ec585a6c3bd6c19550caf6564106dc1958512a1a542f66b6956a189f6ad4aa2ae6904d0877bd1d0a1daedb4ac28950d2a09130bd9ab594106dc6959bd7ac1930d2b16e7754a8b15b752b0ad56d50821754129ea95d78a82b543e6e16250a39878dc29ae0a255a908772417921ca50b52854dc2e6e1dd70bab8575c126e17d70b12b2254150a0b37046b82f5c3eae16374ff28fe44395a2fcd0a85855cdb2d1c8959a4ba5745b62a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14d70fab85cdc2a6e0a250b12a1a54122617b30bebba35539aa96d50f3287ce540a996d58512b6c550d2a09130bd985f5d95aad4d558348737dccaa095ee56ac2895b62a8695048985ecc2fae0ad50ad6b06142f9ea8b94c428743513099cd58512a1a542f660c196a6a856b5830a0836ea6ac28950d2a09130bd9ae3554372ba8504af6e357b62a17d7732a830dbd1ab17d70e5aac35415aae655738a6c3562c4a8f55051c87ce439ae0a25434a878143fae0a25434a85ecc2b5ad685432263d56144a8695048985ecc3fae15ad634a69d56144a15c90be4872942d4a3f910f058542c16160a730ab987dcc15161d8b0e95825cc3bd6145b0fabb9c542a6e17377aaaaea5429ae17d7532a87f5beaab) (ReplayFast.packedGroup 1 0x11ae0bd70aeb8b15c3c6e0937059b858dc3baec9d50f7385d5c2dcea754e4eac5d5c2dce2c570f1b87b9c3bae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| pos 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| pos 116)) (b8 : f 8 = false) (b48 : f 48 = true) (b72 : f 72 = false) (b76 : f 76 = true) (b103 : f 103 = true) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 97, 144, 153, 207, 232] := by
    by_contra hno
    have : (pos 8 ||| neg 48 ||| pos 72 ||| neg 76 ||| neg 103 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 97 ||| 2 ^ 144 ||| 2 ^ 153 ||| 2 ^ 207 ||| 2 ^ 232).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h97, h144, h153, h207, h232]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b48 b72 b76 b103 b116


namespace Packed32Bank.L2Data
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
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b48


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof)
