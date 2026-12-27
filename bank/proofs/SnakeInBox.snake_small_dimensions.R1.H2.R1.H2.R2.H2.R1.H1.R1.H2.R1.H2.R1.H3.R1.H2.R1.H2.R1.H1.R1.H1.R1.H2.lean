import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(47,true,true),(38,true,false),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(47,true,false),(38,true,false),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  (∀ z ∈ ([(31,true,true),(47,true,true),(38,true,false),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(47,true,true),(38,true,false),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,true),(31,true,true),(47,true,true),(38,true,false),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,false,false),(31,true,true),(47,true,true),(38,true,false),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,true),(31,false,true),(31,true,true),(47,true,true),(38,true,false),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,false),(31,false,true),(31,true,true),(47,true,true),(38,true,false),(37,true,true),(7,true,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R2.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 738238467) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 1275158531) (leaf 2348900355))) (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9329221763) (.fork (leaf 9329238147) (leaf 9866109059))) (.fork (leaf 9866141827) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 37934560485379)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 13745036271623))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110512261111941) (leaf 118480929112868742923075716)) (.fork (leaf 118482109704489460334379140) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 119691183188128672001376388) (leaf 1171471)) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 1187857) (leaf 82208726765350394861289480)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697059465)))) (.fork (.fork (leaf 114909770817673) (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467912))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 83418980840616371454885892)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 118207768879239) (leaf 118208171532423))) (.fork (.fork (leaf 118209782210711) (leaf 122713866609000723063652486)) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 121506840682651)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 122606352326811) (leaf 105014032031895)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910161) (leaf 106113677893777))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 1351717))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414891845003001860))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 1384489))) (.fork (.fork (leaf 31338833174565) (leaf 22542605918217)) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 130304812884133) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 34637770743847) (.fork (leaf 34637770743823) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 105015105904783)) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (leaf 35737416622097) (.fork (leaf 35737416605737) (leaf 35737416605713)))) (.fork (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 132504104607919))) (.fork (.fork (leaf 106114751766697) (leaf 132504104607917)) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 29140480991253) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 99517816152213)) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 135801968418983) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 136902151184567) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 8657575993))) (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575609)))))) (.fork (.fork (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 1630279) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726))))) (.fork (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 99135164195684672269221896))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)))) (.fork (.fork (leaf 114912455598217) (.fork (leaf 137826103698209809360273604) (leaf 137826103698205960868233352))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233317385788735498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928820162629) (.fork (leaf 51132458639373) (leaf 100344827939109294114947140))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 1712209) (leaf 53331750395977))) (.fork (.fork (leaf 53331750395921) (leaf 53331750363153)) (.fork (leaf 132505178579145) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 140243660158007591654981776) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510599237829) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 53332287332377))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 136903762026649)) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 139103053717709)) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153))) (.fork (.fork (leaf 70925010313297) (leaf 106389051217826615441096736)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (leaf 6913024035))))) (.fork (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 16309313731))) (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (leaf 59930430972003)))))) (.fork (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134706081079523))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (leaf 61029808365639)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 135805190037703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))) (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807751488355205487820840)) (.fork (leaf 108807456308923179341512744) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 149311710744885116767158446)) (.fork (leaf 141303419363537) (leaf 132507057660081)))) (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))) (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (leaf 67627817787491))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664330421) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511255) (.fork (leaf 66528440279127) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 135805189939383) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (leaf 122))))))) (.fork (.fork (.fork (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 17114833147) (leaf 16980599003)) (.fork (leaf 16980598971) (leaf 17114816731))))) (.fork (.fork (.fork (leaf 17114816699) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824383)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023611969) (leaf 70926889394241))) (.fork (.fork (leaf 70926620958785) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (leaf 4210951)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (.fork (leaf 4276533) (leaf 4358453)) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4227393) (leaf 4260161))) (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (leaf 4227397))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4309323))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4227425) (leaf 4260193)))))) (.fork (.fork (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4260201))) (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4227449))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4407683) (leaf 4432411))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4505993))) (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4489617) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4440469) (.fork (leaf 4407703) (leaf 4424089))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4489627)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4522401) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (leaf 4456879))))) (.fork (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4522423) (.fork (leaf 4407743) (leaf 4424129))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4407751) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4440541))) (.fork (.fork (leaf 4407775) (leaf 4407779)) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407783)))) (.fork (.fork (leaf 4506087) (.fork (leaf 4424173) (leaf 4440557))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424177) (leaf 4456945)))))) (.fork (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4407807) (leaf 1204235)) (.fork (leaf 1138707) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1138795) (leaf 1925259))) (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1138803) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1204291) (leaf 13422362643)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (.fork (leaf 14362001427) (leaf 745491)) (.fork (leaf 1794067) (leaf 1204315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1204339) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 876579)))) (.fork (.fork (leaf 1335403) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 942115) (leaf 1335411)) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576))) (.fork (.fork (leaf 117659019165736) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 11275165736))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 116559775957036) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 98967723868206) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 11677687854) (leaf 11677818926)))))) (.fork (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080472116) (leaf 15772057652))))) (.fork (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (.fork (leaf 136351522422836) (leaf 12214296630)) (.fork (leaf 12550848566) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 12214558774) (leaf 12214689846))) (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (leaf 16308944950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (.fork (leaf 14228611156) (leaf 14362828886)) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371))) (.fork (.fork (leaf 13422362691) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14227767363)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 876611)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 113263120072776) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (.fork (leaf 13422649416) (leaf 131954818023496)) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 116562057658446) (leaf 117661569302606))) (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 13825302606) (leaf 15772270670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14227824724)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332))) (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14362042454) (leaf 14362173526))))) (.fork (.fork (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 876635) (.fork (leaf 1794155) (leaf 16107044955)))) (.fork (.fork (leaf 942171) (.fork (leaf 1794163) (leaf 16643981403))) (.fork (.fork (leaf 16644792440) (leaf 16107044971)) (.fork (leaf 16108052592) (leaf 1990763)))))) (.fork (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16309420144))) (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 113)))) (.fork (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851))) (.fork (.fork (leaf 4496580611) (leaf 9060786307)) (.fork (leaf 9866092675) (leaf 13087318147))))) (.fork (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087367299))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 11545476112387) (leaf 77524764762243)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 39033266823171)) (.fork (leaf 83022725570691) (leaf 91818818592899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 117877573070759544562450567))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 92919001325703)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92919001325701) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 118482109776547054372307076))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 42333143932933) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452)) (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044)))))) (.fork (.fork (.fork (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))) (.fork (leaf 120295719893927177464438922) (.fork (leaf 9346855575561) (leaf 45631544647683)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371656237074) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 30238650327047) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 87421443301511))) (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 119307280507029))) (.fork (leaf 88520954929289) (.fork (leaf 119307280507017) (leaf 88520954912905)))) (.fork (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 123317222723171364021371016))) (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 6107127827) (.fork (leaf 6107389979) (leaf 14698127515))) (.fork (leaf 10403078283) (.fork (leaf 86322065875085) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 87421577519247) (leaf 122606218076311))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 106113677861009))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88255274414894044227608610)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)) (.fork (leaf 126945623585573977877397636) (leaf 56628003266567))))) (.fork (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127548389367904913555996806) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (.fork (leaf 57727112224777) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128759233702949702855835786)) (.fork (leaf 130303739125925) (leaf 130304812884139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303739125901) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 1433647) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131403384971407))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)) (.fork (leaf 106114751783085) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 130572843752768134553338000) (leaf 33538661720085))) (.fork (leaf 64325524299813) (.fork (leaf 64324987297813) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 131779851142528144019587220) (leaf 1499191))) (.fork (.fork (leaf 65425170161715) (leaf 65424633258023)) (.fork (leaf 135802505322675) (leaf 135801968418967)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (.fork (leaf 106115288719513) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 106115288604825) (leaf 138001260044443)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (.fork (leaf 4362592305) (leaf 4362575921)) (.fork (leaf 4362575905) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 4362477601) (.fork (leaf 17248559295) (leaf 12953559201))) (.fork (.fork (leaf 17248559293) (leaf 17248559265)) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 125907840344261) (leaf 117111747289221))) (.fork (.fork (leaf 125908377182341) (leaf 136617030286623793684693124)) (.fork (leaf 98531217821735768226848834) (leaf 98530627489893313900199942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 110514274869385)))) (.fork (.fork (leaf 114912455614601) (.fork (leaf 128106595147913) (leaf 128106595131529))) (.fork (.fork (leaf 128107132035209) (leaf 137825513366366805143617672)) (.fork (leaf 138430640403999518663131274) (leaf 59928551661581))))) (.fork (.fork (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))) (.fork (leaf 130306960662733) (.fork (leaf 130306155323533) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 132505178546321) (leaf 140848787191137255437123730))) (.fork (.fork (leaf 64327135158341) (leaf 64327135158293)) (.fork (leaf 64327403610133) (leaf 102762974708232082422267924)))))) (.fork (.fork (.fork (.fork (leaf 121510330785989) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134704470319253)))) (.fork (.fork (leaf 134705007206597) (.fork (leaf 134704470204565) (leaf 141453323896928613806145684))) (.fork (.fork (leaf 52232641470535) (leaf 65427317907527)) (.fork (leaf 103367511432038939215052822) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759))) (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (.fork (leaf 66526963769429) (leaf 66526963769417)) (.fork (leaf 103972048106303450790821912) (leaf 119311441764505))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441666201) (.fork (leaf 119311307448473) (leaf 136903761928345))) (.fork (leaf 142662397308512430458568904) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 121510330736797))) (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601379020)) (.fork (leaf 70925010329693) (leaf 70925010280529))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 128108474425509) (leaf 125909316706469))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 127008828350631) (leaf 66527500509225)))))) (.fork (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 128108608430249))) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 68726792429613) (leaf 132507057627309))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 141303419363565) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (.fork (leaf 141303419314385) (leaf 132506789224625)) (.fork (leaf 149915694034844014924660912) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (.fork (leaf 151125025714356761367576756) (leaf 69827109511223)) (.fork (leaf 66528440279095) (leaf 66528440148023))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213249465437307715638) (leaf 140204310323383))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 66528440393833) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 66528440295481) (leaf 66528306077753))) (.fork (.fork (leaf 136905775554793) (leaf 152333840858011647692439736)) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8255332459))) (.fork (leaf 17114816755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 68727732019261))) (.fork (.fork (leaf 141304224768245) (leaf 141304224768221)) (.fork (leaf 139105067049149) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 2105473))) (.fork (.fork (leaf 4227337) (leaf 4276501)) (.fork (leaf 4276503) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4260127) (.fork (leaf 4276517) (leaf 4260135))) (.fork (.fork (leaf 4358441) (leaf 4276535)) (.fork (leaf 4243773) (leaf 4292925)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4292939) (leaf 4276569))) (.fork (.fork (leaf 4260199) (leaf 4211055)) (.fork (leaf 4260207) (leaf 4211063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 4227453) (leaf 4211071))) (.fork (leaf 4505987) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4456839))) (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4489613) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (.fork (leaf 4456855) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4440475)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4489629) (leaf 4407711))) (.fork (.fork (leaf 4456863) (leaf 4506021)) (.fork (leaf 4456871) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (.fork (leaf 4489647) (leaf 4489649))) (.fork (leaf 4424117) (.fork (leaf 4555189) (leaf 4555191)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4456895))) (.fork (.fork (leaf 4456897) (leaf 4440517)) (.fork (leaf 4456903) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (leaf 4522453)))) (.fork (.fork (leaf 4538837) (.fork (leaf 4456919) (leaf 4538839))) (.fork (.fork (leaf 4424153) (leaf 4522457)) (.fork (leaf 4424157) (leaf 4456927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456935) (.fork (leaf 4424181) (leaf 4456959))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 1335435)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 1597451) (leaf 1597579)) (.fork (leaf 13422911560) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 1335443) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1597587) (leaf 13422977096))) (.fork (.fork (leaf 14227767315) (leaf 14362501206)) (.fork (leaf 1925139) (leaf 16107044883)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (.fork (leaf 117657945423896) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 10201423896)))) (.fork (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 12214255651) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (.fork (leaf 14228414548) (leaf 1794211))) (.fork (leaf 1925155) (.fork (leaf 1990691) (leaf 13087604776)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 117659287601196))) (.fork (.fork (leaf 15771992108) (leaf 16308863020)) (.fork (leaf 136350985551916) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 109962840309806) (.fork (leaf 14698266670) (leaf 15772008494))) (.fork (leaf 136351119769646) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 1597627) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (.fork (leaf 1990843) (leaf 16644530296))) (.fork (leaf 13423370312) (.fork (leaf 14228676692) (leaf 1794243)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16643981379))) (.fork (.fork (leaf 16644595832) (leaf 15772221512)) (.fork (leaf 14698578004) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 14698594390) (.fork (leaf 131955757547606) (leaf 136353804124246))) (.fork (.fork (leaf 1925211) (leaf 1925339)) (.fork (leaf 16107921520) (leaf 1990747)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (.fork (leaf 16644989048) (leaf 192)) (.fork (leaf 64) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), extraU0⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3968196a04b50c5a045ac01683e6a0f350b9a039ae1b340b35019a874d034d605341935049a009af0f1a071a858d40c68346b051a011a870d41868086b860d020d4006a1fd40fd585f501f5437a817abe03d41dd506ea85750175619d409d500ea87b503b570b6a036a86b5415a805ab0e6a066a8135063578235003543eaa0f54175581d506d5416a806ab8755035540aaa195409558055079541ca82cabf032a0d2a8295404a838ab062a022a8615410a800ab87e503e542f2a07941b9582e500e543b281b2bc2b280b2a199504ca00cac3d281d2a1695034a0d4ae0a9402950e4a83250125618940895004a0f8af83c505c540e2a1b140b1580c5074541a2a05141915c1228022a1e15070a0b0ac0c28342a0a140215e1c140c15020a86050205600141fe507f20bf2e07e41be505f280f9077960de415e502f20cf2fe09e401e50f7283b905b9606e41ae5057280b907397067202728639411c801cb0fb207b285d901d9786d902d9406ca1d640d6581590659412ca01641e65c1cc82cca06650d320532c04c838ca0c640465f0c320432801943f481f4b0bd203d286e941748074b8769036942b4a05a419a58269006943d481d4bc2d480d4a1aa505520152c3948194a04a418a5c1148014a1f2507920b92c0e48364a0b240325f8749034940a4a192409258049078941c4a16240625c3448144a02250e120612c0848304a08240025e1fc40fc50be281f106f160bc403c50ee206e2e15c405c50ce28271007161ec40ec50b620362f86b102b14058a1cc40cc5813106314118a00c41f45c1e882e8a07450da205a2c06883a8a0d440545e1944094500a2879103916164406450d220522e02441c450622811106116084400450fc207c2ff0bc203c286e141708070b0ec206c2816143308130b806107a141d0a1684068586a102a140508390bc1908090a188504420042c3e081e0a170503820d82e0b0403050e828341014161904090500820f02f8381058140c0a1a040a05808107014180a04041805c1008000a1ff907fc0bfcc0ff037f20bf803f9e1df80df90afc817e067e609f801f90f7c077ce16f806f90d7c82be00be61cf80cf9027c0c7cfc11f001f21f7907bc0bbcc0ef036f20b7901bc0ebce0d7805790cbc825e005e61e780e790b3c033cf0d3c053c809e438f018f3023c0c3c821e400f03f7383ee05ee40f721bb80bb980ee076e41b702b73e05b819b904dc806e07ae60eb816b9035c86ae02ae7015c0e5c832e409703173045c005c87ce03ce785ce01ce436720b380339874e034e40a703273824e004e43c720e381639818e068e414700473f870e030e4087218380839800e07f641fb217d807d9c37b017b203d90eec06ecc2bb00bb219d809d9e01d81ed9076c85b601b661ad80ad9016c873603367026c0c6c8236401b03eb307ac0bac81d606d67c16b006b21d5906ac02acc32b012b201590f2c072ce165806590d2c8296009661c580c59022c0c2cf042c002c87e641f302f3303cc0dcc82e600e670ecc06cc856640b30333304cc00cc87a603a67e169806990d4c82a600a661c980c99024c862602267004c0f8c83c642e300e330d8c058c80c6074678346014643232091801198786038642c300c3386860286404321c180c1981060606410300033e1fe80fe90bf481fa06fa60be803e90ef4837a057a702f40cf4827a403d03dd307740b7481ba06ba782ba00ba439d20ce804e9863a023a401d03ed383da05da40ed21b680b6980da075a41ad00ad3fe1968096900b4879a039a6166806690d34829a009a70e340634811a430d010d300340fd483ea05ea781ea06ea4175203a81da9836a056a40b5219a809a9c03503d520ea90b540354c3550155202a81ca9f06540254862a4115001530f94079485ca40e50365382ca00ca43a520d280529864a024a402503c53c1c502c5206290d140514c045038520c280429c3050105200290fe407e4c2f900f921bc80bc9f80f2077241b9215c805c986720272403921ec80ec9c2d900d921ac905640164c3990199204c818c9e08c800c90fa483d205d2607481b4905a480d20752706a402a486524129002930f240724859201927c3490149202490e240624c08903092084900240fc4e0f88178903c486e202e2603881d8906c402c4f0cc404c4806243d101d130b44034486a202a2701440e4483224091031130444004487c203c27f0b84038486c24161006130e84068481424321012138042078241c121608060986820282404103813c18100812180904040004c3fe01fe217f103f80df8e0bf003f10ef8837c057c605f019f104f800f8f87bc03bc42de206f01af182bc00bc439e20cf004f1c31e011e200f10fb807b8c2ee00ee21b700b71e03701d7106b8815c065c6097001710f380738e167006710d38829c009c61c700c7102380c38fc10e000e21fb107d80bd8c0f6037620bb101d80ed8e0db015b102d8866c026c601b01eb107580b58f03580d5882ac40560396306580258862c022c700580f9883cc42e600e630d98059880cc074c7c1a600a62193104980098c3c601c62163103180d18e0a3002310e18830c010c61830083100180fe8f07e80be881f4437a017a301e80ee883740574702e80ce88274403a03da307680b6881b406b47f82b400b4439a20cd004d186340234401a21f500f51c2ea00ea21b5105a801a8c3aa01aa205501951e095001510f2883940594606501a510528809407147062802288614410a000a30fc807c885e401e47c3720172203910ec806c8c2b200b22199104c800c8e1e900e910b4881a406a460a9002910e480648f02480c488224401203e2307880b8881c406c4705880188874441a200a230c880488804407847e0e101611030886840284602101c1106088104060470408000887f841fc02fc303f00df082f800f878778037842bc205e019e18278007843dc01dc385b801b8435c20ae002e187380338409c031c3e08e000e10fb083d805d8607601b6105b080d80758706b002b08658412c002c30f30073085980198786980298404c21c600c6181180618410c000c387e803e842f4207a01ba182e800e843b401b43f856801684334209a001a187a803a842d4206a01aa1c154005421ca106500250c3140114200a01f21e0f201721039086c802c8603201d21069081480648704900090878841c402c4303100d10828800887c3840184204210c100410c00403f820fc10be003e0e1bc00bc101e087700370615c005c10ce004e0f00e00f6083b042d800d830d60056080b0073070660026086304118001830fa007a085d001d07e1b400b4101a08750035060540194104a080500790707200b20819043480148301200e2083100110786100210400821f800f8185e001e043700170380e0076041b02058019818260006043d001d03e168006810d4082a000a061c800c81024086200220700400f8083c042e000e030d80058080c0074078340014043202090001018780038042c000c0386800280404021c000c0181000600410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d106a8882a27d530c07070382d6c15b60c270fe38da8265530801044582a2c14e60b7306f9835cc17a230a985d0882a61cc20e809f94cb5043f8d2f29860085f843dc21f809d94c37cc2fe60a7305b98222c16162bd09a94ca28418012529864482e4c195209ed058482d4c5c533ce104854d8a610020c8906f585fac3fd60a7305b987dcc18e6088b058587fcc161217090654825243d620bc913984ef262e7e093f1ae44cf26113a290914044f726184e0cc71c204d72619ce0cd718e44e7263e0e0c871cc84c72619120b930bc988fc44be232490636829b4107e0b6d14288252412660d33044582c3c14e60df304cd8e924129e364905dd85eec16b61f5b061382c9c2da61fe50521838cc2e461f630b8982c942e5d364997888a5c41c713a4986c882fe42fa13249864485c741bd60beb0bf587fac14e6097305b987dcc111617ab0f758306c3f360c6b064d8256c1b361ff304a4892242d9a318894c4c25d415b931898f8e87ffc5912099f0406826442fa2170d068682fe4791317dd05c14b22617261f9306f649226187e1f1d05c985bb418ee099f040682d4c132216e50b8685f444c1209d3042a835742dc617129c84c26442fa1290985038241c19b61edb0663831ec49212609874187c8c2fa52a099d788331a6413081305a182aca781316e50be94b02610021f1d061a87e3270132451061f4a026115a1ff50600822b46fe12ff18ffa8dfc665220db50fc04efc614e6090a95f8c33c41d0133f1866d8281a47e30c890654827b41d5239f092f8c3814161d39f1967885c742fd61feb05b987dcc16161ff311784ebc619b61fba9578c2f0c76820dc29178c2f4410aa0b089678c2e4c1ada0b530fcd8396c14e60cf306f98242c13160bd1042a8af4256e30b690628838c246e31eb50ffa4f5c615ba2d71864c87e026ae30b930b5987acc16a529718600822742e320b191738c2b743eb21f809338c30045e220e3905ac87c643f013c718600820441bc21f809238c2a242f261fed0732825942e9208c90bb4837524f631ead14a84eec6100217d105e88390410420e8096d8c30042f860d17071b827dc193e1f5f0bbf87bfc2ffe0d8f04df8369410220de10f568a5443f0134b186f98242c59a138b18f8e87ffc1b56171b057a833d41bba1efc9398c3a04766308210f684acc63d560bab053987dcc1116170b15e8494c617d20e849c98c30043f020c111098c356c16b609da9718c5c942ff22cd09318c5c942ff22bd110a8888c65d420b0a9e18c7aac1b560bab053982dcc3ee6088b0bf985fac2e16171d15e88215442a12bd1864485c24161217c916e8c32a4129135d184a485db416a539d185c985acc3d660c55052a82d4c6da31f9b072d829cc19e60df304858262c59a3170905848934619120bd10be887ca4179209489fa8c5ff41bfa0adc9ba8c2d441d2209489da8c7aac1b563351853982dcc11162d518bf985fac4aa3171d1ca8c8544163929518b6d8d6046ca12151864482f4478a217d09b28c356c11b60b5b066d8371c1c4e36a09e28c3aa43f9209489a28c371c132524518f7685bb450a30c8905c982db41ada2f9184a482d4c13160cf3072d4ae461ada0b5299c8c3004113a2f11075087d647d420bf49cc8c5e4c3fda272098c8c22741c0a2f11071c8370c19323f109d48c374c55230d3305a94ca46113a17f50ffa82dd47d41349186708243a49230bc306e18bc441c720d3d1f88c31f415b92f118702828e26e2317f50ffa8370c1786087d049e82b727a231f47066382d6c19b60e87061385f1c4641211186ad8236c2db60b5b066d87b6c1b8e0e270bc388c8278230d5b046d85b6c16b60cdb0f6d8c0461b8e0e270bc38c3825fc30c8905c987aac1b560a7305b98222c3f3617eb177085c74163a29e184b6839b443c3094904f682d4a5dc30c890634829a412913ae1853685c74121a20c105f54f38614e61f9a9670c5dac12e60bea9270c3a541ba938e184b985daa51c30b730bf54c386113a35a10bc94fd8618020a8906138389c124e0b5b066d87b6c1c7608db0b9d881824ac30c0105448371c104e0b5b0f6d8356c1a76093b10304e98618020a8907438361c2f0e0b5b066d87b6c1c760b3b0b6d881863e1208890fc0827c4664127a185ad8309a77431edb06f88d5026743089d06c98264c12c633c09ad0c364c132609e305f18c6862da60c63056e4fa86136a0adc9750c2dcc2fe536a1844e85e4c1b26099305318258c794332c10b694b2862f260a63061982b3271433d210bc94a28613c21fe10fc048286113a0d9304c98258c638127218fa68333410660cec9990c31c41391232191e085e4a7a431f47066382d6c19b60c270be38c4861b26099305318af025c43179307438361c16b60cdb0fa38371c1c4e1ec306c98264c14c62dc09410c5e4c3e8e0cc705ad8336c1d0e0c270be388702578309e30b694cf0617c60adc91e0c264c6b822dc18f9985b4a6b83089d06c98264c18c631c18fde82b7243830d931b608bb063fa616d29b60c22741b260993071e8cb063dc60adc9160c2e4c19d61f9b06e6893062dda0b529c60c25f415b928c1842182b726183099104a44830612e60c6a9fa0c29cc1be52f4184b982fca6e831f6b05b9829aa7683089d0bc987e0c188637809ea0c7bb412912d41856d8381a6a83093b0f8449506113a17930ba187d0c15ba17830b694b9062eca0be905dc49906113a0bc306e18210c44831743056e4f1063df23b809620c22743ffa0bfd056e4e106113a179305e18370c10860a431bc0c2b744f030b430b694ee06102a0d99073c4ce061802089d058c85c64700135818f6d85e1a4b030e8104a4835cc63030b730545486061512179305dd85eec3f760b5b0fad8336c1a760b7b0613825ec3fb617fb12808f4041baa0895064a827242da608510521830c43ef21fb89e80c5e4c17661fb30b6949406151217930bf287f9412aa09c90b69833443e860af89d00c3004113a0e39051c82c642e32095906ac8e00615ba1f810bc387b6c2db5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010f8e85f54106a0a4f06c883432446b080105d08376418420bd0921ac7d0c2da538358bc98364c13260c6315e04ff56167208f897eacf3543e3937d58476827224fab0df305f9829cc12e60d4b046588b525bab1f1d0fff87d8417a217f305b98392c2e36083906ec87af42df93ad586c88fb6255ab0b2d055f4cb56165a0b9e916ac34e42d713cd5841c87af41bb134d5862d8d5c249ab0da5071c88c8461ab37b9043d4835618021721045082be26eab0b5b074349d5618aa36d11ab84ad563f020d7506fa48d56163a0909120c85faa6aab0801063987e6c1d023571054885c7470d217d09b2ac9e841b8d265584c8830a274ab17d105e882a4466092255874082524176217710704491566f2a16d29c2ac29cc3f363570982ac7fcc76521f730ff582c726f2b0a630521838ca772b0da9068a82d4a672b17f905fc85fda7b2b08010f8e837cc17e60a7304b98306c18d60d5d041a834326d2b0a8905d487ea41ba92a95947085c72652b3f41056548a56113a179304b18298c6f01249585448fc54159a09290514837527e2b0a890714834a41ba9271585d183a12762b179306c98264c41420a630f998361c2da63915866d8389a522b0bf904fc87e3a422b0ad115f28b856782a361586e387f1c16b60adb06ad83a1c5cc93c15844e85e4c132620a10f9987ef41d0e098705ad87d6c177617471d008230a57cb31e5074382d6c3d760bbb06e3838e41b260b6310324c796113a1fed105085f1c3f8e0cdb056d82c1c198e087b0703838e45e223391063e82b741a7a31249072c30ac14e60bca97b2c7fac2e393765864482e4c1ae60b7305458316c12920b530fb28285458c939658544825c41a9209290514893825ccb087b1b244d9961c860d3d071c4e9963fe62e250fb987acc2e560e549632c31cc1ae60a7305b9824ac18b63bc49032c258c1d313fa5869e83a625f4b1fed05e187cf4136a0b8c95d2c258c10860d93176287b0a5b4b33f106634d696147a0b0c92d2c34141d0939a587408a69614e60c7298d2c5fcc16e60e4a9f52c7e6c67520a730548837cc660a0bd09952c309c1c4e0b5b066d8371c1b0e3cf89c52c22741b2609931b508258c184e0add05ad839f417762f109992c7c741cd60c1b0bc6835743f6a22c09c92c2d4c79c20dea9892c2e341785212586cc8205448492e2585c9837cc3fe60a730fb987e6c2e56357105a9828541ca924258bb282fa41bb2302586258392c14e60b730fcd82cac778b3571072a4af163ffe2dc504c78200c1a1d2dc58fff8300c1c060dde9ce2c2d642eb23d7098e2c336c1b0d21c58f5b87f8c1aed2ec590a285f1a6d8b16e10fc049b1616c60d929d62c28141c0a17f69962c32241c2a0d95140c82522698b084107404931610021fa106b083a02618b0c130f8a8f9127e8b1f610584888c417a127458bc983a1c1b0e2e2105ad8336c1b8e0e2704c98364c13c62ec098a2c33f469712145866d8331a7c8b3209051685f141aea0cd89d22c5cfc11ae099f067388112788b0a8906648eba2688b089d05ae85e4c2ea6178317dc481161802089d1b0287e0410820db505fa85ed412ea0add0b6e820043e3a17250fb08cc1456b232a905e8837cc2fe60a7305b9831cc2de60acb0f758306c1c960e8106ae82e6416421fd905b8832f46af20ded048a82de2660b0801064482d441aa20e810639835cc14e60b7306f982a2c618217d09b02c20041912089d05e0835d417ea0a3504da82b74117a17250fb08efe417a217d105a882a44132225809dfcc20043e3a0df305f985fcc14e6097305b9831cc2f560c1b06358392c1d02080d06ae82a4414320b0d0f6e820e279f3089d04c9895e41b2524f9946087b0a71f320a106e14a3e63fda09b504b18364c1b8e0bc705ad87d6c2e0e1f0706438213419da174c9abcca5e41911257984b18e5e62fc60adc94bcc25245cf20b6d0b59834725cf30c8904a48a14413220d1d19d48d5c244f31f47066382d6c19b60c270be38da8250f3089d0ffa85fd4136a298897dcc230c3d8537b9856d87f1a4f730bc71ddcc7d6c15f52bb98f8e82e4c1ba20df305f9829cc12e60acb0bd58306c18d6080d068685c342fba0d8306ae82d4c2f320d430b9982de26973177d06ae492e63ec60e329c5cc3854122a2850985cc20041726081d0b86834341b06098305a985ad413da0a011fec4b4e610020c8905c982d441aa231691fec829cc1be6092b1d24839841d020e7306b9825cc16e609eb0545837b4129217330672839527fb30801064482e4c18e6088b0f7583a0412920ded0730833942e663a49072a87fcc3ee6172a9f6cce9242d7236d985f9825cc11953ad9869c836e255b31f1d05c98340c16061f030fa7836441ba20df305f9829cc12e60acb0465835e4132a0db895acc20041bd61feb053987dcc18e61ff306e882f4415220ba107404f96619120b930fd2821941ca93a598ff48357254b317e90b5a4c966104e3ba112b04f166165a083e962cc313440b224598f96822fa70b316d30bb187db41c65205984898d9447d5233a114048371c178e088d056182d6c3eb60d3b061382c9c147e0c89054482e4c2f26173f06f78239c11ae093f06e78253c18ee099f0b92836443ec233a91d248d5c41be60bf30ff9829cc12e61f7304458362c11960e9b04ad85cac503209490b948385413920e55057285d9416a6172f049982d8c2da608ed07194906616e60b0a9c0cc2944165128198bc887c7417260ce505b6839541852091504d882d4c1b0617d305dc830f43f4525e9872585c6c2dfa1fd9041c82e645dd317e907404dba619ca0e9106dc4eba618020a89044e87cc411620ab105a487cb4165a0d37056b8faa452d233a106e382f1c16b61f5b04438e724136a0add05f1825d4185939698496830fa52d3098d11b84c5a610020c8905a88354460d20a7306398222c1d020949073082db474920d1d1c34c7fcc3ee61fea9834c200419120df306f585f441a3a0e6105b689602675308010fcd8316c14e60b7306f9835cc1ba2) (ReplayFast.packedGroup 6 0xa1b0539825cc1be609f3143e4c70e3e3a2343057a8cb0c1aba0a1b04b985aac1ce932c38f8e836f47e860bf30bf9825cc16e60e9b06cd8830e7ffa1f129fa1c5f443da2085504fc87c4c2ea23f6d04cd48d0e1b56263d05b9821542fe617d09ca1c7c7417262e830b7a898f43d5609ab06d582eac10aa0d95071287c94164a0a7304b982dcc3ee61ef304258352c15961f9b074d85fcc17360b531d2482f441a660b33049c85d441a26097904318327414b12e838f8e82df411fa0d5d060d8286c14e609730f5585aac63f92483840087c747eba25030bea87f5419ea1eab06d58ec0e14e60b730bf588c0e2e3a0b1d1681c2db41ada35fc9281c7c7418ee37fd0b8e82c7414da0b6d06b68d7f414e61eab054d8266c47ba0d5d05be85bd415ea0d3506de8e8f47ffb0d1305928218a6ffb08010f8e837ac2fd60a7305b9831cc1b563fdc9afec32241726088b0fcd8878263fb0e75067a487f61d5217509f7ec32242fa20bd104c883aa412912afd8400832247cfa3fbd044b82c0412ee233d06f585fac3fd60a7305b987dcc3de6088b058587fcc114a17090584893443ee209f904a48264442fb17510f684f9f610021f1d0b8087c0411021ee71b5e896f447ba0d5d16ee82df41c6a16f4943ec5f4460fb1ed104fc85d427f7b08010f8e8e2f4150216d71b5e88f744b7a0d5d05be8d6f63f6a0af492dec2e4c18360e1b053982dcc1bd60c5b165e4daf617261eab06d58aaf614e60b730fcd85fac597b171d058e835b4498138bd9fae8b4f4617b08010f8e85f543faa179f067a836ac16e617eb119ec5c7448a20b1c969ec7c74707a0855146e8357416fa263d057a85bd41a6a3a3c931ecc17417253a3d840087c7418ea0dbd074087c4c18e60a7304cd4e0f610021f1d196e8ed447fbb23dd06ae82df44fbb0af50b7a831d41a6a0e8091eec24d411fa16f496eec7c741aba0b7d0fda85b8c15ea1eab06d5829cc16e633250bf5835b42e3932dd8639835cc79bb0a7305b9837cc1bd60a8b12a84a376126a345c986ece9241b22309c9faec322417260c1b070d829cc16e60deb05458316c5abb171d058e82db41ada21e094aec200412161eab06f582c2419ea171d058e8248457a20e750645825cc2d55345d85c9826cc11fa16f5182ec7aac1b560bab053982dcc3ee61f9b0bf582e6c2e3a0b1d0f89835b45521259d8b968237a733b0b730fe54a6763ffe0c4b068d837643fb20c190b7e49a767bea0c009d4ec3004198216c1056648a7619120a89063682db4165209490b9482722613b0df305f9829cc12e60d4b04658eb62763b09b3052a82a7c2ffe09ff13aa4b476113a0c27071382d6c19b61f4706c3889041b852e1d9c8a8f4026c3b0b950fca82954543b3571163287e6c1cb60a7306798242c131623ec940ec2fcc4182170c900ec37ac6fda17ea97f6c2cb42e1d37ed853982dcc18e6088b058588fb610020c890b8482c241b6217b115464a7b669da16b30f5982e543f2a0c551ab887e6c14e60df31176c5f44152209911dc64d3b62e3a0deb12b68ad6414e609511aaa4fdb614e61ef297b6c3a1c1b0e0b5b066d8371c1c4e333491b6c38f415b93d6d9a9482e947821356d954a82c2a4adb0c8906f587fac10360a730fb9833cc11161ff30f9585f4413220949050785c947cb1346d8f968b23248db08010644824442e2209a70be882fcc2fe6097305b9832ac18d60e4b175682c325b5b0c010bc9822842e4220d5067c832544dea0b389756cdf343e3936ad8ff98c1543ee62f649556c20041be6178b062582f4474ea0c21060c8a832515b080106448306c1c36091b053982dcc19e60df30545823cc17a2094904a883a024a5b0ab504604e4b616b60dc69496c5c941a4a080e9096c312c1a362fd50b7e820e24c5b0e210fec4e8b61aba16fd060d829cc1a353c2d8fb2826c41caa0e090542825141a09302d8685825cc2f953fcd8bb287ae25f9b0a910be84df36461a16b493e6c32241be60bf30539825cc11160c6b04a482c343f92090c94e6c200419121f1d044e8e9d412a208210610830641292088b064582a2c14e6097305b98242c18960a2b070d82c241c121fd906ae824b4190a0abd045e830fc198a0add063783a944e89314d84d889952429b0c8905c98265411ca1f6504a4825442e7e0b5304f682dc41b51344d860c8fe341bb20e4506824c1361b4a27b11e384fe363e3a0c1907428277410713b8d84008322417260b53163287e6c1cb60e810539833cc1be6098b14ba82f425d1b0801064482ec413622a8d874082dc41291228d8f8e8a6d410712c8d852b833bc7cb2092b059585cac14e60b730fb9831cc16161ff31586c5c2477620b089186c28f41bba08389686c7b44179208709286c309c4a81390d8fb987fcc7491310d84e485c1414e208449706c5b141889360d840087c7419d2280c9506c7c743fb20dd905ee82462581b08710b844d0362ff20b0e9206c5fe4111d380d8bfc82cda501b08010f8e823a41bb20b3697fac252417a217d11dfac254415220e8099facc7141c4d23f585ad8356a7beb08a10b90823e26beb22410bc987e0c3d861f431c2c487d63eb60b269f7ac249c3db6173a9b7ac7b0c4deb0a430b694ebd6113a1793056e893d410862fa50bb1890d249eb089d06ad8236c2db60b5b066d87b6c3e8e0e270bc38f40449f13375861c82eec16b62d758fbd85bec160a1ec49cbac7ffc167d297584a88252262eb0c3905ad82eea7ceb1fff068d8266c13fa0b129d3ac3224446a095106258252414e6088a9a3ac322418e60d73053982dcc1be60e2b0495837ac15160bd104a483aa415520d1d072a835b43dc925b58f8e87f746b4929b597ea8c2d2636b0d9110dac32242eca0be913ea8e9241ba20ba11a9a839cc58ca09730554827cc2ea138b58be88c694107130b5867e83572416b0d830572836e25e6b1f2d06fb4dcd63e5a1f7e939ac300413820dc105224ccd62f260d9304c98398c578135359854820024a6b08010f8e85ba4156e1f370bb282a125c6b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8905c9826a41a2a3925048e4f76e18860e3296edc7c7417261f13044982a8c11460d5d060d8386c14e60b7306f58316c5522091c916dc7e443ea21f80966dc38d475c134db87468dfaa49b70a6d06c882a3461b7281d106dc2a3474913f5b8536832342e39375b87468cb724eb70d5b0b6d82d6c3db61f470bc38b1041785355b857282d4a4ab7315b04004e56e1116170b11f64c56e10721fd90bf4831641d01365b864487c7417260bad0bd6839fc16fe091d06ae8916e6e260dea9c2dc7c743ffe3a2c982dc32241ce60d7304b982dcc2d960a8b04a482d441c2a0b789ecdc7bac13d60a7304b98242c1ce60c8b11f64866e3e3a3d1b0539831cc11160c1b11f6835742e162feb17ea4b26e69a6089c9a4dc283c111e090f07468c26e76a2236a904dc36c42e113f1b86448222c15960949070a82d441af1331b8b9287c3a4637097306c54f46e3ffe212c968dc5c94114a178e928dc22742f260e230591821124237380d1b064f86e15ba087d06fa4d86e19b60d7a930dc242c2e160a730fb98306c1296228c960dcf1c46c91341b98c08386a48373bf106154e06e18363793070d4c06e2ec20e80900dc5b1c3db6083a97f5c7dcc129537eb9da882bd4486616f495f5c5e4c1ab608db05ad8336c3e8e0e2713c087b0a53d709a11f754c7ae3eda24b890f5c23847dd70e8d1775cae4c46d536eb864485f443da209f910fe4cbae1002170905848390460fa3bb09275c7c7417260d030b8182c3241d71f1d05c98308c3f19376b865689d124ed708010b848acac1c821ed091b5c200419121f1d15598842c19ea16bd15e5828044a563fab06f985fcc3fe60a7305b987dcc15560b0b0ff582c741cea1ecd0f768864c12113fab8400832244b56085505e885f441c82089104a487ca41d52235492d5cb64c14e61ef3055589aac3da22b2b18558d5b24d5708010644839041122170904a482c2c16e617eb058e87bb41ce930ab959582c2c16e617eb13e582c7413f2352a9595c32242e120b090f5887ca41291352b90fe832224a57080106448222c19160a7304b9837cc12160deb04f985aac163a302b042a827e42e120b090720832a442f9302b840085f441c820e750f66824224f9717f30bf58e54257971f1d0fff8f32c1be617f30ff98dab414e60b730fb9822942e4a171b0ff587bf42e3a0b1d054e83a745a053ccb8400832243ffe284b048582c2c2e161f0b053982dcc3ee60cf3044582aac183617eb0f8d85e6c2e3a0b1d05b68fbf44c620949042a87bb41cea0b011a2587bf440e6093f169e4f12e142221310fc04d12e3e3a0a9d074e8b22a509708010f8e8b62c1b3a338b042a8cb7417a20a2107404ce2e10023f931d2982c225b17080118458fe4c161209210740823dc3dee2c8b06f585fac14e60b73044585c6c5c623ef29645c5c74163a233d1681829cc52b9308b840087ffc10aa08a50b928cb7417a217d10f7e8288413220d1b07408d5cc14e608f70f7b88c0a421708010f8e8377411ea27b3071a834d465e60deb05f585fac14e6097305b9831cc11160c0b058585c6c5c623ef307408d7cc10aa0bd10be8826446ae535f38400832242e120b091a89820845a193ef38f8e87ffc11ee1ef7042e8e38c3df932f38400832242e3a0b1d070682db42fa21ed1042a827e41d52094904458322c14e609730485827cc161208210ba84d5ce10020c890f8e87ffc1bd617eb053982dcc11160b0b0b8d825245c6209510f9483a041612085d045287bf250e7171d135982c7240e71f1d05c987f0c1046171293d9c7c741be617f30ff98dab414e60b730fb9822942e4a1feb1c5885c74163a0b9d0bce8b40a4d67096d07368d7f255670af50b7a831dc10020e35069a88ccc486608551fc98934c1d020b0b051082dcc3da217eb070685c724667080106f982fcc2fe61ff31b56829cc12e60b730fb98349418e60c0b058587fac1d02171d049082db410e209089219c200465ba0bd11b6985f4240670e8d19e98bf4e18e60d73053982dcc151634b099e9c20044da60b0b0b8582dcc3ee617f305d582f442fa20af50b7a8db4e14422a529369c5c2416123bb10bf982dcc1b5638d29669c24d42de934d39da982b7249a730d31c69c2bd47ca616f49869c7aac1b560a7305b98222c2fd625929da9c3a1c1b0e0b5b066d87d1c1c4e3d0104e14954e3ef616fb0be287f14194a0b049f29c20042e120b090ba08e94e12420e809529c35041d0132538fe485c7244a71eab06d582eac14e60b730fb98222c2fd6170b12c94fe4e18e60d731bc9c29cc16e60a8b16c94ae4e1b563c3105b985fac16392d938485837ac4b272fe30b8e4e64e15120d6905b48272243271eb104a44fa4e10020c8d13ee4da4e11e20e809349c242c2e113a93853d82dec7fa932938fbd85bec160a09c49649c37e417d22fd49249c312c12960a730fb9831cc7e27088b0b858d44a6e270a73060d49c4e1336179b0539833cc18e6088b0f858d44e2e122e8d05844e44e1bca0a7105224c44e10021f9b062d8396c14e60b7306798242c2f160c4b06b98262c2e120b090fec85f6416822e8d06fc824625fc72bd1058e4df8e13363b0306cd4ef8e17260a6d0b8e837ac2fd60a7305b987e6c1b361f1304498338c11460b529771c300417c236c49371c356c11b616db05ad8336c3db61f47071385e1c708138e38400832243e3a0b93157e85b3440c61f010440824441a221ed106f982fcc2fe61ff30539825cc16e61f73060d87e6c1d360dab06cd87fac47ba171d058e8357414da0d6d05be82d4c1a6620c29031c200419121f1d12418320415020d0106c48ec8c163a0deb0bf587fac14e60b730fb987bcc1a960acb060d836ac1b361ff311ee8e9241aba093905be82bd42f7a0dbd04de87c4c10aa0d9505e8825e42ea13b238f8e82e4c4046171d06f582fac2fd60a7304b982dcc3dd60c1b074d836ac1b3623dd06ae82df415ea16f506de838d43e260d1306f682c943f2608629011c7c7414da0d6d1ca1824d41c1a31c305be835741836) (ReplayFast.packedGroup 6 0xa8306e382d6c1d0e0c271c208213c1b2220db1437cdb641b71306f8f8e83a94134a1faf04978f2bc755e090b068585c2c14e609730fb9830ac183617cb04a58fe34745e0d5d1b57c2af43d7a1f449d57c20042e120b0905d88da4a795f1f1d0639839cc11e60a7304b9833cc18960bcb05158246c7f1a0d5d042c87f64157a1f449e97c26847a6e0da50fb08283a725f093f1fe74a4be3ffe3a2f0b7e8346c3e360a730fb98fc4a745f08010fec820e43f32081907404b0be3e9608cb0539825cc18e6088b06858d44a7f9f080106448d73c1a620b31051b8d5c43f360a730485834226b9f35f704d08873c117d29cf8400836845bed21cf8bc987ab4469e0be70ff382f5c2eee177f0fa98cfdc58ca0dc305e18ad3c5e9e0b5b18c78d4d4191d2f4f86ad83a1c41423f291fb34ad3e1b4a24c5064748d3e10020c891e27838441a220b110f938399c122e33f71ab887e6c10b60a7304b987d2c2d9635169e27c2a242f26248f06b38355c1b6e0c9f04648234c58ca33f719c783694498a0e0e99c7cf63c6a6a0e0e9ec7c370c1786318f05ad8356c1d0e266698c7c3004113a0bbb06038251c1c720a3914b485fd41a7a0c7d07508ce041c85248f860089c3c5b760dc31d8a8925c1b020b811e9b49c3e3e3a0b93075283694134a2c0f04ae87f0c10460a2306c7836bc2ede24c50639839cc14e6097305e5828ac1d0a1ed90fa24b03e10021f1d1ab88b1943f360a7305e582a6c7bee08e90b74836744e2a0ab699fbc7d1c47ea22169efbc9314161d2df7853083a026bef0c0105448e9dc3e620ab1066482b243e4e0a97071b82d241a6e3571163287ab43f360e5b0539833cc1216098b1bbb826946a261f969bbbc5e4c3fda2dbb06e182f0c762a0dc705e382d6c3eb60e87061387c1c190e2af1114a8233418660cec9d3bc7c741726315704ae87f0c10460a23048b8345c193e177f074e85e742ffe1ead105b8242c1a160b0b0539825cc16e60c730445830ac2f9617f3165b8b6ec1b863b1506e382d6c1d0e0c271c208836c199d2cb78752826942ede0daf04628ba34130920b7961b82c242e123d3706d2826941b1e0daf1eeb898da7a6f27b116dd8370c762a0dc70fe382d6c15b6080707438381c6b8d2637864483a942ede0b0904d885dc412912c3796d88c134161217091eeb8df5c18e60a7305468d2c26faf351306d7826945b760dc3156b82f0a7baf08010fff8222c15160a7305b98312c1a363d1b06b985bf41682262d07404ab5e10020c89054485e4c6a260daf04d289ec4762a0dc705ad83a1c184e26671c20895042e520d4904a48e41c3d62175307408aaec11e2176e98abc2a246ae23025163287e6c10b60c5b052d8396c14e6097305b987dcc19e60df3048587d2c1156086b0b6582bac12d6174b0fd58262c2f1a2b17070885b243d920ea70f8b87ab4592e2dbb06e18ec541b8e0b5b07438309c708220db0bd34b25e134a351306334925e113a0dc70fe382d6c15b6080707438381c2fea287919a34ac5e10020c89140b824441a2216d09a8bc5e4c1b860bc304a182a0c1af22d3b0fd382e9c3e860a4304218b4742da522178fa38331c16b60cdb07438281c7ecd28179f738d79c117d20178400832246a260b090b8485ebc194a08ef047885dc443260e809af3c36946c1a39e798f382a34721131e785468bf3477193ee786448971c2e520e8911138c39c1d0e0b5b0fa38371c1b8608bf0f5682fbc762930e797b3822fa41cf1f7105844fd9e5fe20c0097b3c7ab446ce0dc3133388284725a0d5a91b3c331c5b760cdb0be38264c79f233a10471821bc103e16f10f7685f324ccf0a89044e85e4c1b860bc310508371c178e17c70fe382d6c3eb60cdb056d834ec3ef616fb06fd8201c2e0e0887054382d1c184e0c3b04dd82bec3e0e0d47055d85fec1c0e35c716838f1c45e523529123888a547082254104e48dc9c2ea60cb30721824f4492937278600822742f261fed0b6985fb411860c330bc187ef418fa087d1d4e87e0415321f211c89828b4160a084d05e28f5ea444f1777047f87ab46a8e0dc31563882841b8e1fc705ad82b6c1ab6080707038d71c468e0a1d1dc68acac17a135c793a3822724b8f0c8904a4837247c8e1777047f87ab46a8e0dc31e638ab1e1d0e0b5b06e38a51a798f089d10508371c3f8e0b5b056d8356c100e0e07142888d1c4e8f17f519488a024668f087d0bba48d1e78e20c8f05468a7b26a8f0cc7066d85f1c528f0d9305b18d44c155d3e47854485e4c7cf608bf0f568e41c12ca0d6506db8234c608e0cc7066d85f1c670d304786e182f0c12860a8316c383a1c16b60dc719c3c364c16c6351306974b61e41420dc705e387f1c16b61f5b056d8356c2df60d47043d8381c5a0e28511c438383c58363c7119e488cea710f089d16bd8313c12720843132082b743d9e1fbd063e825e4138a0d9904374b41e113a1eb50fc18f86a720f0a89044e85e4c4f622dbb06e182f0c762a0dc705e385f1c3f8e0b5b0fad8336c15b60d3b0fbd837ec2e0e0887074382d1c184e0c3b04dd82bec3e0e17fb07038272470822541114a85b4c118634450519830cc3f7a0c7d043e8da541bea17f506da8c1346a520a9917bd837544aa617a91dbd4bdee1512171504348edee2e0a0a2d0fc2821347af7396504664b5ee3e3a383b0bc88203417721f0d05ee8a9627cf7179305698f6ec78f608be9d3dc3004113a1f19044c8b9c278f7089d0f568b6ec609a0dc305e182d0c762a0dc70fe382d6c15b60e87070382b74127a1ff49eddcd83453752dbb9410889e47a223b529cddc3544698929bb840083224161217090f5882f241d0208210b684aaee1bc6099306e382f1c2f8e0b5b0fad8336c1b7616fb044383a1c2e4e0d4706638d0ec55e20bc3119dca3e41c853d3b8f568ca925a77080106448244416220db8949dc7c743f360c5b053982dcc18960e1b1c1d87f6410721fa70bcc8e96258771eb115f84d0ee17da17f118624e0ee1ae60e4b070d820e43fd21f1d12ad835724fb7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5cb370c200419120b9304458306c3f365b411ab885c74163a64e104a485db410520b530b9994382c9c30801064482e4c1d1209a91afe82f4ca1c30e55181282caca9420838afb0c20041bd617eb053982dcc18e60c1b0725836acb68216f53530820e43e820e80a1b0c2004c142616121e090a841bd617eb0ff5829cc16e61f730639836ac3fe652c1074058586e8c20800a0b0d0984105d7e61871a94d02bcc30c890639835cc14e60b7306f982a2c2fa2375105e85a98610020e4b06d587f641a420af4a130ce95455b2330505a8834d44f997461ac1083a041ae647a11bad5e1863e3a0deb0bf5829cc16e60c7306d5901867d2616f5049a83572df430c8905c98d5c45ab957a1870d8fd748f430b731a6a5ee86191229e105c95ae8610021f1d0b7a82bd418ea0d210fec82f6418aa0a3d1fae83572ab4308010f8e8222c15160a7305b98312c3d560d73070d83a04b68216f5057a831d41a427ac0ab50d328418e60d73053982dcc1bd60c5b21508dd6c127e3570a150c322417260bad0bd683872994344213c5098282a9431f4105b9836ac2de978a197e682fcc12e60c6b0548834d449d560a1b59090f04b6820c1b070d829cc16e60deb05458316cf643357113e585c72d6430801064482e4cb2420bad0bd6838742fd61feb05b987dcc1b561ff30b7a835042fa15921840087c7494420c551a6d8ed441be617f330a082bd414e60b730f9a87d0418360e4b06ae85ef417b14a2184009f084c2820d410fa08e2d2f84308010be88d36c12820b950fca8c094107144218400980841d015821a7e09ab0414e60c1b0fcd9c702c04365c121e0824fc9f815fc184c882db42e194fc1864496d0418360e1b1456829cc16e60df306f58316c2fa23571192950f0619120b9305d685eb41cfe0e1d122d96d02cb836ac105398306c3f360a3f049f9c70610021f1d1ab88d36c76a217f330a082bd416e60d21063a8392cf5830d5d051e82f62d583080106f987aaca5830bd1051082bd285830805050285b3c109e4cc184009a3041d02724106488232c5e8217d0b460c2e641aa20bd1194a839e2c1832dbb11ff8370ca2822af0b7a0c7c7418961eab041c828f42de9474186a883a02f68331450f8e56d06cc821f1cb5a0c242c3d5638d2b9a0cdabc3e395341853682932c6831f1d0639823cc14e60cf30f558246cf2820d5d057e8b34af2831f7d1ade5650647fe2dbb06e18e104a28336551d8a585063e3a0df30bf9829cc16e60c1b06d585bd4cc830afd0fbe83572f4831f1d0ff4820e43dba1eb8b920c5fa4192216b8b120c22fc155a173f2fc05710619120c7306b9829cc16e6090b054594e02f08308010b8482c242f622bf0b820c346c3e360a730fb98e56aff033c7120c057e0619122c651ab887e6c1cb60a7306798242c13163eff073b825dca7031709058487dc41b620948aec0c324417716d81860082a2473262b710718828c445b609c8acc0c356c11b60b5b066d87d1c1c4e2af0a0c0cbc4474f60e38af40c3004738a089ca740c5b743e7a0de91e8d59a0610020c89390090a0491020d31062485f5c146e3f9ea140c322414920817048b82b9c2e2e357104d287e6c10ce0a730fd889a4a91030c8905c993c0418ca09b7070f87c7c62de0a9ea780d9c041bee0da512df59c063e3a6d01054e82e7413fe16bf075283694134a096f0547984042d5d6d018f8e938041d4a0da504d28e17c48be0e9d0bce826fc1b1e0daf3080c7ec44926170914978a69412154e018bff8b1946ae21f9b072d829cc19e6090b04c58805ae403480105df82a7c2e2e09370bff827fc6ae21f9b072d829cc19e60df306f58262c75fd480190cf89e7c7d3e0ce711ff88bfc12621f27054b8255c3fae0e371eff48ffe5e3e17929effcb1946ae21f9b072d829cc19e6090b04c58fbfe47da083e977fc5f4419220e911dc64ebfe14da0a8d1f7e8387245ff3c7114bf8371c2f8e0b5b066d8309c198e0bc31c2082a0c151a0def1ebf8235c2e7e093f1ce84f5fe10020c890b8882b9c49b60ba694bfc364c1326172304718de7c3e8e0cc71e888a08416b60cdb06138281c61c23fef10f78c6fc5f7e0a6704db88afa5f7f080106448f0fc4b7e22bf048883444102e0917171285b424b7f08f70f7b8c0946c1931bf8400832241a620b310b988215c2f2e08c5107282612457f0c8905c9894fc18e60a7304858ecfc18ca0e1f0f8f8283c125e3caf0fd74ecfe787e0b09057885dc418fe1fbf1bb2822ba4a7f080106008227445be2c9b053e837d42d821f8105e083a0463be2c3f1e1fc25bc70bd2c3f901f836bc2d5e1f2f1ab885ec45f3d203f8f8e82e4c17623aaf04858342c14e609730fcd85f2c130a0b85051182064151e357098efc322417260c650bf7824bc3f5e17b11d578c0b4130922df840083004113a16dd059e837d419421f81042083a045abe0a0f049787ebc3f3208f11d578906c15892d5f9f2f82a3c1b1e080f06078d5c45c523aae9f2fc7c7454be0b9d04b78d17c2d5d2a5f8f8e8e17c48be179d06d78d17e4926292e922fcb89473cd385f871785dbc14de1fb11fcfcd5c45f3f2e290b844de7e453e089c93cfc22741ab616db13ad82d6c3db61f4706e385e1c1b860d93164f8264a433f209f1f4fc5e941cce0e5706db8347c193e2a1d0ff748a7e1b860bc3164fc7ef446d9349f86008bc441c721f19075087e02413f1793148f8bc7e1d0e0d8705ad8336c3e8e0dc707138370c17860d9304c987f4c5b81291f844e8efbc16b60c271e0f85f1c3f8e0cdb056d8331c1c0e37109e0fc364c13262321140f8b6941b85281f844e87fd44bde17f49ff7c22742f260d9314f78264a77df089d06038371c3fea17f506c98264c4bdf0b3d053e82b7253df0d6307318f28243df089d0bc98378c2fc631a09377c7c7417d221251e8d834e43dba3fcc9677c313472ea099f064482e4c725e17a506328299414ce0967052b8255c136e0c1f070f87c7c153e1ead1e978f9bc62df0da518378283a7cdf2dbb06e182f0c762a) (ReplayFast.packedGroup 6 0x330505bc54f2687923529046f50f26cd92594111ff983045b763ea905e18370c41420dc705e382d6c3eb60c270f838321c1a8e2295266487bbc17be09df0fb3917c2cd930a890464827bcb9920b5b07438999c158e0adb0b5d87fec48e15cc9865d82fec48e14cc9860082a24113a17930ff692f441a9239070ba98390c19da093d147c8ea7456a95f49871f97524a162624905e18370cb28223ff104f9c22415063b152f1887bbc13be1f6730f8575263eea0e8d384482004191252490f808220412220d1107338205c122e0e0104c482744b2822dbb05f982e9c1786097305418302c11962e41043885cb4f521524986f79e8c2c4930a890bc9825941aca08c905699a6c2e89317932344836b417ce09d7060f8317c12fe177f0fa98334c191e09693dc482684eb620bc306e19da2411c21edebdc4d0e2481623c710f6f85cb41d1a39d114f550e262e9e0bf905468836c1be61ff3053987dcc11161f9b0ff59be84ad1275b105e18370ced12172d0f6f57a26113a0bbb04a38d992ed13613118c755a2678e25bb10f6f51a26a5e209a105878f1c412d24709064482e4ce1126e090bd287e9414ca594116dd8213c17860bf906c88836c1506286eb844c200419120d3105988395c3eae59410b968365c1212670991188836a8e130801064487c0412220d11058885c441cce0e010fb3965045b760e8d05d382f0c3da20bf9054182fcc12e61f8b0465831ac5a7609b90bb2896d41c316e098f8e82e4cd0127df1062e829741a06170307298347c13be594111ff8b6ec1d1a1f4f05e18370c17f23b1521308371c105e0b5b12865a0263e3a0b930fff8397412ba0c53064f83a742f3a0bdf2ca083a342e5a47f1866782fe441b6309b0bf98315416e620330b8d87bf2fbe345f10b778287c13de0e8d0b96997c673a22eeaa2f8d650447fe2dbb05e18370c15063b1530f8c371c16b60c2712a082a34522a099f397899bc619120b9305d6821b4169e0d91186d5cbc6b76208dea978dcdc4b28223ff16dd8827c17860dc31d8a8371c178e1fc705ad87d6c15b609690613826ec10f60a8d25b882a3c121e0e9705078223c1b1e09a706878ce5411c25bb0a5b8d0604b4617371840082a242f2617a504b2835941cce0e5706db85bbc143e0d1f064f8232415a60e0f34d8825a499620e8d20588313c2eca0bf93ad882f0c1b860a8304a192ec412c217a10740831cc1ae60a7305b987d2c1696687105dd821ec16b60adb074387f1c41416871851c838e413320de905dc87ae41d22305b069c5bec6113a20a1056e87f1c18fa0adb043d828e2b763172d13aa8c26a976320db06f987fcc14e61f73044587e6c3fd6172d37d05d6c63e8e0cc705ad8336c1d0e1ec723985a6c61802089d04f7942c44cce0dc307438261c16b61f5b06038371c3df609c70ffa85fd413260db5043e87e041aea0ea10550944c2b96309cb0fe589692996378b1069782d8c830244b1986a8364af1630e8711ff82d6c1a5e0dc71362542c65b76221704f7502c66c2a0d9304c990cc41d0e0b5b0fa38b8541b854731844e87eec2f8e0a3904c98ce8479f20e7d070950cc66f3e2a091b24574c6f0c26b410b8e82c74aa630a731681594c61ab616db05ad87b6c3e8e0dc70bc38e3e2a2631ec50709584c616b62f4ea098c5cb4191a7e90af18c2e4c14a6091705ef832341cd20ae13d18c5cb4fd215a31844e8935463223fa4b918c37ac86a217eab118c262c6a254231874690d82f8630a052ca0570c6113a1793071182c8c3eba0baf30188364cf7a209e505e382a643eb609bab018c22742f260e2305d78946c4f720d92bbe8c370c71421f9f16dd51f461d1a7a10bde8c2d8c1b2627b9062252f4647fe2279133354f46151a3a54b1e8c5c74163a0d6d129457746191274d104858342c16160a7304b982dcc17160e6b0fcd87e2c2ed6095b059592b4441d60a4d04a699844116a0cb50fd88252443366f91048c52b4619120b930b7687bb416a609491e04836c4141a0d4cba68c32242e120b0906d88b742f1a31feb37d0563461c360d9b3da08224ae1a308db170e89b8ac1a30c61180d50346b3022ee323a882d6c2fb61f4736c08fbd455e14751869d8309cdb02201b157852d461caa2c65049582cac86a30a7305b98222c16163512a6a8c2b04153175518f8e82e4c11160a8b04c5829cc16e60cf304cd8386c1cb61f1304498328caca16e51862197e429ca30873060182a4aaca30ea305a98338c1ab97a518f8e823f416fa0d5ca528c37041d31725187438361c2f0e0b5b066d87b6c2fb60b3b0b6d8bb8cdb016451bdc885e4a88a30bbd06ae5e14611b217c4ac28c322480a20b92a428c322411160b8b06d48252280a316ed0f768be42bf230be518f55be4617266b9104f68d56c1ca96791870d96d0470757b918bd9836cc2da56b918644822a4155209a934c8824728723080b04858b032bb230c1b070d8246c14e60b7306798242c151608f31a895a64619120b93060e825b41cda3b9504a45fa4610020c893c488320415020d310beb828dcf5231f1d0b9285c241216170b053987dcc1836094b05d596d0410721fd90b7a82bd4147a56e0bc48c20043e3a57110bea87f5410be0e5f05af9fc4619ea1eab053987e6c6ae23b50ab88d244416ee08f70f7b85c94e6216b1185c98274c2f4573119b068312c1c960a7305b98222c3f3617eb3d905d44618960e4b3288c29cc16e6088b0fcd85facdf4149118b9f95a82e2230ded058e544467eb62ce13f305044610020c73067583a0419e208750fe65584671c20d0ab308c25b41b62094cbd08c5c94bec259e13ff085c74163a2b312a0899b8414e60c4b3f708d06c5b2554118400956841d022d9315e8829cc2e160c1b0fb996d0412966ba0bff0c2e543f2a3571181287e6c18b60a7305b987aac1c367ee0b5f0c31cc1ae60a7305b9837ac18b6171d3dd082c72dbc30c5b0b8e82c7419120b930b7687bb46ba159e18639823cc14e60cf3062587aac12367ee18f8e96d04de821fd9057a95b862f7a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74d905a985e5c17a60dd306c25ec16c27260790b6e9981491f17305840087c74e3f26139303c85b74cc0a4105046f944142faa1fd505b38397c16be0cf51ce88ae4aa20b5ff9047395812820b1ead182689ec4413e098d2cd498aa2ac0b6405046f598162e320843061c85eec3f761f5b066d8211c160e0cc732745f0162d661eb305ca87e5418aa7ce9177f5901610021f1d0fff8bbac18aa0a551ce88bf4c14ba0b9d29fc880cabff308010f8e87ffc12ba09170bce82f7c5dd60c55052a880cc5fa653f98f7e8346c1636171b0f8d829cc12e60b730fb98222c181617f30b859a7e64ed635f307405c7e61802089d06138289c1c4e3d3b05ad87d6c19b609db05dd87d1c1b8e1efb0ba3823ec1b0e0a39061c9d364160a0ac1050887c84178a1ec50bf18378c162a0add069e8bee291f3099f31bc5c3e618020cad1c1a87f8c52a20dc70fe382d6c15b61f7b0b7d821ec18720ac1044c87e04160a1f2105e258de610020c8932bc834c416620d970484888c4749165798f8e87ffca2f2095d048b85e748fe20bdea8bcc239c11be2eeb052a87c7417265bb1068187c0c3e9e3a4906c882fcc2fe6097305b98232c1b560db90fca88daab8f30df30ff9829cc3ee6088b0fcd9e34288f30e2d06c987f1c15b6087b051c8c1344b396079844e91ee414720bbb043d82d6c15b60e870fe3913628f73304d35dc82d6c99716bb9860082a24113a179306ad834ec3ef616fb07438291c5dc60add0bf193944178e1fc70fad82b6c17b608bb0593821ec18720ac10fc0832843e42097d12a982f14168609550baa85c54160a17850b699cda413920d1904768e06299730c01044e85e4c3d760bbb068387d1c1b8e0d27061c82a4c158217e306f182b742da6098706c382e1c2f0e1f5b066d82b6c3db6177b0f7d85d1c16760e7b067d85b6c5dc61f810f909ef641a326e51059c944e43fda0b8d04618370aa2730b15134e584e61802179305b18298c12c616d306f187c5465260b5b04ed87aec17760bfb06e3828e418720993182682b04135a0e99381c87e04142233813868820c457d617b906ea5c0e61802089d065087c842f8a1efb04fd87d6c15b60987072388a5471817bd9854482c141d321ec5052187f942e2a37d507195f766162a08f8aeecc7c743f6a0af5055e83732abb30c0105dd85eec10f60b5b0fad82b6c1ab60afb0fe387e0415260e7117065bb66113a179306c99d36415260c3906f185f8c2f7616d3056e87d6c17ca1783042382c9c3e7a0b4d125c5d366113a0b63044c9136672f20a92bc6cc2e543f2a0c55052a8d5c458ca1f9b072d829cc19e6090b04c59dd66161248990b8459d66144a0af105845ed662f264b593a2c9e7a296b30c01044e87b0c574a2dad056e87e041ab20ac1061c5d566113a0bbb06e3838e41b2609930b9e8cf0292b3361506c98264c17c609e33b2c8d92461c227a105dd5d9662f260e8704c38361c16b61f5b066d82eec3e8e174707138e8042da61fd317dc5b16612c217a107405d1663fca2434aa2cdbba4b5d1645986f987fcc14e61f731afe87fac1a3970598489832b4de52295134b45fe66191217d105e8966641552094904458322c14e6097306f5827ac2e3a0d1d0496837b287330c8906f987fccf9d20a730fb98222c3fd6094904d483472b333080106448395458ca092b0595829cc16e6088b0585825243e5209510704839041d017a9985c8894b2b5330c79069c5aa663e3a7b411146963443e261fd93e4cc30f488a15c998bc88339418514c998f8e837643fb20bdd06ae82af4198a0c8504825226610020c8910738b0ec12914099840098ba4604a2c653a8c829cc12160bcb0495918641caa0bb11ab883a0410b61f9904b983764533a0a2b06429cd02ea330801061587e6c6ae24b51072a834ac1656097305b985f2c1616461905d8830241d021f9906ec832142e89461984008382411e20e81040c837641a8a0a84b10cc20043e3a088b064582a2c14e6097305b98242c18960bcb0515835cc139647e91a268e16c7a361ebd055e820641d0208f1070483214198947e98f8e820e43fb23a2f060c923a2e7d30e871c9683a4ac7d30cad04768c3841c6621f505e3537a64e8a33a0baf4c2fa42eca219b06d182e12f3d31fed26b482e32d3d308010be882f4419224740b0f4c22741b26099306b18cf02ddd30e3b049d82d6c3db60e8706138209c61c15ae9992c87c241be23a611fb08c382c5d3302516328e8baf9d30df30ff9829cc3ee61f9b0b958ef12c9d31f3d05da8be92f1d33f51044e563a6142a0c152074523a611e6085906798246c1ab940e986448312c1c960a7305b98222c3dd617f30bf5825242fa21fc906f683472e6d31f6d05318f76ac6d30a89054a87c5462195d69939a839c415994d699afa82272ead30c01044e828e41c720d5904ac8f5c2d2d3516906c69c94481a151699771929a418022e21113c8e2943d860dc737d882d6c184e24d5064c884543f014a698600822742f2677a9205482d6c1d0e38a505e387f1c3eb60adb04dd87c1c1a8e087b071c906041a7a0e43074c8298c18661ec106e082b32ef5317930ff68d854148609931c5283a1c1b0e0b5b066d82eec17f60d07059d8389c1c7216d30bdc822cc1baa399305c6566a61802089d205482d6c1d0e3ea91c5282f1c3f8e1f5b056d87c1c1a8e087b071c8ce441a7a1f81072187b041b6a2ca0b154c30045c423ea9113c8e2943d860bc70fe39bec43eb60adb04da8258c108e087b0f9e8ce445ae140a986e397a2414c60d92b794d94c415a27449056c825a42ff21f612fa4838fc11ae53c90fba83a34ea5217a507338347c193e7df0ba94c20041912594111ff8b6ec17860dc305418250c414266f106e382d6c184e254104cf831dce8520911068882c44174e1fa704e8837cc17e60a7304b982b2c11960d7904ca8b4eae8530def221485cfcd05144298f8e82e4c2e064160b414c253c1b2220db06f982fcc2fe60a7304b982dcc159608cb33c8836542f2a30dd05dc85fa42db2) (ReplayFast.packedGroup 6 0x4ab52b8882cdab56b0c4b19a88392a956b436105875cad63ffe0af7058f8257c1afe436104c787fe4180a0c2f046797984b8f269e8ac5ac5ab4a8b168b58fff820249e6a0b1f04af835fc19fe65f0af9ac38e474f60a38a79ad0cd4a6697735848185bfcc46967358bd28247c113e4c34ad9ac3494144a1eaf1338835baa66b1f3f069f988d2866b0b930b7c83814100a0a05349a8354c16ee085f073f964d686c2088eb49ad84d419de0e5f1ce890b92c26b7e3504db91652fc6b1f1d05c99c8d43e060953177587d3c105e0a8f2f3082e543f2a4cc0b91ac37bcf4225314b11ad30d42f4a16ef050f8347ccbe14c35853b990d2e86b179306568c482c86b0c8905c99c5541b5a17ad0fd6821b42fce0dd705bb8217c14be0e7f2150837ac17d617eb0ff5829cc12e60b730fb9831cc19d60c1b0bb583a6c16160dab0ff99b55496aa0abf3c30820041afa43c13d288223c3efe0da50439903542f7e755506568e2846ed6295137948ce841b8e0bc70be387f1c16b61f5b066d82b6c14f60b7b061382c9c160e087b3c8a8d854f6b21fcf04fc85f4417a20a9123a0503561802089d33ac9d994bbb20e6f2112821046cb60b590bac85b7470014b55bf2a9e9443e3a7a553f308b36c1a4a4954b6aac315414aa2b0cbaaadfe94157d55558b8e82c741cda096d2c2856556151617eb36f0525563dba6b10b8aac267c82a9515586b98c604d7c1415586f794152fcab08010f8e85bd415ea1735059a83a0418ea0d5cbd2ac20041c6a3f5b06f585fac14e60b73063982c2c1b560b090b84833d42f623a52b22ac31cc1ce663410539825cc1bd609eb388854156eb2a4795049f95e54c14a3b1d1c0d9e944cc495795adca99e56114a08bea3cac37dc13662eeaadcad2e54e7296b95b28882c2a972b0b953eca5ce567f266b4105398306cba617d958b5987acc3f2a0a552e8a5d656122648953cca92c528b2b08f732f85e65615b265f10f8e87ffc14ba0a9d05ce85afc5dd60c55052a8bf4c406670410f7e59a569aa20c00a34ad0a5441357a9584458262c14e60cf306f58396c6ae20b1ca14ac322412160d0b0539825cc11160e6b0bb5825243f1a6610ac4ac5c747f267230a44ac3134962a0ad932f887c74153a6404af8ac5e4c2e3a63d106368a144126616d305318290c3fca0e32a58ad4c542ff27e90a98ad2c9414aa2eeaa18ac2f1c77720a44ae8ac2e4c16a62c650fcd829ccd6816515858e954c4121579158b9f9b194104a085506ca85e5417de5e14a08ac2d8410c20e80af0ac3004113a7fe50fb487ba413d20aa7064b82edc2f6e1f77067b821dc116e0d25051285c94d74a0c8d0b5b85cdcaf4254a505b18300c18726b65043d8871415b61fc727285ff9694ca6a65046f8235c1a4a0a250b928335c11ce63e529f282f5415de2eeaa9f2c339cbbc963e585a790a84721a1feaaef2c200419120b932a728d26c180642e510f582994136e084f0fd7824bc75aa42251d2482d8c1bd20999072c82d641be655d90b67829cc1c720c7305659c89473760e78a172c20043e3a17d50fea833bc57260cf4aa72da39419de0e5f04879fe94617968e586f7824fcaf4254a525b28a4b42fee0b37060782d8cd6ca331b3cd2832b43fc673e93c745ad96faca1f1ca5b2c7c74ff4a0c3f063b8253cfacb233d1b5e9e1841bd60beb0bf5829cc12e60b730bd5839ac18d6080d0bc69d99417220d3530d2833d49ccb16bd06ae5d99610021f1d07409044410ea0abd1c585a9961d1a08dea532daa9411be0c8d3e328379cfd497c65ad529c29495496c65846b832241726406505d685eb41bce16df05a782474191a1feb3f528e43280cb08e737d25fe9618060da5382c5be96f74a09b7042787bbc191a70a528525ee96974a08df35d2c323495494ba5840087c749b4a17d50fea83a7c191a2253067a53696ab4a3eeb07275569611be0c8d22d2cdab4749179a586cf830fc2e5e0b0f04d29c162a34b3e9306ae58696126a098305865fa9610021ed705bb8217c854216df06f582d8410c239a4ad52c23843ecd6aa5847087d5a954b52a5047083a7aa54b08010470829841b421fb705ef8277c1d0254a58639835cc14e60b7306f582a2c18b66fa0b852c23843ddd50a585fc8b232c14b08a53312502966eaa0bbabf92c266c1b36179b053982dcc19e6088b0bf587c2cdc4a2bd12f1252c961a1e0d8f05478223c121e0e972dd85749610020c8906258392c12960a7305b987dcc111617eb0b8590a84dc4a5e250b84834c457a15e25a71282c72dc4b171d2712d0a84136609371d8e59896a44a1fdea312c7c743e26171310398277410c572259e2583002a44b09371d8e8bbaa844b0913040496d141bde0c890f8e82e4cdd8a6139223c981e4930a16dd330285eb43f5a0de70f6b82ddc10be0e7f05bf90a84820a0b4f06f585fac3fd616df05fc829cc16e61f730639833ac18360dab0ff983574d3d20bd12eec87f3c1ca217bf058a8ea4c6ed60cad387c82d6ceab16ec584008300419120c2707138ca9416b60cdb071682eec1b8e08db06c39261414720c3906f387b5c16ee085f0fc490a84158274d906f585fac3fd61f810657829cc16e61f7305e08349418e61ef3058587fcc65d60e80ada2d7514184e0e2705ad8336c177608db1771828e2ba8b089d309c981e416ba794520829c164e48979458b8c8210c18720bbb0fdd821ec16b60cdb056d8356c1a760b47066387f1c5dc639930f6182a4c43020de304615c9162f26578505ad8356c14760e8705a38bb8c14721fbb043d8336c15b60cc70fe382a4cddb20de30b698d114162a3a9316ba8234419a21ff0abc2c227417761f4706e3828e418720a931771834f41bc6175b046d87b0c17861f5b066d87f442ef61747073d8230c16727dd8a4c2c200419127305069882cc42e6217d7051b8242412160d0b0585829cc12e60b730fcd85f2c2fd63571058e85c74a90a6139303c99814820a7b04aa42c2e4c184e0e27195282d6c19b60cad05dd8371c1b0e16d7061c85bb41bd2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29cd04da8210c12c64e80a14ec20043ffe4f1d044582a2c1d160a7305b987dcc189608ab04358226c1ae61fab175683a04101a2aad05c1824329e3b080106448fbf412920d1d04a88e6941bd56b1d85c987e4c1ada08e53e8e8e424ff317d1d85f988c6cd1d96d1d8bc987b4c1ada16d3068e8278c3e860c95057682aca923b516d26f482b541aaa1f5507528d034a1da0b0f040082e4c2f26172f063793634f5da0bd10be88e424a7a20e510f8882a441b9e28ad20f683a0418e60e7306b985dcc14e6097305b987dcc1216092b06f5827cc14560a8b062d8372c2ea23efd060a85dc41a3a0e550704835b42d624c99044282d4c133208c504998238c19260a630b699b2b4124e0b5b0f6d87cec2e76229ca0f6c88d4539a0de904da8210c12c61f3d043c8d86c188d7aed8400832241be60bf30bf9829cc12e60b7306398222c17161f9b06c582c2cd1da2e250fb28853444a968ed86b682394629a4398a876c2c3c129e172f106d83644436a176505f987fcc7d4a2d393e74825cc3ee632a906c58232c1d36095b0b958cb12badb20db29e887e3a9adb4fad38b6838441d4e09e70496978b4467a54a53b865c5b672d2416ca8b6c2d8c134a0d92a0b6c20041912566d048883444f45a1ee6ab36d7534a94a75112e3c981b41b4a304d20828d854714a6a7506c983a1c1b0e09f905b182d6c19b60bbb06938389c74025f15065b9c8c4159d606d908d919d4ee1a17f9119e87c3a9f5b0801064482e4c1a620b310b6b83824125a090b155e82c2aa75b09a13ed68235cad597dad8400832241c220911068887d84134e0da52082992b46c2a38a50f7383a1c125a5e2d05ad83744177609f91d0087e9aad5b1f6106d082984855a092d067382c3cc95a0c3ea956c2cdcc95a0976a156c2004d99a0c7707405b2b62f260b7b0613890d415f164ad86d28c134820a361526f45a2b66c2a3a0120528e292a15b4ccd056c8280c133e0c7706f7824fc147e5b2cab96c7c743ffe170d1e4483432b65b679539965acb6d99a29cf253a5ccb63e3a0b93289687f0c10460917051b83a742f3a17ff1f3a82a343e5a0a731039831cc539e7f24a896c235c11ce442ca096c5c4c13ba1f12af16c2e4c1be61ff3053987dcc3f361feb165e5e8b63da20df30bf987fcc14e60b730fb982c2c3fd60b090b8e82c741ada09cd0f6690b32885b4acd122c8200417260a8d366693034af4237e32e3c97534ee1a2b0d058485c74163a63d104fc835c416da285116818af441a660a730645825cc13e655cd1d988dbaaab9b0801054883a0487220bc1047887c1419ce1f1d045f912342e2609dd06ae822f41b9e094f19c0831bc154a0b15072c8cdd2959b24592e665cb363e3a0c1b273290b361cd6178d116057336539e6ccd854695292999b08010f8e8b46c8c9a099f2fa6823a419d20ca7179a82cdc849a0a8d0fb097492be9b4f4d073f955329e9b624d058798d34c09a1f6130a65ed363e3a0b93057185b8c16a61f2306ae58d363ec20a8d122c93532ba9b6b9504855b536bb22768ca6a6c5fe4f3ea514caaa6c379c16fe088f120687dfc151a3735332690a82a29b7a752b265853610020c890698828dc126e17090bfc99e32ac9b32dd22ba599363ec2404ca326c299c136e0a0f054f82a343ec217f91a3658936151a6c4ca126c7d842ff20dd8ae26ca73c89196c4d840b85f5c151e09ff0f9687d84d099784d8fff8229417fd684d8bfc92bd2909b0b930b8e8ea441639604d8f96824da809b5d2506f585fac14e60b73060d8366cd2e9678d848585c2c3e16261b053987dcc19e60c1b04a585e6cf682630caec6c284cf0a16d8d95dc834729b1b080106448312c1c9658e9053982dcc604a0c73044585fcc3eca2ff4a0c6c2a3465ba7a752e3c8ac329d1b092d3bac5da36f6821f1d05c989c4cbb221f13044983a8c19460d5d05de8338c62260b52ae46c2a34a94a5c792c4a9dc34ca2a3aaea246c2e4c151a54a52e3c8df8cee1a0b1d0b8e98f443e260d3314285bc365aea338118ba5dc3610020beb0bf58d8a4403a097305b99ea5418160b0b34fc58c36e41a1fd8a186c7c7417ba7a412d4c837629a1b0c893c2087bb412160d0b0539825cc11160d8b04a4836c4b931610d865682b7a821b088d3f06d5294fce95e0d8401822fadc1b0873045f538363e3a57a12a529e1842e3a0b1d1681829cc3d564060b906c7c7411267c990f89508363e3a08b504ee82932d81b3be316ed53036151a45a4ba06c3a349d69540d864487c7417260e8906d8825b48d2a1709048e8242c1a160b0b06f685ccc14e6097305b987e4c1cd60e9b05958b0241caa43f50fb2820f42f4543f586d8825b42e1256110726537d61bb20e79045c87ce4f9d216d0bcfac200419121f010440824441a220817048b85c5c134e09b30fb085b441be617f3053982dcc18365174b57acbf4cf6e94af5996e9e9d4b2e952f597508836ac5eb0ea5379450bd613b6777506ed573d65eda61e905b190c52e9eb0b2d0b73553d61ab608db0b6d89ec416b60cdb0f6d8c044e6e950f5866797984145d40f5afda96ad492ea797505b99a5d2eeeb0b5b056d83a1c3f8e33a0bdbace744f4ea4674b5bac301c6eaa3ea8b9bac2cb4125a0cbeb1bacb3bcc4826680bebac2014140a6d758f8e82e4c1a060b030f8193ed28aeb2d1b233a5e5d615162d50acbac22948ce969758f929aa6292eb099b19a88366aa2eb0e4b06cd9aa6282eb1725233a5f9d62e7e6a74af3ac7ab4de516e7586f987fcc14e61f730ff58a1ca8ceb36ad15865e9d61216335105855a9d618ee4a75840083224b8f2390905e885f4415220e8104a8820841292088b05398202c12160deb0b8e829b4161209090692821c2ff6b3a6534f457ed618363cdd070d53ed63e9e082f2f309a7a41be60bf30539825cc7e3608cb1b7454ed6e56a0e053ada82e4c1aa60b77042f964d2eb6b0c8905c99bad43f4a08650532826dc19de178904298283c858259e1062a99152dd6b46b5275ac20043e3a17d50fea9fc428d6b) (ReplayFast.packedGroup 6 0x29cebbd1d88d411bd57a386709fa42cf476c59040051e8ec1a20800bdd1c35cc8f425154b5d1c5fe484614ba386ad8844449ea4d7d05ad87b8c68a15da38b969a2d2db471f752c91822348b460d3f24d15168e3ffe2bc50bc78280c17fd49a386cf829dc3e7e0e3f0fff9828c2daa09d537068385c186e171f05ff8263cc8a20c27071382d6c19b60bbb046d8361c78e275692f9a838e414720c2f04d797a042eca0b6f040a8309458ca7fb4b051c22fc17de4f2305878381472e94f239cba9dc8e19ae472306d282c3a8e470b0f067390414f80a6522a591df48cff020bbb043d82d6ce2457d2386ad8236c16b60cdb06e38389c7fdd6523841f8836c165a6e74ac91c22fcd2472bc528918e5d2e24737b9297e5448e10e60a7706cf822742f2667c304418320c142e08370bae83a3c2d860e0506d287d1c118e0cc705ad87d6c19b60d5b04dd87eec140e3c71071c9a08cb66a6022b411c30042fea1ff51a4f92942c0470e2d055687ab4effa087f0f5f97104403a63fcb3e1c7cfccb860825062a838fc19ae0ce712f89570c1c5a0b2d379487fbc8d86170ebae1db33494e955c385469acb2cb870e3f066b9670af3871ead1bbb5670ed5860bef20e190632e3870da5104f89e7c78e141c3871682cb4125a0ce712f891b0c3e1e6f3d17f651b0e1b4a209f2a7a8f1c2d5870a8d3e0252b0e15b2080905f79f30cdc1a3974be61c22fc9186082504d2931f43ffe78c33461826baf187176532019c5f2d18774430b975230e1c7e0cd727fe99ff472ea6f43069f9e90ade870c010544822742f2608dd066e8388c12460d23058b83a4c2e4a4c7d0596824b4e8860dc705e385f7c1b7e0a7f05d782d6c3eb6080306ad834ec110e1f073321839c414e21f8104e4835d417e20c2cb321c33341b6a5c30bd21c2b44a4860d7d0b9294bd470755243853b896743eea17250596824b41b3e4442ba21c7c142eca64033a3e5110e107e080135ba9540c96066f2905aa82354100a41830be782a3441b66e7d06c89f7f4bcc22d3906f982fcc2fe62b5936c6829cc12e60b73040e82db471720acb05798392c70765afd24288276417320c0916ea9ea641d014183ae3e8371c178e0b5b0fad834ec3ef616fb0743826ec15f6287905469f0143e3a20db373e943b41be60bf30bf987fcc16c60a7304b982dcc3ee6440306398222c15960c1b06c58232c1d36095b07258e0ec2e5616dd06ae8373c3d7a32c52d7e52c0e1802098106c08279cb8fa42f506e38304416b60e87143c5540e111a7c05061f971f41b8e0bc705ad87d6c1a761f7b0b7d83a1c13760afb04238339c807a0b55046a8201415862c59217e8373c2e5e09f506c882d8c5a7244030b6e87cf41bd22dd4b201c2fa4f9f9440385448227415ba66952e7a8e44c3f0a0e7104e485c14726217f12ec653ff61c5a67fcbbfecd874f1b247fcb3fec2a3497f947fdadfe9843419bd5bfd855687ab4197d4bfdbe028cb74f4ea4174b1fec29b49a1a091cbefec2e543f2a65fcb6fec5acc3d660b950fca98dd2cbfb357118128b1943f36085b149d829cc12e61f4b0b65820043e3a5afd0bcc82e6413b2385b074087b74bb015afd8400937d41bb20d51177454bf61d0e0c271ff750bf6dcfa4f7cbe7ec2e546ae230250fcd8316c14b62c93041c829cc16e61f731c2d87d2c179609cb0ba58fe344dde0d04b7beccb74fce94f7d85c9905f45722176505f48836c636a0d911d6a9f3a414f20e1519548ad6457723578b6becf5b4b1694d7d8bc98356c11b60b5b066d87d1c1c4e36f4b4bec5d944a61497d9cce8332ae2fb173f28bedc0f4e8fa3974a0bec5d94636a4f3d106d5b9f610020c890fcd8316c1cb60a7305b9833cc1be60d7304c582f44721217d11dfa82522b8fb33a119fa9d0d298fb172d23e85d1f6e0fa0a052d1e87dd4c17a094f12498b0bcaf79707d85f7834fc3e7e0e3f370693ef4bc1a5a3ca7dec22fc14ee56bcabdec7c742eca0be9164992d44a77a08392e5e8e16aa77b0c89204c98864182a094904d897af41bb20c4b05258392c12960a7304b982dcc3ee61ecb0be582cac2e163c2caf5ec3914168a0a85181683822ad7b0ce7066b92af28d7b089d044383a1c67820c2ca55ec367c8e7a5f3d0fba982f4821a6cbcae5ec2774ee796cbdac5e87ec42e120d0b04b98253c2f9675e8ac5ec2a34a07a083f063787ab4c5e960bd8596824b4151a50ecaf9ed04c411bd6f3d85469ef729e7b09153e745dcf6b962430d05b982d2a8e7b4a3d2d1e87dd4bc7a0b93309e820fc14da0b2d0fd88f66c403a091d3a1e85c2412160a7304459774413460b531afe85bb4a819613d841f82cb414da5894af1ec31343d5a7c31075282a3418de503d0496930f2b47b08df0b96908c2947b088d2086838b42e5a0b2d0496820fc11be4c3dbdee830fae87b1f9b062d8396c14e60b7306798242c1ae66230b81ec7cb4da99503daea695294755d403d84738235cbfbb0ce73256831dcf7ba5d4d2a528d0348ce97bdda48e8371c178e17c70fe382d6c3eb60cdb056d8356c1a761f7b0b7d83a1c184e172704dd82bec3e0e0847059385fec1c0e5c5d1a068200418020b0f0b9782d8c134a6f29226e8836c17a217d11c848253c68ea0a9104f283a0417823a750fc0837a41ce25cf4a26ec2a241726179306f982fcc3fe60a7304b987dcc111617ab0f7587e6c19560c6b064d87fac101a695d0fc987b4c1ada6d1d0b69834741b9e3a4506f68385413ea17293e748272416ca6369124a5a57619120a8905c985e4c16a609330b6982f94a4ba645904a4831b42e520e332eb48272414861783054c8e44aa4bb0b6d04c8834746172572cae2ec2a24172617930f8282c14161e17f9287685ce4d63a539d06f99ebb414e60c6f0fcd83a943fc60b53049985b4c14c61fe5052198fa4139217151b4a83712a73b0801064482a241726179305e885f4472120a91214e831b4ed3a09490b948254413920e810bf2835cc16e60c5b05a9824cc48a9769d84008222c15160a7305b9835cc1d02))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418ca8a5c5ce49585614b86739292c1aae0c9f040f87fbcfb160e0f3c6c87ab41c0a6f7d04469bca29497424b044685cfc73a275c2a125c30041512504b31c59a12ce8971f31055882d2415ae099706d29e70ad0970b0f38e187ab4107d504b871b826fc1b1e1ead07029c70adf17173f049f99e2aef1774e31e388e802cf170c3f04cf9e364e716085505469f832e717201d054695552c7170a0534918eb12fb17082506d28383c2ff27f0abac5c2a34133e173f2cc55162e10020c4120455662e3e3a0b9334458340c2e060b9d0fdf832241b4229cf0496831cc1ce60d730bb9829cc12e60b730fb9821ac1bd616ab057582a2c1ad65fc104a487bb43ee20a75070e82f3414da178cb445ca73c72d254a4b845c5b34155a0bef2b855022e14820d0cbf85c3a94134a086f06979a5cca2f9570bb43982b64f2e616f90f6a83354140a080505468339cb21609310f9382a5c12ae175706eb87f5c1c6e1f6120b95642e10020c8936be837bc3ec208d723f987c0411020911068882c44122e0e0104808262417121fa705d385f442e4a0df305f985fcc14e6097305b98282c15961ecb06058232c2f960e9b05858f1041a0a1ef11fa283824165a246d0438882d413060ba32a8951fce19121f1d05c996bcccde20bad0bd682ddc10be0e7f05bf87f3c169e09830b928836c1be617f30ff9829cc16e61f7305658306c1c96383b0ff5835741a3a2fd50f5e832f4172a0cb904bc56bce10021f1d0fff85c94aae658f32479839741d3a179d05178333ca1ea5d6d0bf982dcc4bd158f38f8e83174fae948f3840087c743ffe75730bea820d4133a1f9d04e78293c41b60d9105f985fcc7b2a097305b98e2e418d60e4b0b8d9f3a4161a16fd055c820e2eae748c304a7555ce3e6e360d18d28836af2e70c7704cf9c5cad2e70b950fca90262e2e708d70b9f828fcfce54173a56182e5afce71725066b837bc127e1f61040083224151a44730488834443da20df30ff9829cc3ee61f9b0ff58d5c4c8e60a6d059685c72c8e7403d0573511cea3267b132fee820fad0e742b3283983814bf655073874b8363c121e088f3e9957ece1b4a59b323d98229c2ece17e7319951eceb76608d72b9956ece10021f1d0bea830d42eae64ad278982a34173e4093196a82cbc14da1fb107268dd045c6959b38f8e82e4c3f860c2305118345c1c6e64ad2789826fc81260daf0692829b4165a1fb10667825342eca08eb04c2833cc105542b3840087c7411d20ae9075382a5c166e0da5070293c4ca55a0ab7073b9024c1a4a1fb10f9b894d417f20d910bb2925f42d71573386449bf4cfa660da5070298cccda660a49040b9c74ac6670967060b9c74afa670a0f05479c74ada670c8905c99b0cce3a61fa506328299412ae4f133256824bc2fde4093069282cb43f62084f05fc836448c6667090b84518ce134229cf0639829cc3e960bcb0b5c826141bd217232258838e2d8671f1d05c98340c2e061fd7325682a342d7e4093053687d3c1b2224db0b868a73c534a086ab7e9c322417260bad0bd68379c2fce0dd70447836941c0a4f133256832bc151a0abf156a87ec41a4a0e1d06f585fac14e60b73063982c2c539e1708b8e9d2d4c104a0855062a9dd4c19ce46d30f938269c9e260d25043351b4e161e0a8d060082a243fda0a2506929fd4c11620cb1055887d243f2e0c5717b687f8cc3d20dc705ad85bec110e0a8706e2820b43e2a17ecbfa9d3c4cc95a6b2d059687cbaeea70a0507028269c2fee6da314e782824d9994b53aa2990e4c181a25f105469464ca2a609a114e79b334f2a67e5306d29a54af2a70c010bc09324ad2a75093325689d147889515386739f94c1b4a6e52bf29c265cee26170eb729c300415125c533256971f44e8a1f31055882d24178e37770fad8e72413ea09b537d85714e15ae409306a782fe4ee4554538400832241c220911068887c9c134e0da5070293c4cc95a71c3043382b9c8126088d059682e9c2eca0bf90536837443fe67ce90fb982e545ec94393860082a24181a25f1364987cc411620ab105a48265c1b4a0a8d2f4982b5ca3270b2d2a528a73cf6265292af49c2274efa238a12e3e87b0c1b8e0bc705ad87d6c73921ef5049e91af2a5270a6d059685c74a94a5c793b865b24e19ce6492a649ca73cd99a63133a7a5924e161e0da532569c70c111a4f132f899424e539e3c5936665024e97463c7124ac57c4ef626613d0b9753c4e5eda4b22bb89c3134151a63132fee9ec4e2d661eb305ca87e5414aa7ce9117658c4ea75a29cf05ca87e54ea256d13a3f189674ca257513852a8b192aa27092534be5944e8426591304708237ab2274e1305b382d5c16be175f074f8243c1c0a080907469de8a9c2708df046b87c741726721306298294c1d3a0e8d2ffc5c84e11ce0e8d2ed15884e13f253d0a109c2b64127e0def22098329c112e1fb707469a38a88276a65046f85fe419c27fe305b382d5c10be0b5f3a065ff8e19124fe304249fa429fc757e3048b92442afc708e706709ae8a8fc71f3f2cb185be4140a0e0504028237c19120d2d06f79578c10920e97074695e8aabc759e3048b8363c1d1a6ce2acf1c200419125ee3048885c441c920817074696d8abdc776e3073f83a34e1c576e38f8e92b8c18ba0a5d054783a3419c26d74a571c3a34f74655632e719338c69224d62ae71c2cdcd9c70ce13c485338ecf4653b4ba71c2eec3f760b5b066d83a1c7b9158e3a08a82002d1c70ce11c069e242e1c71ed705bb8217c16fe42a10447837ac2fd60a7305b9831cc18360dab34b156d8e14da0e350686821ac18d60a7304b987e6c17d635711fad5358e100245630f8e5558e3d56385517f05158e2faa1fd5067a5658e147e7162b4b1d0f048f467e54b8b1da9943e3a0b933a318397412ba1fc306118294c122e0a3705ef834b411c27e61288882dac2ed60c550539825cc18e6088b068588fb2e8c7080905968235c90c6081704ef82384ee69486384739018c3dde70a5339a5018ef74677a3047083a7c3f6e) (ReplayFast.packedGroup 5 0x173f051f837bccd555c9b84d99126ad9371fff2a4d970ac2ded549b9cba825a4c455449b84898916415a24a6b053b8335c8e360e0504029c8ac151a1ff704b49b334b8f229cf310951c6e114a0e693355838fc1b3e631b298dc2a34a325631bae6682fbc1a7e611b058b82a34d99a722b2e3c8df8c9c360b8f3b8682a94cbd65c8d0fb75846ebc36722b28568343abc370ad92f759ccb29c370b0f06cf87cfca7d60a6d05468200419121f1d2ea68fd746fc654a5291585c741bd60beb100e829cc12e6088b05c585eac1cd60c6b0bb5820345812420d22c5835741d020abd0fe085f042e260d090451836c4129235fd13ed836a2a7d77eeb0f8282a34a94a29cf2e3c8df8ca94a770d32f5c2e4c2e3a0b1d31e8835b45a0628510539834cc15364624bf75d3bac2e5d5eeb86be9b334b8994eeb854697534b8f23f5d1bf195294539e72313a1e8d44c19160e8b04b987dcc1c1616cb0ba59d5441afa0a8d0f8e82e4cf52a171d06b682d4c1a6617330599827b4d5560d5d045e87af4539e7b6b106d8253af6d71739049c8200416123aaf0f7882f04104233810bbc8237c92d63c71071c82eec16b60e8706138f4047791496b86ad8236c2db624f5386882d6c19b61edb06618341c3f0e1f47071385e1c107e3af506e7529ae3e3a0b930fff837fc1c2e0c370b7b85c7c1abe0aff3c26825a4151a6ccd391597534b8f23f5d1bf18263ca32629cf15869884c1612770d106d912342df20c2f06b89b894163a63d10467835f41ada285116818af441a660a73064585c4cd5560a9b04b98357410c60e0b045e87c14755e1ef105b782f04154a0b15072c9bc32cd570c8d2895839a4a94a58e2b555d04b43e394aab84b48fd746fc65955119e82dcc1bd60beb04b585bac2e360a7304b985e34111617ab0635820343e3a0b932d9585c4c11260ae30b7182d4c1aba0d6d07418377412195b2b864487c7417261fff3da687c4c13ba09fd396685af413a60dcd2fe08f502ca571f9b072d829cc19e60deb04c58bb844679512b86469b8ac5dc24e0d1fae9e942dc571f1d044582a2c14e60b730f55835cc1c3623dd3d2894692e45709692115548ae14da6c0cb115d1f2c117d422b85469b334d8555c2bbbe582fdad85717f91a9a903d2e8571f250bfc837441be617f30ff9829cc16e61f73060d87e6c1b3658d10ff59ed04909a1f12bbe5c244c14ee096923e5c21cc1b3e0d3f368987dd410060e3f0f9f9c22c11ae08e7051f837bc18ee758b1cb49be2c133e0c0105449352c2df20a55042a82fe413f217f92da598b2c2f0216c9068b85b9c1b4e17a70f5683694f862088d26b658b2ede965f4b3a658355c3fde7d8b2f3a5d32e18020a893a259232c2e1e1ead05469c5b291970da538e187ab41a9e0bcf38689de2abe970c9f28255bd2e111a3f931b5685cfcee1a171d1c0482c72b6970c170feb8347c2d7e1f4f041782a3c3d5a0da518269a2b29a97093f30a585c942e7e514b357a82234e2960a0504a75c52edbfa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc772bcd5de6e127e579b84cf828fc2e7e096939cd9b26c1366539ab9cdd0e6cd935539b854683034fb35439b848989162fb374a9b34cd82b6411ae659b04739726acb3708a50473994aca6364aaab4cdd9a6cad3608a5046b95294ba9a233d06f5829cc11165ccd274655a6e11ae5c9ab34dc20041912091106889d0ac134d4a9b84739b26c11ae) (ReplayFast.packedGroup 0 0x37bc3e3a4f9b052e9de6a9f37)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 65, 77, 78, 97, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 78 ||| 2 ^ 97 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h65, h77, h78, h97, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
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
theorem Packed32Bank.L0Proof : Packed32Bank.R3.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b38 b39 b48 b96 b103


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xe5a03fe832d012d618b41bfd05fec1168016a1f35079a0b9a81cd70d9a01fe82cd43bf8066a0dfd874d057f41a6a05fc05350cfef0c9a049a827f004d61e3401fd071ac2c680c6a1a350f7e051a808d7077e0e1a830d40868306a0835800d07f541faa17d407d50deaf82f500f543ba81bab0aea0b7e8175619d409d500ea87b503b540dfb86bf05b540daa1ad40ad5016ac15f805fa1cd50e7e066a8135786350235401aa0cfc1f5507aac2ea809fa07550c7e0daa823f705aa01aa875541aa80aaa00fd86550255402aa1e540e550b2afc3ef80caa1a540a5580950715418ab07be022a8615410a800aa1f95c1f282f2a07950dca0bbe82e56077c03950eca86df02df406fbc1b280b2a19940995806507a541d2b0b4a034a86a541528052a1d7dc1af8392a0c950c4a02be822560094197d0f8a825f03c542e2be07141b1500be058ac06283a2a1e7d8345039f42cfa05141915033ee091401150f0a869f038542c2b030a0d0a82854042814fa027de1c140c15020a860502054002b0ff207f285f940fc837ca0be5c07c838fa1de506f20af28179619e409e500f287b903b942dcbf831f01b9435c815cb023e0e72861f60ce404e50c7282390039410fb87d903d942eca07641b6505b2c00f83f7a03650eb206b283ef786590259402c81ccb0b32033285ef607bc1bbd05de80ef076f41b7b856f016f4337a09bc01bd0f5ec1d782d7a06bd0d5e055e80af7c3978197a04bc18bd869902994117b0132005e8719418c83e7a0465c30c81e7a086500320fd283e9617a4173d03d286e901cf4174bc0748367a1da5059e06d280cf615a405a50cd28269006943d4b83a905a940d4a1d3c0d3d0d52c1548054a1ca5029e065281297e18a4193d049e0452c01483e4a0f25804f05c940e4a1e3c1b250592e03241d250692814906494124b00920f12838942c480c4a0e3de1a24163d0512818f00894384b06120212860943478147a0825c0048047a1fc507e20be281f161bc41c3d05e280f107714187be043c0dc50ae20c1ec0b88338a09c5807107b141d8a16c406c50d62e0ac402c50e62833101314107b0c62006287d141e882e8a0745e1b440b45001e8751035140a8b0ca204a2805143c881c8a1645c3fb80c8a1a4507ee0bee81f761bdc0bdd052280f707774048bfc1bb82bba05dc1c4583110111433bb04ee00ee861141088008a1eddc3f081dba0f850b6e03c281b761b841add05c282b700b7439bbc3b081b0a0cdc0585813706614130b00c20c6e823743d081d0a1685c0d0801ba1f5d0d42054280a161c840c850242862103d74110be175c00850f820b82c0eb836ba0b5d86c102c14060a035c1d050eaee0d04050506ae815706574320b04ae0082878141c082c0a015de1e5c0e5d0302859706814140b032e0d2e8297404b838ba0c5dc0408380a0c05022e020286016080400050ffc83fe061742ff3f042e03fc86fe02fe603f81df90afcc0bf000ba19f90fce04fc807e707ce0bce87be41df00df21af982be01e7405f21cf80cf9027cf0c7c047c803e43ef01ef2177981de06e7436f20b78037906bce0578197900bc879e059e40cf30d3c05ce829e4073804f21c79f063c023c861e021e600781fb907dcc2f700f721bb905dc0ece8367701dc0ace876e41b700b7219b9826e006e43d720eb816b9035cf0d5c055c80ae43970197204b98167062e4117200b81f390ccee0f38099d0b9c81ce006743673059c0f4e80ce41a700a721939fc1d380c721a38169d828e008e43873061c021c860e410700072069dc3fb01fb217d903ec0dec82f6603d81dd906ec85760176433b3c13b003b21ed80ed985b601b6435b3056c0d4e80b64153839b2029dc19b0393a04d9064e024e8627618d8089d046c8027003643e3be1f580f59078e0bacc0eb036b20b5985c701c7406b21b1c0d5902ace19580959058e80c7074741a3b00ac0f2c814741cb02cb20659e1a580a59012c87160316408b30c8e0c2c8247402383c3a0e1dc10b000b21f9907cc0bcc8587607981b99030e80e6076641b33f0acc02cc868702876021c1c1d060ec33301332041d00cc0f4c86077074c0b4c81a64353015320299872602074003a1fec0fed064cf0bf6024c8626411300fda1bed82fb002643e320f181719038ce1b180b19018c8746014643233048c008c80fb43bd83c320e19f0b0c030c86860286602181c19060cc083030320819000c0ff483fa70bf403f486fa41bd817d203e9857b017b43bd219ec09ed00f6f0f760776857a40bd033d209e985bb01bb403d21ee80ee90d76e16e806e90d7482ba00ba439d30674027482bb431d011d202edff00740fb483da05da607681b690eb4c1ad00ad21ced06760276865a704b40c76823b401d802d21e69839a019a43eda1a680a690134f0e340634811a061a608680f6d0034c3f501f5217a903d40bb681db70dd405d480ea43b501b5215a9816a066a4135201a81b6d0f54f83aa05aa40d50355305b6055480aa61ca80ca9025480db062a41153802a07ca41e5217281b290eb6c1ad80ada196d04b6059480ca7874a034a40a52192809290094c3c502c521a2905140114830a702140c14820a400503f920fc985f2005b43cda0e6c1bc905e4fc07903b920dc815c9817206724139300e40f64859b40cd81d921a6dc2d900d921ac905640164873260cc804c90536809b071b418dbc319001921f4907a40236861b61748086d03a486d2001b4169387eb00d243a920fac17ad03d6c1290375a0bad01d60f2483927c2c900c921dac0dad856b016b4335b04d600d687ab41d5834920a49c0490389216ad03560c24821261aac00490fc483e205e24155bc0558395a0cad02560c56822b600ac1b890f9682e200e243b1383cb05cb40e5a0d8805890d96c33101312018905960f4483a27f0b44034486a202a26032c1d2d0696c0a58325a092d01440e448322702440c44804b43c5811121f09838b03c242e1207081b090b16f05840316868b00c260a2c022d0e16c3a101a12050906160216864270c1604168242402103c12002d8382058240c121a081fcd07e6f808207024181008130be603e686f3618080809000482f307fc41fe386fc02fc407e21df00df10af8c0be033e203cd0ee606e6827c7807c07bc41de206f015cd0d78c15e005e21cf1067802e68673702780c788273411e001e21f7183dc05dc40ee201cc1b710f66fc16e006e20ecc16cd875c035c40d9b02b80cb8825c402e03ce20e71c2ce00ce21a7105380138871c60c7004710c3886b302b34059bc10e000e21fb107d80bd881ec61bb00bb101d8876c036c42b63816c07334336209b001b10f58c2d600d621ab10558015883337c3960099a18cc0cb18233012c431630058079881cc43660019a0331c3a601a6205310c980498804c61e301f4d07a6858c018c43463c14600462174d03a60c1886d36083000310fe883f402d34069b81f40753417a203d01dd106a6c0a98329a05d10ce804e880747f87b40253402981da30b680f2681b461ad00ad1072680b40734419a381340634411a200d0164d0326c1ea0349a0a4d01260da882d47871300d443aa01aa302a80626865460950044d0c26805402134009b87e303e343ca20e5016510328c34a004a21c510628022885e37c30a010a200501f9183e401e342f2303c80dc882e440720371a1d91c17181b22159102c80cc880e361d8c099106c6806401634331bc3d201d22169103480d4882a46098c029100c687a3072441923812406244112200901f110788c1d182e22168d03460d4682a37e028c07110d880588c06203a220d11814406444391a0c8c048d0488e01101e11070885840184434230508010887044082030220811e0010188d0ff0822303f84011b0bf00df082f843e181e1a03e1c2e180e1a1b0d0ef005868378615e005e10cf08278007843dc3e0ee016e103700d70c15c0061a1d0d80b80343439c20ce004e10c70e08e000e10fb083d805d840ec30db005b080d840a183ac20d61e190c05610cb0825800584121b0f300730804342cc00cc21a61c14c038c21e0d02300c308218600601fa10706858301834341bf8283008343818181b02060c0682036000c1ff502d083fd026842feb806801fd437ea0bf403f50efac1d401bea0ca102500c5082287857d017d433e813eb00fa0f7a802860ef416f5037a86bd02bd405eb8748034840a42192009210e7ac02403c420e210b10031086887c1840084218200821800807f0419eb07e0027a863d411e801ea1bc1c178007821dc106e00ae087dd60f7405c10bba81dd06dd416ebc06e8338209c100e00eba835d61ec005750b6081b006b04158380b00730419821974097500bac0980318208c100600fa0879d7e0f400e750b3a033ac34e80e821b41829d02d04068202741d4106a0e1c7405410ca0831d011d402830b20052080904188010820041e0f8018750bc081e0021d400eb0fda07da86e04170007021d81c1b000b02098100c00f4083a0617b41681034086a001ed41503e02801c810dda05dac0768190204818620076d4110200801f010780e170007010d8082c0036d406030e800680856d40b68336a09b5e01b41901048087ad03ad402030b5a0f0081ad41c002c020601c3400140202010e00060086ad60ab402b502008600020040003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f710b0449aa628021f1d0ef4857a445531d5d0fcc8590259531401100484f64173213e90b204c2a6280215e10a70859025e5315090b8987fb42a4a1d250bc4851243f521d949694c5c4c3a262c3114608550a52530aad1de44c4a63e1e1efd0bef4f8a62ad21d049714c56242eda1f929314c7df412fa1d5c9514c50045d0209e114004f0a6123616409614c5d44685314910ac4490a62f96082b1414c51cc3ce6080b1fe4c7bcc175637c9858e89f2667921d1c9de4c5c6c72022dc899e4c24242fa221c90fe84b7263836091b050d8546c168e16c71f704872638521f490ac44bb26390e32891364c546c29b630a09564c286c168e15129164c50043eb614db050d8546c12b6091b1864c7824376216409fa4c57b413da3749848482c4c16da1d6d19a4c56243f260a0b05b985faa6a931d6d0fc9495264c9216091b4482dc43eb62bc11724c286c168e3ee09324c256c2eb60a1b0f8d8731c298e3ee09624c50043e3a200905d087e6453c214749024c20342daa14751dc487b342a193b898b8987fb47ec133898f8e84fe4401213d90ba185fa4581139898a698a62628661f9298c4c7c7438ea0a750f1a8a7826d1315090b048782416e239c09944c50042a1208870e4385a1c1436151b0f8d8256c29b6171b0b04878243b621bb11584c552416e216409184c4f4c28c93d098a008221c2d0e0a1b0f8d8256c3876171b0f0484f646c1317c10b204982612c20b0e9d04c7d0c2e86200909ec85f74581316bd0eae4d0262802095b0e1d858242b42200989fc877627fe30b130fff87aa43cda3d511ca882c743b560a730f9582dac111a39f184698240a53e30a1b0a8d8256c3ef614db0e3a8c2843b4216089578c71d414ea17430fa182af437ba1d5c9278c5004388e1647050d8546c38361f5b0ead853ec68e13b718a008221c390e1687050d8546c3e36095b0fbd8536c2e36347090b8c5004398e16c70f638286c2a361f1b04ad87dec12360adb1a38c29d42c8230a11c984a1c628020b130f59826cc2b661f930faf857ac3bd61473053985f2c2e561cab1c5882d1c298e0a1b0f8d8706c2eb632b10fd0822d479c20a9e9958c58243c120a710f9887d34383a148c9c58c744c2a2613c30ed182234383a174c9b98c5004168e08c70a638286c16361f1b0e0d873ec2eb628409c98c7f043c1129318a008756c29f63e318b048768438e936318e238591c1436151b04438731c3e8e3b209618c706c1236171b050d8546c3e360b470b6385a1c764137d18e0d8246c2e360a1b0a8d87c6c168e16c70b438fe424ba30909058985f2c105614730f398202c2bd60bab126882c743a3a22d18ab6825b459a315891a68c77b43f2524d1848482aa42d5215889868c7dc42a9120d18a0085424388e1647050d8546c38361f5b0ead88c427aa31e6d054882c7442a21f749ca8c79b4163a177510a8cd9043b553e518a39857aa5ca317130599822cc2f993a518ab9827aa54a308a90bf64c9463e560a730ed54f14615ca1d949628c7f2c14e61f2a9228c79cc175538518a0085424276215b11d304fe463e3a23e10b894de46280215090e6385b1c3d8e0a1b0a8d87c6c12b6091b056d88c42532314010a8482d1c298e0a1b0f8d8706c3eb6175b11884ca463e3a1d130a898258c3ac625110eae4e2462802150904438721c2d0e0a1b0a8d87c6c12b614db0b8d88c462c121e090b2087dc45e4125118f8e85c4c3fba0b230ba98731c1436095b0fbd858243b9a14749908c286c398d22118a78858d42c123f810e3a490463e3614f11bc04a04629521bcd0f0a856342fa52fe18e7286fb4295127e18f8e8744c2a2608a31de048f863a26151304b18758c4bc3175305918757253c30ad50eae4c7863fa221e18f3987bca7dc31f1d0b898744c2a26172304518cb864e8217529170ce3842a853ce18470827842c8134e1850d87d6c614138e18f8e8744c2a2608a312604fd86389a164d0ae985bb24ec30aa304a6853b437a615490472876525ac316151ab0c25942b1125618a3a87b34389929618a00854242c121e090fb8876c437623a618aa48590464c314db0a8d8246a78c314010a8487c743fda095b0aad8756c16b60a1b0f0d8546c16361c1b0a4d8201c160e16470e7d859042e861bb10b6a8203428ea0a350eae84f742fba094d0a10857242dd922a18e638af0414361f711250c256c2c1138a18a7287652514316cd05594c2862a1209a90ed4855225e4309b10aa44dc866682151c9390c5b5428e93b219d6085c4a56431d130a8985c8c70413d218b898221c390e0a1b0a8d8711c168e16c70aa18744c2a26172319604e8862e261c470b238286c2a3608870e6387d1c7181382184b185d4a50431f1d0ff6857ec168e0a0d0a898740c77831d630eae4af062a121cc70f638286c3e36095b056d8ed0273831db10aa44a7062a121c470b238286c2a361f5b0ead8ed027583151311608cb06166617529160c7c743a261513059189306397a1d5c9c60c744c518320c11860c274c2ea520c18f8e8744c2a2613dd13a0c798c3ab93b418aa4876c43c11334185b68562246830b130a55857ac2e9a254184f687e4a72830a730f958523262830b030eae48506161e0961054f4b906392215889b20c29cc2a5526418a3982bca74830a730b794a9061436095a9920c7c742e261d030b818d202688315ed0ac44910611a215489c20c5dc42a9128418b20878243f820a749fc0c2d6c5f030b1b0e7d4de062eb6160893c0c7c742e2615830ec1875742a06175296c0c22942ad20b3892c0c7c743e8617430581886062b061d5c9f40c5de471012e818f8e823f42afa1d5c9d40c7c742e261f430ba182c0c3e0634818eae89206130617529c40c29943a321bb89840c200412121fff0a8f8257c3cfe29009d80c200412120b0f05478a4027a0314010f8e857a43bd238009c80c7c6c2d0d29018b40856242ce63e018f398702a5c03171309d985ecc2ea53a018a0087c7427b21dd90af4877a42b321d991c00c7574500316410b4387c6c2e35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15090b048782411e217710ed888b242a9133558a0087c7412b60b5b050d82c6c38361e3b100484f647cab0b990bcc8eea26cab1c250be285eba74ab151b0e434a956384a08250bc74895616c216409e2ac54242e26152505928991270ab2a4104434a1563e3a17130f6187adc5f4a1d129bcac728c3a2527958efc84fe4141d2b958e1d85c6c5951239584c58212c79492d958aca88a845c0125958e788ea52732b1d19053285e12632b14e30fb28c4527d2b1f7b1a7089c626d2b1f030fd287ae2752b14e30fb2855143b2a15a50a024b2562e2608870e438f4841436151b05a385b1c2a261d1304b18c302762b147d18424ac563c36155a998ac5e742f7a16d89e8ac756c2a3616469a8ac73c4168925158a848552440922fe0988acdda4105a0b450b1a859626c2b1f1d0fce8a852742b14190f424a8562e2608530a818e092782b0801048485d4416a216810439859cc28e61e7305798702c4fcb2e410fe84ef9614361e1b0e0d8201c2c8216d50dd8871324bcb14010e238591c1436151b0e0d853ec4e4216409372c7c742a2620650e894cb9610fe092d059f4f396173e1c2d0acf4d396107e1c2d0fef4e396628215429472c50043c12160904d88bd9611e216409bb2ce3842e8527658ff682b5411461d1305a385d1c14361e1b09fd8201c160e150d0b76851327ccb31a504844b99612ce162d09f34999615aa15350a3a4a9963e3a1cc705638286c3c360b470f2d8544c3a2616f11032c228c16c61d5c97d2c5004168e14c7050d87c6c38361f5b0bad8c284723135a58a00854242a621d3105044c6962b1236a505b687acc2a3936a58484856246e921c910a8e8f26467513ca58dec86ee2594b1c470b238286c2a361cc70fa38fb82414b17370b16826da5e4b1f5b056d8286c3e360b470f638fe42464b1f1d053a871d42c6a0a3512788757437ba1f429092c203452d234389712c259c385a16669312c7cfc385a15be9512c5fbc385a081e9112c7b1c7dc13c258f8e829d438ea0ad511744e096170615429412c7d6c45922025850d853c449412fc58a0087c74614209a90ed487d6c11b614db050d8786c2a36095b0ffd8741c2d36085b0b038246c37f616d110628590429e216350bd08282428ea0b8d056a8c31643d21fcc9062c6ec440920a0897a2c2de43df21df909fc87a54132a1f150e4a8719c4a893545852c876f24a8b1c3f044784fbc43093145858d8231a428b1ec50562858dc393e264585978e916394617b10e8982a142e8e2c458f0d84eea688b171d058986f4415e616f30a39829cc10960a2b0435854ac2cea1f750a7a82b743c06179d0fc985c6415061e330a3c4861642b2154d16ec874dc78723291151c874344e3222a1171c84fd4148627049c42c7e4c41d2179c9842c5ef42f39208589dc858527e0b16a30be94bc1612ca15651ba449c163d523719048482c4c2e2615b30f62850fc127e1def0a3387e5c147e17cf04a782ddc3d3e0a911e4c8bde452322f390de882bcc2de609f30a39829cc2ae6090b05158772c2a561ecb0b3a8cbe42a3a166d05b6875b42b121f9304b287f4c2c5216150ba9829c4114a160914dc852ba65f3080105898207429ea1f750f018580c3f2608d50ef68700478f12f798400824241626175105a88fe6478f2147305798732c75d20a610b40871cc2ce60a730f39826ac381613ed0ac4878cc44f30aa50b0a4f1e6100209090589821cc10161eab0b408562427da0a610552878cc75d2161504f9855cc3d953db99d748b6e63c7235b98b79896e614e6178a9cdcc5f643a7129b98aad85a8c43731e1b0ae385f4a5d73171d0589857f43bfa1bfd0fa782a4437a20af30b79851cc14e6084b0bc5821e42dca1d38979cc20042b5617ab0a39855cc10e609f30de885f44112208610b404e4e612120b130b12878942c293e3985b485e725c73221116b4898e652c22a410e0d4a8e63a7e092d0fef488e63ad208d49e1cc531c482229909a1cc203450712439859b824b4136d28398f8e829d438ea1cd511744bf662ea60aa30fb685f4a77b314ed0be94af662ca213c899ecc75a42d0123d98552852443a712dd98a00854242a621d310b9882e24109217e70f8e85c4c3fda1e0904ad8556c16b6175b050d8786c16361f1b050385c1c100e0b070e7d8531c65221dd704968715c50b23b89056a87574146a1bcd0fe685ccc2fd921598a008542468b215310b2b870b42c5a1c570bf38775c4c921e089a2cce16448b3162d041f4e16660b2083e942cc20344f5130598e168dc643fbd3f998400824242ea20b511f4c851cc10e6080b0b408562414c20b6d1d7485474633309f30ab985eaa7d330801048482bcc2b561fd10a8e8298416da29009e4cc20042bd613eb0a39879cc15e616730de887f4416a232189b8ccec643a7d2719958c85002763322190e9b4ac663ef61cfb050d82c6c38361f5b05ad8e4666d1230c8948cc200410161c0b0a39879cc15e616730be88a86610c23219853085a0244332dc913248e0642801341984b182aca48332f8104634e0664a9230c8940cc6ec43c113019985489fa42fad3fe98a0085b842ec2164093f4cf38428013be998508afa66d12296099f4c7c7459d22d689ef4c731c2c8e3a809af4c201c160e3b889cf4c4f6453d31de90eae4c7a6107a1d5c90f4c26f43ab93ee9851d8786c3e7536e9900489aa427b13ae98548853e43fa132e98e628598a45d30a350eae4f3a639221fd09674c53ec15f6151b0f8d8591c12763a089074c700c37860ad297b4ce1a42c8d37698fb18260c15653b698f5282b4a56d308010b8e821543c193d699fa4820fa5ad30b2d053a85004165a3a6894b4c7dec29f60a1b0a8d8731c2c8e28689334c29d474d331890b6a8590264d3151b0a7d489a62fa21fd105a8852443e223b009c34c546c2c7528698fa18c9042e85206985ad878227f5314f919e44bea6175217910a1849ea629aa0a749dd4c75742fd2164099d4c2c4c3d6609b30fc94b6a62a121c3b0f1d8286c16361f5b05ad8c2842a92) (ReplayFast.packedGroup 6 0x16289941c5c74113a1f6911fe4b20e1212171d05898cbf410c20a611fee821cc38e616730eb9851cc14e61e7305b982bcc2be6148b0f2587d2c399615cb0495856ac3ad60aeb0e798222c2c5613eb053586f442cea1f510e84870a4285216b10a8e858543ada1f9304d28fbf453fa089d11fec51f4284614d90b8287f8c170a1e9894fec7ffc11aa0903047a4fbf62e3a1f5910be878142f3a0ba30ff14cbf61002171d0fe882bcc2de61ef30a39829cc3ce608730515821ac2a5614eb054587bac2cea37bd10be85e742f7a16d90a4c85a042ed22e7c90bec5c742dba370c973ec20042e3a0b130474873042f3a17bd0b6c85cf43fc61d230469875b415e9307d95de8eaf240fb179d0bde8bef6293216d89bdec5c74767a3bbd994e8c4f2577b171d05898530c2d861ccf09d78af74152208a5114e8741475d21e4b1b5ecfbd47fb926bd854888af2757b094f0548852bc457b09090452855a4453a3ae90de8821847fba1c731126829cc28521cf30fa84ecf63fa234f50f6c4ccf649ea16d8919ec550c2a063c60969ec51f43db1353d8bd0875e43d36151b055d4c4f628fa179c909ec780c2d4a1d38971ec2e343f99363d8400824242c620a170f0b82c5c2ad229dc961ec50043f8208210f424e0f62e261d130a8987c8c70413fdd950c820025fbb1c0505424df7676da1bd093eec7e3c2ad21ece95eec83b4399d33dd8b97855a42c9d3ddd857986f425bbb171d0589857f427fa177494eec200412120a310f188545c3c2e0b170f8b8e654114a27cd0a824f37610020861046c854842fa138dd8400824242e3a08730405821ac2d0215890bce821843aa214991e7a4f5762a1217130ba982b8c154617d30a76855243ee214090ac687f324cbb1f7b0e7d8286c16361c1b0fad82d6c61422b9c922ec706c12360a1b0a8d8256c29b62f9d9850858226f3b1d830ba949e76291e092d0bc74ae76280215090b04878243ee214f10aa4826c42c81299d8e2b824b43bad219d85a38d38478712e9d8a00854242a62173105c48d7a2653b271d0b8e48a7615e616f30a39829cc1316178b1b8e4a276114a3f1c984ec229415223f1d94da86f425e3b0a911edc4dc762fb21e38938ec7b642a7a08d8958ec4fac6751331d8a1284f6476422d1d98a2878ea6a3b08b10a6449476280208a10e50875e2623b1e1904dc484762e3a0b130fff82db43922151d0b3a87dd429ea0add0481823543e261c2d09f64a07614360886980ec2004121215ab0bd5851cc2ae608730405827cc2d0215890b8887f426bdb08010439857ac2d0233a9044882c7463321fd09b76cc844168d26ed850d87dea75db1fd10be882244782922ed8a39857ac67512ced8b148d3b63aca1f929276c73e429f20a0e9476c7a3c2ad209ae9076c763c2ad213ae97b6c54243c521d290eca4edb64c82084a95b6c7c742e2608a30b918d2025adb16ed04a64d5b62a12216d04a687b2439921d9490b6c542415921dc90eca4d9b612461d049336c5c4c3a2615131c7085c8c16661c870ba9891b62a3616c69c36c744c71c21ca304518221c14361bdb0e1d8246427b12bad8f68892b4475b31ad1ed6c2d1c118e0a1b058d8706c110e2acc98d6c7c742e2615131c7082ccc397a08870a438286c3c361c3b0a238e804170524ad9d968221c14361bdb0e1d82d1c27b21d130e518ce32765b1f1d0ff68e3843e8e08c70a8d82c6c3bf616470f1d873ec27b22009162485af43aba17dd17da4a8b62e3a0b130a618730c2d86092f0fb784ebc399e0a650462822943f0a1d0513e6c752c28e61e4a95e6c202c2b1133cd848482c4c2ce61e730e0584fac2b121f930a528799444993ecd8a84871c43b121ec90e648f142559b1e3b1b744cb36112215550b3087f44158216f3053985dca519b1f1d11a685d1c118e1e1b058d87e1c3c762b4d8a4185f7427b1234d8e898544c4dca27e1045185b8c29061f990fc3880243c360a3a9b26c27cc536a157304d98c9363d9616149126c21cc2ce614730f398732c27d63b349426c220c2a861c470b238286c2a361c1b0443858ec6dd1338d845182462471b17dd048c4f636280214870b438786c3e361cbb0b8d8e2342c813e8d8ff687d0c387a0ad505064ea36173617db0f9d8d232451b1d9b0ded85cec691b0a51115a4923664d216469c46c50042af21ea104bc482363f3614bb0e68855e26e1b15dd047a49c361002156916c082e2c2f1614730539821cc39161681043087c6411b1210d8f8e8228c2baa1d030bee82c0c3a2617470f0d8526c17361e510a10490362e761f3b1406c286c3c3608870ba38e3825feb35751dfa8579c50a93bf58b1f8c7d257eb14210fc684f2247eb148b0e45851cc14e61c4b04a58a7d6100a1d0498fac719c79a921f58b408fbd628e60872977ac7b3428e936f58a72855e24deb1cc715328286c168e27e0917ac558c2ea53cf58be88236469eb1ef3127ac79cc151538f58af58f26428e6089105798f0542fa137758f8e85e6473d13b758e6385b1c1436151b05a38721c4dc935758f4a8719c466939758f8e8744c2a263ee104518731c3aba0a1b04de870ec40113275950a8757244eb171d0e95821ac2c1a179d0dea88d0250eb20c111704c1d63f263e510ad54fed62a1a164c97dac28343e8537b58f8e899943ab93bb58ac187962576b1d190532892d2476b1f1d0aa18260c3aba08a30f6a870f2536b0b130579827cc28e615730af587b2c67521f930f3285852456b1f1d055c87ae42fba1e18925ac22942ad208d9185ac522c151614730f39857ac2d963b3599d485852566b094b05398722a466b1f1d0b898a1545f4a30a10fad8536c15b60a1b0a8d87c6c388e1c870f638fb842ffa1ffd0aa14f0d63ffe1dff05738747c39fe2fa517ea8f3547daa30a097eac50042e2615950ed986ecc2ea61cc70b6387b1c1436151b0f8d8256c12360adb1c8c4fb5629b60adb0a8d87c6c390e2224956ac221c7a120a1b1a044f35665122218966ac7ffc397e1efd0a474e3563ffe16170f7e8735a41ab))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1d0a2a871542f4e1d9f0a3a87dec39f60a1b058d87d6c16b630a11dedc78242c121db1186848f6e280231db0af385afc159e2f6b1a2d84f6263b714010a8485c4c6cb609110a888744429ce1d270b938ad6c5eb61c3b051d8286c3c3614bb0e6387cec42b52f5b8f8e8802427b21d9914f44ad6e2e2608870a438721c14361e1b0a8d85cec397616c710adcda542ea61d831b7a4d96e2802265d17b58802427b2245b0a5f8233c68b715e91ccd4916e28023b9b0fc787f3c2bd22ec90b208f0945f8a26389dcdc50043e3a1d991d008553c5d921d5d0bf48e66e2c82299b8e0d8246c1436151b04ad8536c77d1269b8a0087c7438820a41046b8275c38ae16170e8b820946b4a095b0aad82d6c14361e1b058d8221c5d3a1e3b056a880245a371d990eae4d46e5a56251b848482c4c152208a50de882bcc2de609f3114e851cc14e615730e748202c13160a2b0af585e2c3b96152b0f6585f642cea213d046a858543eea1f9305b6875942b112deb8fff8219c2f2e169f0ebb8777c2bbe1bdf0f8782b7c379e15ef0f6f854dc27f2082517b58e80427b21e4f04b48c3ae152208a5114e86f425ed71c3b0f1d8b6a414360b1b0ed48706c3eb6316a96b5c5c746696089d1d658a1ac29bd316b85ad8ae7242d71f1d0e0d8246c2e360a1b0a8d87c6c388e16c70b438b80471c9346b8f5d85eec280a1e449435c81ac7d96348a9035c74dc6f562fab8fff878fa6f571c3f09f78f4ac6956352b05488229475d20af30b79851cc14e61c4b0515877cc12961dcb0a95820142cea08d5058287dd416da16b09a55c50042a121d3105988585c112e1d17041285f8413320b651ad2879145626095a9e95cf72c5a5708571a95c719c111e08250bf084fe4107e3e2b8f8e8267c7f963ef3042e8517414ba1fdf0be78253c7402242b8f1d8b6a416361da90ed8881a27f9714010f8e891747b2616690a008253c2bd216409ee5c229475d216f314da829cc3ada1e03040d82b4a7d9713bd106587f8c28c62a8a9d65c242415d61eeb0a39879cc10161ef30fe885f44392230cb8ea88562241971fff05738735c3a3e097f0ac782bf44aa5334b8400824242e3a1fff1239851cc15e615f30f258732c15d61fd10be88eba4392215210ea8824842d6215890a058702c14160a730f3982dcc16960a4b0e3585fac2f3a0b5d1df9820142e0a09690a6e87f8c3b46308b1a458f42c55160ae70e6b8747c12fe25529545c27f43a1e168f04938585c5ea5348b8fff85f5c2a6e09fd055b4c22e3a6e1fff1e858842c15ce1cd70e8f825fc377e310b0bb74f42e10ce1797056f857bc3dbe1c6f1885c73c473a5210b89f78223c27f208250bf084f6438761e3b050d82c6c3eb60b5b1ad2870fc38ce367318508cb943cde179f0e7b8835277e7171d12f985854160a1f050ec2853743fc525f3858985b94394a1c450fd187e4a7de714010b1f854fc3fbe17cf0bbb8267c129e2f731f4a8e8043b9a14750e1d85b5414361c1b0b204bdce3e3a163f0a9f87f7c2f9e177704cf8253c5d923a010eae870ec3b320a350ac18286c3b0e1dbc9b39c5c74100a170504b4853743fc61da31ae9873c414dd2473848485c743ee6080b048587c2c389613cb0515821ac2bd6179d05ae8dacc3aa216750ac482db439221fd10b79829cc2a563b329b59c5c742fa216f30f79827cc14e61e730ab9877cc1296152b0f7587b2c106a1675199982db439223b338fba82b7429e93333848485c742b1216b1198982014153217050f90825a429ba1ce9053887f8c3b46223309f78d74a446715090b8987ffc28da1c6d04bf85a3c2e9e15bf0e17855bc3dbe17cd04fc826642b8a09fd050388a4c13b135d38e338215c73a71d3710e98f14c107d21d38f8e8954c5ea6169f0ebb8577c37be1f0f0de7871bc104a1d7d04cc82d943aba0b450a438786c3f752f5384fe85c3c131e0b8f0edb89e74121e2a291740877145d9125538f8e87ffc3bfe1bf70aaf873fc2b1e1cbf0eef820942fc2177d1129cbb243ab93c538fff8c14c2b1e1ddf0a67827e47b25305397c987be43bf21f8e97c9cee4c2c1e3d930de74ee4e7d263d930b87876dc79253d93841285f8427b22da90f1d876a416360b5b0b044fa4e3e1e1c6f041282d9413320b451d898276245270a1b0e1d4f24e69262c938bf08223a6927094f0b1f854fc111e0a6f04128e80416ca099905a28ec4e38762b13850d85eea66270b130b32859c42c2a16290e528d342722708010b408558410e6147304794b84e2ab21ec5183e850e4127e32138b8e8b20c11221c911d618de8c72c61f69137188f8c2fa20af30f79851cc3ce6086b0545881f247c70801048485c742a421d510ac48202c381614730f398522c38d633149371c20041212171d0b40821cc38e61d730a39829cc16e60af30a458732c15d61cf3053585f443ea2179d0a1485ef42c2a16d90f0285cf43fc53963840085c74634617d117d185a0410e61c730eb9851cc14e60b730af98522c3c960aeb0445829ac2d62329d1fd1cca0c2f392fa396d1824226f470801048489f0c2d023aa318d185f445b473cdd0ea88522c2b1229a38a398202a63470af30f79851cc3ce638dd05458b4f275470801048485c7416263c23148c85f442b120af30b7987bcc28e60a730f398242c14561ceb0585854ac15161eeb0b3a87ba4113a147d04ee85b742bba16d90ff185dd43e320b210b3182074386616289e11c2004121215210ea885624101614730e858522c3dd2147d0b6c49f0e121208730b39851cc3ce60af30fa58732c2b561c0b0be885624385214290a8e858543ada09a49d61c242410c23fdd04e8821cc38e6167304b9875cc523214730539879cc2ae60b730ac4857cc29161e4b0e6582bac2fe6150b044586f2c2cd613eb0b25829ac2d6214350a5785c74162632830bce85ef45b060b591bc187f8c28c60ba3040287e4c394a0b049bc1c2c4c2bc61e050fe1822f42c2a16330fc94b60e2e3a0b130a6c822642e7a08050eb887f8c2a0a1fc30b7287e4c3bda) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1d0fff856bc375e1daf0f9787edc165e08a7055785c5c286e1caf0f678783c3d5e08af09fc8209413fa17e117648fa545ed621af100484f642fd22d1a9db7cd23c3c8228cf0e1f8beac29be2faf0e9b495be280215090f8e85c4c3fda0ad50eae8560c3b7a1d790fb185a8429a217530bf6855243e061bcd0a768550c3b1a21b905234bebe406e269b04478209427de34bb0bbb854fc2c7e083f0e33899745ed61fdf10d7c50045d922c491ccd4dabe3e3a0a350f5a87b343aba2f7b041e85932595f15090f8e851d415aa0b8d0eae87f34379a158304de87ca43af13b2f8b898256c388e3be905048550c11b60adb05c687c0c3c361f1b0b0387b1c606e1fcc9317c7b1c3e360ada9517c550c7a2a14089117c54243ef61cfb050d82c6c3eb60b5b0aa4876c428113fcf8a2c8560c6a7937cf8a8485c4c110e14870e438286c3c36151b0ecd8256c37b6173b0fbd8581c29b616c70a04851d43b620ad505c68552414a21e190de6826e437da26069467c50042a121f1d0b898d22c542e27571e87827f411fa157d0e8785c3c131e0b8f0edb8723c4f3a160f04938585c3aba08870a438721c2d0e0a1b0f0d8546c3e36095b0fbd8271c3bb616070ea38536c2d8e171b18508b8044fd216411764853c42c6a17150ee2850243b6215490a688bf8415c617530fe685e34171a158d043a8710c2fa5348f84008dbdc722616810439851cc15e63ae91c878d22c542e27571e87827f4111d3d0f8f87857bc54ae1f6114eb4e43e5dee300f043385e5c2d3e1d770aef86f7c3e1e0adf0de7857bc3dbe15370f2784fe4104a383713fd4c03e387e1401044784fe4406e1d37134d8209427de38b70e3387e041082094f0b1f854fc107e2f6b1d0085f3a5def1fff1a7b4dbde3ffe1c211dab84f0c3f862fd7129b883dc69ef097f055b8563c3bbe17e11d03483de706e3e77043385e5c2d3e1d770aef86f7c3e1e0adf0de7857bc3dbe15370f2784fe4104a27fa9f3bc50043e3a1c3f1a5b890e4104e17e70beb820dc414a16370deb824dc396e1eb70feb84fe47e0e2e870b2085b545e4e13d90e1d828ec2c76093b050d8786c2a361f1b04438731c130e1dfb0b2382bec5c021475051a8757416063e8c9a5bc9a6c111e38b78a008542427f20825115d8269c2cee1eef048f8227c2f1217ef0ee78207c46ce0a4e929bc242416260a9104528fd5c15e609f30a39855cc101615eb0f6585eac3f2616150f19875946e413837901b8537a506f1dbd181bc7d8c2ea5203784478ff5e2fc21d3697ebcd22c542e2757166b8a75c13fa170f04c782e3c3b6e09270b0b8a8a253af14010f8e8219c2f2e169f0ebb8577c37be1f0f0ebe853f43dc23800966bc855c152208a51fab8a6d4551615ef152b4fd5e10021fd1051086f424eaf1fff18ab4ed5e10021fff16b587e841442251b160b8d22c542e215718abc832c3bbd21579b2b857bc13fa1d0e9b2bca95c13fa2f9705074a95e3e3a08670bcb85a7c3aee15df0def87c3c39be1d7d0412853f444a52f978a00854243e3a171304fe823f42afa170f04c782e3c3b6e1c8f13ce8583c124e16170eae8221c290e1c870b438bb2414361e1b0a8d87c6c152a1695048a85c5412b616db0ffd8251c278e14db0b6385c6c2c8216d50dd8850243ee215490fc884f2429da09a30ba9859343b0609cd14504a85e3ffe097f0b47827f43dbd2c178a00854242e262deb1f73821b438da17670eab827dc38be167f0bbf85a3c116e1f3f0e1785d3c2df208251d00870ec77ca0a3a9f73ce81c55ce22e70f778d46c126d2ae790528207c6a3522e78a008542458ce09a70b4b859dc123e089f0bc485fbc3b9e16370e878293c15f2082511b3ce80438760a3b0f1d824ec14361e1b058d87c6c383613fb04438201c160e0b5b057d85904418a3c249633c50043e3a17131a8d890e4104e17e70beb820dc37ae1cb70f5b87f5c2df23f071743859042daa2f271d00870ec1476163b049d8286c3c36151b0f8d8221c398e09870efd8591c15f62e010a3a828d43aba0b03155d8fa325e4f0a950b4a85c54638e08870a438721c14361e1b0a8d8226c3876173b0fbd87fec3a0e1c4704a38776c29b616c70aec851d4430e0b030a0085c4c3fda1f030ba98268c778e0ab90ee087e445ad93bc78a8487fb438f208b90a1087ec42a9216ed17f087b34289931c78f8e85c4c470e0a1b0fad8576c27f61d870e638c31c3aba0a350ac1876643b7a25e517034c31e2e260b031ea3857641476163b0f0d8546c130e16471d5d4f51e2802171318238550c148e16470f0d8546c3e76080705838261c29f609b90b5c870f4784a1dc10fc8871e4154625150ba94c11e2e261d83053c85d4c2d720aa3045d870f42a36158691c3c7c743876173b0e23857643b321d5d05818861e2a860a790b5c4ba1e3836091b0b8d8286c2a361f1b0e1d857ec3d0e1c470b6385a1c2bb22e010ecc8bdea7e0f14010b898f4042bd20a350ac1876642c8225e50b0d8246c3c36151b05c385b1c3b7a2e011703c7d8c6c0f15431303c7c0c2ea53a078fff877fc15ce1cd70dfb8747c2abe1cff055b8563c377e1e2f0a67820942df227fb97b58e80277f71f1d0a108526c39361e1b0a8d823ec1176147504dc828d4628121fb8f8e85c4c10321d5d051a8560c4bca15430f8185ce42ea6208d0df68dda271f7164d0e268574c134520fb840c88ba428e92f7b8f8e85c4c3aba216b05818caec7d19237b855185d4a7af71bb10b6a85084281214750fc887b347711217b8a008fa545d922d9511928beec54f70a1b04ad87fec3a0e3be914b08536c3b52151b048d86fec418a164097ddc50043e3a17130e0d87d6c398e164118508efa42daa20d10aad851d43c360a3504c38757410320b031d5dc70f455771543195dc2a8c6f3922bb89fc82094497634bb951d85e7a49771401189d8cb9412ce1d4f041784efc39ee1fbf1d00870ec3c760a1b058d8706c3eb60b5b0b208c2845031313b8a0087c7447b616690b13823dc485613d8951dc50042a12) (ReplayFast.packedGroup 6 0x66118a8d9b7828c231fed3ef08221cd4230a1b2508c57ec14197211857985bcc28e60a7304c585e2c73716c11840085c7475d20a91057985bcc3de614730539879cc10e6098b0515821ac2f16152b054585f642cea15390e9c885f411ea1d690ef285e742e6a2fbd0b4058f8638fa56c0a1f0c70943a257de18b898709471816de18efd828329bc327e90e0d8246c2e360a1b0a8d87c6c388e16c70b438b8044f0217430bfa84ed4a84272e0a770c7c74398e16c7050d8546c388e1c8710c085d0a95c3246d17005cb86100209090a1f9e38438220a110f088299c3ba21e6d3270c5bcc6c8214f4bc70d3c84f0c20a1509f2873e429f25d61164985f5c61521c1b048d85c6c1436151b0f8d8711c168e16c70b4389e04b0c21e9f0fef82ddcdcc15d61bf30890e42fae30a90a128706c1236171b1d108286c2a361f1b28b0c2d1c2d8e16872c305f9862fc262a113ce5b9863cda0b1d0ad5876ac28e60a730435857ac10360a370b5b852dc2e3a0b130b89826dc3fae1f0310b585d4c147a1fd31c425e1867fae6860ac30c50945a5168618fef981843f2e1e6d2fd058186125a1d373150874fabf430b770f4f828fc121265a13150877bc127e088f0e9f856cc163a15ab0bd58bce428e6157304058d7b413e61d5113f259686127e1def044796686cd4269a18f59826cc2bca17e50a0a8cea42bd61473057993a863fa208910e489b302cd430b1d0ad5928845e7214730ea88d7b2e54314730a7954a8638461ee8b150c9fa4384a1c1b048d85c6c74420a1b0a8d87c6c168e16c70b439ae02d14308870e438286c2a360b470b638e0f2fe4313dd0eae57c864fd21c251be853c86280215090ff685acc3f660b150a4a856542f662e010bc18731c158e16c70f638286c3c36151b0f8d85b6c3a0e1cbb048d82b6c15da251d13f48c2a42c8224390f6085b04279215490de487e5cf6824a21058e879b43fbd4a218484856ac2f5614730ab98202c13e61fd10e48828dc2b115421bde08711c14361c1b13f4874dad04308010484821ac38d60a6b0a39879cc16e60af30e05875cc2fa215890ea885a02f7835b410e9b56f06140e6bc1850d82d1a9783148b0f358ca742cfa1ed8a1e0c6fb43b063418aee0c5e742cfa086b0a39879aaab8308a5049c597062b121f9304d2967063aca1614b4e0c22443fa149c1848482bcc2de6147305398202c2a561589047a87d242ee956c18fb487b62cd831d6d1a7685622f5831f693160823642b0a0804b960c5094525230a8b160c5c743ed21d050fae87b62d9830801048482c4c3f26224d0af585fac2d02147305b982bcc141630cb0be8503062e3a3bbd0f6c57d063ada0ad2b7a0c2bcc28e61eab09f655d061002171d0e348c7faf6831cf9044756d063e3a17130ff685f8411c227e909f08706c2c36091b0e8d85c6c14361e1b0a8d82c6c3e36095b0a3d879ec3ff61d070bc38251c168e085b0a1d872ec2c0e0b8709e38536c3a7616c70bfd85a1c61422e0113c085d0c27ea15b539c085434d70257810ba985394ff0216ed0ed8885b42c9a17c509ee8268aff031f1d0a268713427ba17b104d155e062e261dd304e985132f7031fc30e5282b4ad7031c25169452e0639f20a8eb9c0c7c742e2675010ba987f4c29ca38ff1fdf87d143b8a17f10e128b77c147a1f9d1bb48268c3dda094d0b3691204382a0a1509f2854742b561dab0a39829cc10d615eb040d9920439f2171d05898543c161e0a8f0bc787a3c3b1e3884b240c73e42b6d4481b040851dc15ee15f70a07856cc3d527e00b040c50fcbe0140818b4085da411b15f018f5494c049e0309090589858943c4a149f0ad9854742c2a4b018fd582dcc13955301a18098c062b661d3ea180c5c74fc02099d0fb382d5c6efd75018a8487c742e2615030ee98274c3e061d5d04a687f643b62365f17ef5f806100209090b8e87c742e2617530a728e3fc7f7e1f450ee285fc4384a2ddf051e87e746ed21f6304d187bb43b7a094d0a8c859b42a3a15ab0ed582eac2f5614730539879cc2ae61f0b04358252c2a560a8b0f75827cc2fa20a1118ff8dbfc172a1f950bba4c7fe1002171d0a34823642b6d36ff8400824242e3a377f05188285c15ae1d010aeb8fe8c162d38ff8a8485f142f621d950e048769461a1377f8400824242a121f1d1fdf877142fe22ddf0fce8dda413461eed0df6825342a92166d0ea4854742b5617ab0a39855cc10e6080b04f9891fe2b1217d10fe88c1fe3aa208910b404fefe3e3a1d9519df84f741606356d0a324cefe3e3a1d5d0a4187ce45fbd35bf9d2a85b1a4b7f0a1b0e0d4e6fe2d8229bf8e04852842c8121bf8f3a877d27d7f14010b89872841142251d0f3c8760c3fb21fa50ba94b2fe394208a10f3c492fe2b1a1df49c5fc7d842c8128bf8b8987d6c398e30a11df485d4c3ab614e5159fc546c2af61d94919fc7c6c3d8d3d3f90c085c4c3a0615430ec18bf62527f09351fe74c4fe14120a950a044f8fe2daa1bb10a3a829d4281239df102487b342c9a1c4d0a768268a487f1d7904bc873443fb21f7105818a8ba5fbf15090f8e825e42af209bd0e6887ca43ee2082c96efc85ac3cb225df8fec825e273bf15090f8e86ec428121ecd1dc485934389a083d0ae48afd265bf140116ca8a9ec280215090f8e85c4c38361f5b0e638590461423be90b6a86ec441a2155b0ead851d43c36151b051a8201c2af61d5d119e8760c4ec217529b2fc23942a91265f8b8987fb412b617870e238ecbc14123be90b048550c29060b8d046d826a410a61e1b0b0387c1c2fda1bcc99cfc7c742e261f7b047d873ec4cba0a1b0f0d82c6c152a1695048a85c543b8a1c1b0fcd87d6c2bb6083b0a9d852ec140e08870aa38731c3b8e149b0ae382d6c523e16350a78888bc29a23fcf17f0875742ea615031eae4a47e280215090b2085b54376214090fb8873442a92341f0fec887ec3f2214209a0fc79e4776a208c9c0fca1643ef6265d050d85a54110e21249bf7c20944cb927ef84ba8b84c7bde16c5049f8edba7bdf)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d1cb994c5c74162614c30e618204afa53156d04b69fdc2da531575058e534a6100250510be8964a43fa145298f8985a0af253156d1a20564a63a427a28b494c25542d6949298eae9c4a6110e1c87050d8546c388e16c7170082d0a9c531ebb0bdd82d142e8a09c50a025e8a63e821680ad14c7d2416396a298edd87a1294531f1d0b8982c0c3e061d5d04438721c1436151b0f3d85b1c5c0238a10ba95e0a674aa1d5cac14c54243eb6365f3814c50043836153b0a5d9ff262c821fd91c465bf262a7614bb0fec855e2af9315090ad482ea42a917bc9840086fd4d4a16bc984e082ae2979346c90a005cf2616520ab2a9e4c7aec2f76140504a25f72611f21569194e5b7262a9208650ba95d726294a0b6d0b48853228b9315490ba98258c37da0ab2a4e4c2704137171c98ad59e3c4c3931473043550726100a1504bf64c7b142fad5ec98f4582dcc38554ec98a00855143a8a0b652364c72842cb17ac98dfa8537ab5931da5043887a1295930aeb34f887baaa5930b130f3682c742b560bab0a39879cc2bd61eeb0a098704c174658c98be187e4ad193160914728e102e19308870b438286c3e362b94bfa4c7c742e2617fd0ffe8750aee931de10df0854dace931401057088952f6931c1b048d85c6c1436151b0f8d8711c2d8e16871d40575265ed61dd8b6a4c20041212171d05899adc42a9a54490f808220438220a110ee882bcc2de61ef304f9851cc14e61e730ab9821ac2bd614eb041587bac2f566251058e874742f3a1e6d0eb686ef43f2614332a8455126100209090b8e977c429021c810e8085c24d3121d1d0ad582eac2f5614730f39855cc29e6098b0425821ac10561eeb04f99894475d2179d0dec86ef4156a1f3d059e874f428261fe50f7285f442f721f50b4c4c5c7416265489058e856ac3b560bab0a39829cc3ce61eab0435853ac10561eeb312885e74377a0ab50b5a82cf43caa14130bf184fb42d8a1f130e91552262e3a1e6d0eb69b82412aa15753b8486ef42f3a086b0a35851cc14e60af30e7990ac2ee13171d288482ad4e612179d0a35829cc37961c34b984c5c74167a65090b7987bcc14e61e730a7587bacaa1364f10a09594263fa21dd10ff287de428261f51395082baaa213082b34a8879cc3fca1ef30fe85b8262e3a0b1323f885ad4d2a217cb0fe5820ac28561fe50f72873143d8a16c50a39829cc3ce615730a7987c2c1316084b0af5853ac3de609eb0fc98eba42fa21433051986f643ea217e30bdc8748c113a1698a3f8c5c74377a087d0bce821ac28d61473053985f2c37967770aef8c20042e3a41912f7882e542f2a08b50be5820acd3e314730f3982eac163a1d1d20f8c2db43ada7f70af78c5c7416ee78f1058e874743cda0b6d0eb69fdc428e617cb047582bacc4a2179d0dde85ad4156a1555059e92544c9e317e32278c5b143a4578f1840085c742b560bab0a39879cc10e6082b23285fdc612120b130405857ac59a177718e1a822d2aee309090fe885f4439221c290ac45adc6a6e246d134b884f5aa6e308010b8e85c043e0208810f3396344d9a262510bce9f144377a1e550b5a5a5c6100209090b8e82c4c3ffe46d10540821a428d21c6905348289c3fce14170e3b879dc2dee1df709fb87fdc3c020b01054e87a7429ee58d131a8856ac3b560bab0bd5851cc14e61e730ab9853cc37e6080b0515874ac2956176b0af58506c3be6094b0a9587cac16d6081b054587bac13e63ae909db877e4b46213bd053e856dc104a4ab13358879b416da1d6d0b06856243f261d650bd1824cc119a17c90f4187de42fa166b1ac989fcc43caa0b350b069b2c2956309090af685624392242b18fe8877443ef21f50b658c24241626174d0fa68718c2f4609e304b885f243f2617d10ee884f943aea0ad2bf98c2c4c3ffe16750bba87dd42806090305888234c39a608130e828718c2f6e08770ad2827a41372173b0f9d8286c3c361c1b051d9144459515931848487f942d8a13e30df187f442fa21c910558856242bda17c90e6682334166a168d0b06568c612120b130b5a879543eee160d38e8980c43fca1de50fe885f4439221d750ac4857b42f9208cd0bd18778c15a61f92b018c2c4c2e2614130e0982b6438c617a309e1856dc10ee1f93041287d4c3f8617b70bd88569413d21e850edd84eec14361e1b0fad8731c12f630a1170085d4c93a31f650eca5c74612120b1305b6875b42aea3f490ac487e4c3ba217c90bd1823328da308010b8e93d4439020a572c6898944d9a2179d0dde9734637aa0ab4b668c2c4c10d61c6b0a39879cc2b5613eb3fa856346162617cb0415851cc3ce615eb05d59fd46163a1d1d37a8c75b44a814f51a0c89f5441002171d05ca85e54173e08b50415879cc17566351858e8fd243a397d518b8e939443fca77910bce86ef4d2a20ab50b5a8555492a16951ae4882c4a92a308010b8e87f54167a16813f28c504c10e614730575539461002171d2828890a48ca362510bce86ef4d4a30ab50b5a87f542aaa1680b128c255410fa16b4be28c5c742f3a1bbd0dea8218c156a17cb0415851cc3ce6227505d5875b4163950518439859cc80a314730f3982bcc2b561c0b1be45de4612aa5290abc8ceba415227210a3c8c221c390e0a1b0a8d879ec29b65391985087652c72308010b8e879b43caa3951058e87e54ab2316750ad5851cc145579918e6387b1c14361f1b04ad82b6cc32330a10e045064612120b130435871ac28e61e730ad58702c27d67a91858e8747416da1d6d16685ca463fda4a10a948c2c4c2b66087d0b5a972462f96082b0a15851cc3ce615730af582eac13d60b1d0e8e8504c3ada2988b048daf042f754091965f85002fe2314010f608570412994f118b8e857ace22213eab388c50042a125d110b2087b042b821c091dc4876244de94311854889c32fa2316750bba57446280215090a5089474381208e51ce05144628021ee11c5f5644628021d610e7085902e22314730f398522c38d663e10bce578463fda3a210ba1918443e8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d5396089fa42c326f050eca938a412525704b782c54242eca08a92b82c7014105a1c850a8696c167d9a0a4cb582c5c7489f21e910b3a82ce439ea14dd111c574162e261e5304299a814d20a1d3eb282c50043e3a13e90df488aa2d20b1f1d055697fe4e58217430fa18260c4cda0b4704638286c163608870e7d8757437ba0a74b502d5d04eff25c190dec874fc2a120aad2ffc85d0c39061d83133682d1c14361f5b04438731c2a923a812dfc87e3c289e7ff98e8c85ee2bff33a2116528d8c4e25177f98bc782ab4525217d73dd48bfd2b7f315630a8982d1c2e8e1f47050d8786c2a36083b0bdd8281c110e1dc70fc38591cc5f228690fa1927e64eca1482b8fcc200412121c110b08874e2fdf3171d0af584fac28e61e730a45871ac89f216d90f6c82c9c2e323e38b97cc7b6416d27cf8b17cc6fb415e23194be7cc20042e3a1ed90b6c875a42e320b193bbc513e62ce60a8b0e3587b6416d26778b87cc20042e3a1ed90b6c875a416d208990f8c9dde6d2d2179cabbcc760c12f167798b8e965a42f397b798ded876ec2c321e84a5bcc2c4cf572556920dc9f9e4ae82148b054585a2c28e61e730ab9857ac175609eb0a098704c2f861f930a19879b412397e798fcb959e2bcf3179d0fc9871ac3ce613eaab3cc7a7ca8f166798484856ac3f56147305b98202c13965279913c85622c4f309090589828a43aca3075048e531e6562a13baba3cc5c0c2fa554798400824242e3a7fb93e8c85b64aa32173d0e0882844d2721412bfdcc20041212171d058994da42f3a1ed90b6c821ac28d61c6b0ab4851cc14e61e7305758222c289613eb0a098704c2f861f930e19820cc3f4663e90508858442a0208790f4c506e62e3a1d9d05ce85b9c15ae169d29b487b642ad263e8bd5cc5c74162652d9379c8767429860ac30b7382b5c293a169d399494da415d616eb0f7587b6428e60a730f398202c16161f2b0b6582eac3cda7b98b79cc200412124d390518824c42c0276390b75827ac14e61573058587cac2d161ed9271c879b439194d39840082424cc721c11050882804ec7269398f75879ccd8d171398b8e85e743ed209a50b0a855943cca1e98a71cc208ca54176398e098208cbcb166398b8e97d64847214730a4582bac2db214130b9e9366284730b1304398202c3a56086b0af597764b0721c13256c96322b07308010b7587bac13d60a730f39855cc3e560bab0b45824743db216d92dec85a0429324698adecc2004162608c10e60852342d1a1e0d0be189502bbb30801048485c741626156d04b6856243f261d65256c85bac3dd609eb0539879cc2ae608cb0b6585a2c2c2a1ed90b6c826943ed25ad98bb49f9a42f394ad98a0982e8c9b3152d9858985fdcae82148b0e4582a2c2d1614730539879cc2ae615eb046585b2c175609eb0a098704c2f861c23302c57d66100209090b8e82c4c172a08550eaf82404393a5e59057585bac3dd609eb0a39829cc3ce615730405857ac16161f2b0b6585a2c3db21ee90e1182a34111a17490b02825b4ad315e5985898504c382617c30e11931643dd21ed90a458722c151614730539879cc2bd608cb0b6582eacc0b14c5985898742c1616170b0a39829cc3ce615eb0565876ac299660598fc9870cc28661615048e855b4134977998aee823a4396a17210b405ee6610020909048e87234111a14c10f74852c42c0a15890514858529b3309090b8e82c4c38266f19041185f0c3846156d0bce821ac38d614730f3987d2c39961c0b09f599702ad3315892ce087e4a8d3309090b8e879b4de320aeb0b75827ac28e60a730ab9828ac10d61df30a9587cac2d1616750bce87b643ed208230aee85b7411d2168d0e7a82d2415616f198b8e82c4c28261c13041185f0c2f3a086b0e35851cc3ce615ab09f58a62412397d198b45964642ae617c304f58704aaa33171d0b6c965a42e7a7e50ac8cc2c4c2916168b0a39855cc2bd609eb0fc982e8c28256e198ec8823442c8176198b908ccf2ac3325b90e45598663fea7aa8a30cc536c15b6151b0f8d8721c3d8e5818a90cc79b4152217f53e0cd9384b83317f51d745b0662ea21588a60cc79b437ea0b1caa0cc7fd4a0a164198a8487d6c70824e28ac0ccba0450d168198a9d852ec4bbd70198a00852545c021cc70b638286c2a361dbb048d87a14cfd313b10b2051fa63836171b050d87c6c388e1687174087d0ac7d30801048485c74162653690f6c85b643ad274e90a398732c2b560aeb39948504c3826179d0be1851ac38d60a6b0539879cc16e6150b0e0584fac3ae61f930b40870cc28660b210a9085854123a1629046485622e9d308010b8e82c4c10e614ab0f55821ac2d02179d0b9082c8429861cc305618724ce65214cd0f75879cc175609090f3682474a7521d0909f654da62e3a148b0b45851cc2ae6086b04f59cca42f395569841182da4382656a90f6c565a6a2d20800b4b4c29ac2d020b730eb9545a63db216d90eb49f9a629321680af34c5c74143e0b1f1c9c8732c2d9614730f39821ac15161eeb0bce85b642e7a1412a134d87242b557c698b8e87ffcbb816c698f798574298d309090e39859cc14e61e730a258702c2b1217513834c259428f15069a49487c72c0d3090904058212c2b1209650ba8821e2ef530b130af58506c12661f92bdd4c76dc2c2e3018b5d4c55943f254ba98fff92f02e7531f650ba954ea615d616eb0a39829cc3a561df30f9593ca415621c8cb2d4c7574157a1fb4bcd4cc2a46dd159a98a2884f22d3533fdd180e526a62d8e151b048d89fa452622170bf54ca4c449e15ea98a96854dc2f8a08aebb54c79842d0156a99d2885a2acd531e470f8d8296af5532429055a934a42d694aa98bb885512e55317130e0d8246c1436151b0e2385b1c49021542ba54c74ec107154a98e238591c1436151b0e0d87d6c3ab6451115f4542a63eda3f04b054cbdac27b140a98b8e82c4c2bfa13fd047a53ca62e3a0b13056187832ce5315ed0e1a51ca62f921588bd94c7bcc175627c8b594c2c74fa52) (ReplayFast.packedGroup 6 0x667593f48c2a49f6a0b470fa38286c2a361cc70b2385d0c3e863a8113c08500c2fea1def24da981d43f2e093f051f8cea4603238f5041b581d6100209090f088299ca4321526a7dac744c2a2613c30ed19cad4388e0a1b0e639ed548aaa61b52eda82a9c28ee46b4aedac200412121c3724da91ad438220a110fb385b9c536a15d0a4dac57dc2fee30b52ba0586d6100209090518858c43c621f17058b821144f9a0b04a35ac28dc296e5ab58e1b85adc536a7fa4b95ad84d43e3952b584d385a5c8a8942b58f8e8706c2e3647e9050d87c6c388e0b470b4385d0c3a267e350a89522d62a121f1d0b899d754144a15250e9282c942d4e09a70e4b85a5c38ee1e1f0f8f8714c3ca633a91126877ac27d60a730f3982d2c149616372f1a91b543e3a1d130a899b35429f6151b0b23984d62e861f433f1ac72f4fe415e358a0087c74110e14870b438286c3c361f1b0e1d876ec3ef6094705a387eec3a8e171b053a871d43a2615130fee87af43b4615a3050287fe487aa1d0f33ea87ebc9faa164105d0876843c894fd58a008208427621484b3eac2004280209850fc285b8c3e3216350b40879042c8143d58a008802427b213e905d085902ebab1713376a99756110e1c87050d8546c388e0b470b6385d0c3e861d130a898274c65816ed58f8e9cd5414361cc7296a91b563e8e08c70a8d82c6c2c8e1cfb157854b563a2615131d909b354491a1742b66ac7c7414ea4d550e3a55356beaa1400b26ac5004110e1c8714f88edc2d1ab140139aa8286c3eb61cc718509ed54beab08c70a638dcc416361f1b0e7d85d6c7c617b558f8e85c4c3a2655550a895cd563e3a1f7b05a3829d438ea1d130a89935563fba1ebd0eae5555629461f231970515563e3a17130ab182d8c4bc149558f8287c6439621680b0aac5c742ad22bb525d485f642eba55c0bb2ac74345f561e9f048482c4cef2a0a25049287a9c152e141f0a4f82ab4bf2a4f952ffc85d0c3e86266d0a0182d1c143608870e638ea04389e0a912e0c8d6e43a715f958fd093b949f2b1c25051b5de56147e6b94abcac20042db21ed90f8c85da42d016b95baca870c42f8e1c9704ab8575c155a1be736cac7094b9ca2ff4bacad40543f421d3f0b8982ab4c52a1d670bb38755c2dee0b7f0a2992054449a17430fa194a54b52a0a1b3a8a8ff742d1d5a958e0d8221c71c224192ed254a56384a08b6b14ac2004121240950a08828442c221bc70b5385b9c902a33a90af5877ac28e60a7305c58512cb4c940958a8485c4cbc2a09a70b4b871dc3e3e14490e2988934902a73150e12858dae62b63151fee8743ac62b17430fa19d45414361c1b04439da92ea2b14010f8e870ec3ef6178709ec8776450b21c750bee85af417423d010a415785628025a152ffc85d0c4cda696505c085e049dc95a158e12850943f8a16b7040085c746752224d0af5851cc3c9608eb340a851a414d20a9d1b3685edad02b3fdd0beb52056388e25bf3232540562802150924f2854c42e620a490b2482e243bae0aad2df2870942fcd5be58b8987fb4bff217430fa1899b4168e1747050d8786c110e1cc7040382c1c50d22b6d05268774c2dd949e5b6728279c3e3e0b7f0dff82ab485ca62e52772ca4a4bff21743133682d1c118e0a1b058d82dec110e1cfb3c1258b96384a16b6a172c5adc384a5ce5949489fa2d9cb150919d48c2d42bd61deb09f586fac2fd614730539879cc2ae60b73057982e2c2b96092b0a25872ac16561d8b0f158282c2c1a76650f248252427ce0aad2cb297fe42e86266d05a38286c110e1cc71d40970643a4d59658e128209ad2cb1f1d05a38231c14360b1b05bd8221c39f61c751e1299b12eccb080104849c19438220a110ae8569962e2617430fa18720c2806087938fc82c9c2a4e1d830f8182c0c9dc21752b232c711c2c8e0a1b0a8d9a196110e14fb2ed25c196ef4a1d3f0a1295d04ff4b6fa50bfa8f3a2df4b17f534e09b302ef4b68250de49e894fb4a0887050d8711c168e17430e9f82ab427de266cbed2db6943a7d5da5933485002db4b0aad3cd285d0ced4a38e135e08706af34b16472ffc8546c3e8e1513137289f843b461faf040f879c42bda08ccbb52c54243e3a17130ba187d0c71c20b470ba387d1c118e0a1b0f0d8546c16361f5b0f5d85eec14f60b7b09fd8281c2e0e08470e638596c2fb613bb040387e1c27b6157b0e7d9e094d70a30a91ff489fa45e522b6d1d4089e042a924d250429852cc29061bdd1ab65349628021f1d0b8987fb42ea617ed05c18774c2a061cbd0b5e82af4fe2216410b0c85284b592082d0a02854343a8a5b04bd12c5c4c2ca608ff055692b142e8658251c7082d1c118e0a1b058d8706c16f61cfb24629e0969d8a1f1cac12d1f14280168258a00824242e2615890ea49c3142dee1653047f82ab4958a17433ce291f16110e1687050d87c6c12b61f7b05a385c6c3a2608b713f4829d438ea16d50426859043b420a08bce2c7c7471c20b4704638286c16361c1b05bd873ec6e9246c52762c71d463122d693362c2af42a6946c5985489fa42d1e17f52cd052b163e3a1c470b238286c2a361c1b04438551c29f61f4713f089b942a2616e30f5e871d4918b27e9045b5c3162a121f1d0b89974143a7e0aad29c287494164a1c770e299e514388e1647050d8546c383608870aa3853ec3e8e27e113728544c2dc61ebd0e3a915164fd21636bca2c5d0c3e861c830a019a914110e1687050d87c6c3ef6171b0b1b89fa414ea16550bfa872446e920af4b522ce384168e174704638286c3c360b1b0e0d85eec3f0e1e3b0e7d9ae146e9250450e879e6a4615233e924fc541163e3a6b05052786f64160625810eae8773c397a16bd0bdc825143a321faeb5c2c7c7429aa1d0332d454e162a121f1d0b898a4a4bff217430fa1899b4168e17470fa38231c14361e1b0a8d82c6c3eb61ebb053d84fec140e088704238731c2cb617db09dd8201c2af61cfb0aa48ea044f022b6d0ba982e0c6c2a13d30ee9872f42d7a0abd17b687ed438ea))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dab053998e4429d6719cba2ec50042a121ead0e5185ec477921d1305a385d1c298e0a1b0f0d87c6c3eb613fb09dd8201c2eb630a10e0485dc439e208f10aa4854342c821da5161e85932fb3b4c190f36879543b5617ab0539855cc3be61f2b04f985a3479d20ab0b8cec2c4c11a61522b0ced5d0429160a8b0a39879cc101615eb05d59dcb2cd3b140f0f6295d04b53b148b0545851cc3ce6080b0af582eacecd97c9d8e128584ab93b093f35d65b276be3a0801053e8704ca6d20aeb04f5851cc2ae608730a15933b42d01609d89f687472813b4c1919289d7b2be3b0801053e8704ca6d216d904f585c842ae6142b055a5ac762a361f46a58ec59d4c059731d8a0a94c762bca17e519d48c2d42bd613eb0a39879cc2f961c6b220e5147610e616730a39879cc2b5613eb058e9a9b43a39411d8435871ac28e61e730ad59d87627d6561d858e8747412120b1304f6857b45c514a1d9564938a2e43b1d13052685d1c3c360806be0ec21cc3ae6147305b98522c2f960a6b220ec5c74f89a454d0b6c82ad4e03b1f3d0bce54076100268ad39f69cf34eb5a15ab05d585eac28e61e730ab9821cc105609f3356685a02e7db7f6d040054fb6eeda73cd3ad6856acc3927d6cb6f6d63b4145d4dedaa0c9e6b2ebdb1e552486557b62ad255c0b2f6c7c74287a1dd4bcf6c77e43e9e1d690f8887f446b721538b0f6c242410e616730a39879cc15e61c0b0fe88b0a42fa146ed840082a2c105616d90b9082ad2e5db1c470b238286c2a361cc70fa39b3b6395a3f90a676c20043d8a0a7d0b5a873043db178ed85329ffe2b1db3aed175c8f0542ea2155524e0583b6100268ad3fb6d50b42d0216732d3695062eedb466d3e269f5b4d6da080b29b6911b2d6db766d34b6857aca6db15550a3985f2c2d697d6d8b8e856ac175614730f39821cc1056456dbde485ad412aa179cb4b6c2004ecda15eb09f5851cc3ce6148b0be5859cce4da1680bb36c2424162633a93d48519b638d641912d36c79cc56396a6d848488b441625726d840085c742d6a0ab50fea85c842db21cd90a0a857748322179ca236c20042e3a080b0e05851cc3ce6148b0be5859cc38d616813e2685ad4156a1fd50b9095b328f5b17550b5a5eeb62f3a17550b405aeb6ad5a08730b39851cc3ce615ab09f59d6b4a8320a3f19d45d6b612120b1305d685eb43c3979ad840082c4c3b261eff0ad987b1414fa6619121491ab43de60ab53b0c85a02ad5b4c2d3a569a2b28d5b0801215687f44767a1ef30e60879cc105616b4a156c20042e821f410f6c97b242d6974adb4e085bcc14e6152b044885554815168adb3969cf34f89a086b0e35851cc3ce615ab0e0584facee5b33a93d9482c72ce5b0801048482c4caa5a0bad0bd687874175617ab0f39855cc105609f30b5a87d043fa1552d840085c748c5a1415330c890a415e61ef3310682ad428e61e730baa8730410d60a8b0bce87cf439b1462d84009c8b4c41a1f410e608ecf2e45b08010fe8998642e8215e50bf29b0b6616a1ed8a616c2004d05a1680aa16dff348d9a14730435857acb399682da6e69cf34147e7fcca816c2c143dd1602d8e4882db429e97fcd84849f13410d61c6b3410851cc3ce60af30ad584fac3fa233a92d145cf3612120b1305d685eb428fe1e1d21349f1329b9b46cd0a39821ac2bd6143f051f967361002171d19d49986448521ef3310682ad43ce617210fea82a2cad9b179d0aee873628d9b0801057985f2cd59b17d10e9082ad2e59b1ef90efc8573ca19a1c4ebe66c26b4e19a27e90e0d8246c2e360a1b0a8d87c6c168e16c70b439ed52e19b64d5346a543361002774d0b409c0343e22178b1d2087f42ee9b0b1905a885f4476da1bb8bda6c26b4aa195b4d8b5689fa414e94b4d8b8d8e404d7e9534d8ad985854399616cb0a39879cc10d60a8b0f75949348181454d8b8e8522c2f96694d8f6c857742d69714d840087be43bf215cf0e27913e4e5f21e730a4587bcc3f1614730be89c03410e64a4d85a885a02e49b3b150b8e549362e3a5e6904ee8704af89b640d0b8e5713610021e6d0f2a99a34e21a678d0a3985f2c2e5615ab0475822d42d6a1e1d0bea871f43a9a16810a468223439621522b3c6c5c741456086b32c685e7438fa16b50fe5870ac14e60b730a9587a2c3db216750b6e85dd2cb1b08010fde9ef2437aa1fcb0e159183414e60b730a4c854ac3d1616810f6c85d04ad1b16750fba59a362e3a470d0a39821cc3a56086b15b49c2342f3a1fbd3de487f2c38560a7305b987cac29d61e8b0a46822343db209050a915c2362e3a1c7d0b5a87f2c38560a7305b987cac3d16088d04ee87b628e1b171d0be5856ac116a16b50f0e824f438fa179d0a35829ccda1b09ab09f6534362c2a4b01058e554364fd275d4b286c7d6c2eb66190bc86c5d8c2a265f2110ce524363cda088cb886c5c7410e61d730a3982dcc2f960a6b330685e7438fa6928b306c7ef4b9a1460d8b6c97b2415695a0db5ba97fe42e863a811b76899b2c41b171d057987bcc28e61e730435820ac2d6a640d8e3e87ef42f39780d8b8e82da43db2175d049c5c0363ad21f110f1c5803616321680a006c74fcffeb09ad0e9b57fd661527df4b7fac7c4416714ff58a0085424af922fa90a18820c4dc321548b5fac706c12360a1b0a8d8711c2d8e2868befac8024ca0a13d8b6fac50047caa1f1cbafadf3d4b3ea49f50aeb8709437cd59f58ef3870943f8d49f5a8fa93e54293d51f5bf7a8503c284a49b4bf7addbd4296e09b709e296ad2edeb1c250ee287afc37fe1eff0a778cea4536a15eb0bf5851cc16e650f4be7ad03d43d7e149f0ef38575c37fe1eff19d4857ac2fd6147305b982bcca1eb15ab0505939d281eb48b5215a94ad438ce6b75333a870c4378e0a970fab87b5c96e96b75b2ea85c4a96eb33a90af585fac28e60b730579856ac14165575273a82cdaaaeb27e9273a8715a8aeb1f430e238591c6c620a1b0a8d9c4a4398e1f473daa5f9d63fa21f110a489b3029ceb1e6d0bfa95dc43c39) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa913e0c5118ed7465a0d35ba97fe43e861743133682d1c2e8e08c717d28286c3c360b1b0e6385f6c3c7617d73efa9a30ad74708010a8485c4c144a1d25059285a9c392e1c770b778707c3c3e1f1f0a248794c3a1e42230f549ef0c3fea75c305278229429f24d230fa185d0c28061c8323918598428c216810439859cc28e61e7305c58562cf1461c3b0f1d8286c1636088704638e382f1471dd909ec8546412d20b39049c8524498d217d8bf91c7c7471c21d5d046385af416361e3b0eec51c8e152257912e0c987b415e616f30a39829cc3ee6086b0bc59648c2c6d4d238e238591caa470a1b0a8d8221c2a8e71c2ac91c20042802171d2bc882ce412d214e90e7484f642d023c150bce878ec38421c990fea87c8416361641053882d6c3762313ea111c50043e3a15ef36e19da942e8608870a438286c3c361f7b05a387eec3a8e0a750e3a8544c2daa0abd0b20858d417421da1316159f0e1496154b14fa5ef0ea7860b2f0e519f7d45a3a1d12a9e1c221cd6ea0a1b059782d1c6f296dc3affc991942bdd75c39ed68744c2a2676c304438286c388e23ad0ba15c70e3e3a163b0fa3877642a2627e11372826f42dc576c3b95a8bda46dd166c38a39907c28d871c1b0b8d8286c3e361c4705a385a1c6ec962c38f2285b8a85870a1b0a8d8221c3e8e27e0a661c20042e3a7c4d31f087b64b5b216d8ac61c7a44d2f968c38f8e8cc746712238ca861c8c242e2560c38a0085424166217e71d2285c5a9e871ff5280e5dd0e2a1217130436871b43d5e1ca3390e5ad0e3e3a17130bfe84efc16de09430bb18591cd63a1512a6a1c7094f69975438bfa8e3d4f2863aeca2a1c5fd475d979438579827cc28e6157304059450e2f56766cb0a1c7c6c10f541438e3587baccc855e438bd485ab490861430bb21d2b2483226643b9268704a8c87091b25709ed22b48714010b569210c2862083105c89d10c134216a10468888bc38e974438a00854242c824f833da4854a42d2a245ca421c516c38b60a1b0a8d8706cd0c97f838fff86ee4af061fb8a7c1c500474c21508abc1c55942d0567838dfa94fb28f071c613b545ee0e12121fff04058212c2ed615890b419c1a287071db109e45f60e2f62627caec1c2424385213eca6c1c2764110a1e44aac1dafd4ce925183050d8516c388e4ff513178a1a2a3071f5b0e6393fd4cd522868af41c27042c316e838b8e82c4c10161c0b0505851cc3ce60b730575871ac2fd614130e0990a0e3f865882be41c5c0c9bf95c8385d287c8c15094c83850d8546c3876091b228887762f1071da51c205620e28461f9305d185e72e107171d043e86ef42f3940838e6285b1411de2ca90dd753c0e2a1217130e59822a415c947038f8e875f4c6055b03843e9180ad6071f1d05a187d0c297a63038a7e87572860708870e4385a1c1436151b0f8d8516c29b6171b33a493fd2b2070b130a4585a2c28e615730af5827ac382614130fd18518c3f261bc329b45980eb1fa1712a301c5c7416261c130a098508c3f861fa30a31979e2840708010484828c43c621e17058b855a43db22b350a825e00e2e3a0b130afe86ff497fa1f4ea801c5c642f3960038b9e85e72800709c10f425fff638b20b44affeca68c2b556ffd848482c4c13da15ed19a459ff610020873042585a0416321fb8a5fec26bc51da55ed2b0c87b6287fb08390aa482cec16361cdaa6fec2e94a15175fd8b8e913e4e3fa69fd0bce9cef43dd169fd84009de642e3971fd840093c442ed27e68a0fec5ec43f661ca30f56859343ff608070a038701c14361e1b058d87c6c3d76155b0ba387f6c37761c090f09858642d0a16450e02593f638d67c4d227c5e3f6114a1614ac7ec6ecc3b661752a47ec7654150a0a450e02583f612121fc90a14828a4eb7a091ca7bec2424162644f9397c93ef43ce6148b0e4588fd43f16147305398234c16721c4b04a582d248391757d8a8487d6c3d7617bb0aa4850149551697d84849f9f4f89a44f9397c879ccbf797e7d8484821ac38d614730f398732c38162d60a33ec79cc38d67c4cad3ec5144b35221bf04dc826c4cbd9627d98508202284fb151b0e9d87f62b8fb143b0fdd92f243c89747d8532874642c2a30b50b6c8732cd0fb61c93e26521f6e5f208a5185a541f614ca1d19185a85b62ff7b156d0a6457ef638163561185a53ef612120b13227c9fbe43ce61f930e0585b2c2aca5278b9dec20042e3a168b0a1585b643db21f3d0e60872d2eb7b09090589850742ada096d167685622d37b08790497526f62e3a0b13239e85acc3f666abd0ece82e7429861e93056b852742d3a1bff0f629b272d57b171d0589972f4133a159d0ec982d5c9bd95cbda25e87b143efe1f5f0aeb8503ceed944bd840085c74fe7a0b950bca87e7c3ebe08b5053e9a542fe7b4f3d0f2b82bdca7d94f3dab9e87f9ccd39573dbbb69b5242bad473d8400824248eba14810e40870c4146216310f18824c4151217c70e4b8255c16ae1757056b85b5c3a020b090b8486f9ce63a171d0589900f428ae703d27ee8227438fa454d3fae825542d6a14730f399883438561f0b0435857ac299616cb05d582dcc163a1e8b0eb687b642db25c19389c87e4ae07b1f450f6293d742bad403da60c879b43caa39410ed553f76da9215d70e129b7743f7a7c4d0435851acd9a21473053985f2c37961c35226e822d2dbbb171d376e85f2c10561c2b0a39879cc16e614f3043587bcc3d16179d0b6c85c643ea217d0b76ec5c742d6a0ab509ea9137428e61d4b043585e7437aa1f3d059e8295c2db21445054587c5c3ce648dd05d587bb43a3944dd8579856acda521fd0b46ec7cf42db148dd8e5685d8c39e2082d206ed6f042a257f5d8b8e82a2c1056694ca7aec5314158a1f173a2e82c5a8ebb08010b8e9d574172a17950fcf8297c3abe435d845a85f2c28e615eb19d4890a2eabb08010b8e97274144e14170e3b82bdc2dee15f70efb85fdc3fee1e01054e99a743dc6619d0fa285054298a0ac5043b84f5c2f6e745d0fbb93064fb3a) (ReplayFast.packedGroup 6 0x16410f608270438121f710e7882b94380a085304b1852142b461e12be65c500429e20aa10de687f342ec64f02b265c54242e2614e5047282d942ea615490e02859bc298a7bb30a0085424395e4d4b0aa7928a4a6961c093ea5852842b9249c90b2054d2e2a1209b10b648c472fa9714011cdf84f22da971ced2d3e5352e114a30b5387c5552e3fda484b04438721c2d0e6b75050d8546c3e36095b0afd82d1c29b616c70b8d8744c94960b37059f8c284573a59113f695292e592a3d2113368728c391e14f70b9b82e7c28060aaf2ca982b1439f265130ea78220cbc21484ba2199a42c167e1c8f0a7b85cdc173e7a9313248b2945fea59110e7c98e2c61421bf10ef887d6cf3222e48b1c5da22c3e4a658b1f7087d1c2a361dfb0ff69fb4acb171cc7056385b1c3d8e3b75050d8786c2a361f1b0f3787fec3a0e0b470e5d8751c37f60adb0a628744c2a2638e1143a85434394615430b7182abc28060a3d328993c443a9e33a904419d1f4ce22082eb445c7fb4e6161cc71dba8286c3cde15fb05a3853143a2638e10e518550c155e140332898753c11060a0cb985c7fb47dc20b470ba387d1c14361e1b0a8d87d6c3db615c70abd877ecb21764f305065a42e5e4a63b318509cbb4c4e641731fc882d1c2e8e1f470a638f0e414361e1b0a8d87c6cb222153b0f5d85bec140e08470ee382e6c3db617db0f9d84eec38f609fb04038261c2b8e157b0efd85d6c10721e7525f9944cc3fbd6ff38a8485c4c3c2a1da505d291acc2a9217530fb88b94297e715090f8e85c4c3fda1fdf3d49828349ee664f30f0a96bcc2a862b6d237988ed42ea60b830fb6821943ac60abd3f888552438a21f710efa87f34171a1c08a379c500413821c18ad79c7c742e2650c309e987bd43a0616f50ed885d4c3aba1c090e2685b346ed164f38a8485c4c3b2a5f730ba9852cc39ca15430aa487bd413ea4382afb9c7db42e467478a7b9c7c742e2608830aa198dcc3b2a16b93a89852cc3c321f9d05c158dce2a121f1d0b8987e942f4a17530aa48258c1166098311da87dc43aba14b90a1e85f34497e1c08a0b9c731c158e0a1b0f0d8256c168e144715ce8744c2a265911395a8758c12c628211c12589ce98e61cc7050d82d1c4fc21fdea639cfe44168e17470fa38f0e414361e1b0a8d964443f36153b0a5d85bec3b8e17db04fd8261c2b8e157b0efd96ecc3fbd7bb38ad89720ab7671fed3d499d6cc141a1fd9315958ece166e7a9313f087d1c2a361dfb39595d6ce2a12171330d98785429ca08e50ba9855242e461f031dec586ce2a1217130eca85e943f4a154921e085d4aad672c3d0a38825328d6715090b89876543b4a0ba522e45cace3fda1ed13f6958ace28021f1d0b89902cc3f062b6d29998560c3b061d5d0ba987b54174a1f6d0e1e886fc27821c18a059c7c742e2615430e8185c0c3aba17530eb18539415666fc91c4686fb439a173339ab685522a6673d3f0f8e58cce15225c1936088f26415e616f33919987b428e60a730425828ac10d6152b0b3a950caa2671ca31c7f85ec4e8ba1e1517ee5b8ce2f3a16390b8c87362ac6708730eb9851cc16e6148b05359f1342db17233a2a182bcc2de6147305398202c1456152b0b3a98f4aa86714f5178297f4a88671c1b048d8ef241436151b059f82d1c2d8e3f90a019c7bf4aba648d2afe9c20042e3a0b13047a853d42aaa09550eb685a042f3a1f930e4c82a0c28f163d384848f0542ea2155504488562416da1f74aae9c7fb4f5a60b373d498ef24592a27e10fa38546c3bf646d33f69c25d414195ed38a0087c743bb213d90ecc85664775146d3a2a99694af5a71f1d2a699034c2f521de11e1c8bdac3bb213d9156a9b34e3a26151304de8c7a2a9a76b7517929cbb46142174316189f54a91a70b3f0b9b8ef248a222ff4a069ded4c390e16870a8d87c6c29b6171b18509144455a97b5397929cbb461427d530e0d8b0c4143628210aa15f54e8a222b9d1e1c8256c64226cecaaa9d144461423bf4a2a9c503486065582aca9d64445d9169538b8e873e437a20af30f799883428e61e7304aa821ac1516082b0bce9f134d1ba0ab4ad29d9d2488a614011e908b29472ea154305a39fc8c14361cc7198e85fa4575a1640a229c50043e3a17133ec995a4c143608871cba85d1c118e1e1b058d85f6c100e1f870f1d84f64fbea17dd0a41824642e461dd30be08208412997d938b8987fb47b5a1f030a898e5d4110e1c87050d8546c38761e7b0afd8536c2d8e13d90ba9872e43e661d952be482832ad270b47353185c8c3a257a93a36187b44fec615593949c7aa439f24ee330f1870fc3f2e15090b899c78c3fea4e13051285494164a17250b53871dc2dde1c1f0f0f87c7c2f12214524de874dc145a3c551d228207cbdc61f430ba18500c481a651305278220cea263a8d140688a32ea2714010b609af22ca2764fd0452855a43ce61ef30ac587e2c2d9613eb0be895704675220850bec5384e100209092d069add4bff21f430ba18500c390638e12e3182d1c14361cc713c087a7c16ee4fe30e08828442c221527059384f4415e616f30a39829cc1096178b043c85b94e3f14fe38ef799f8c127e5be2b3f1c5c74162613fd36f656f8e129e0a912e0c82bcc2de61ef30a39829cc3ce6084b0bc5993f43dca1de52bc882ce43ad21d591e0a851e2e3c71d3713f48537ac3c71c3f0e9b9fb8e27de2ff4af71c711c85861646a771c50043f420961227187b7c116e48150ba196a541436095b0fbd82d1c14ea1c750e8985b54109a16410ed08c4fa89c768e33aea8bfd42a6d68e38a8485c4c3a4a0b250a248794c84457f638a8485c4cc4c6086d053687e2428a616530b4792d8ca4c675c2a5b1dc58ca4c61401269187d0c2e861d033f918221c14361c3b0f7d82d1c27b2386d09e0827542be971638a009498c9a461f430ba1822dcd4c60a1b04438551cfe4628cd0b2086ec442196a638f8e870ec2f0e2b4ca931d1444116d6263a2318223cf8c745110e9b5718e12120b1305d687eb4169e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5efb0eae86fa42fd22f651a355801e280215090b8987fb43c2a1f650bb285d4c2a9214ed0ed8989f4279208f10b208214437821e4d04e982834d6056dfb8f8e87654bdf61d5d3cfd9f60c68d579fb8a00854242ee208f10af8855242c8209c90aea85082bdf715090b899ebec68d653c90bb88238cdb917afb8b8982e943b4a1753047199062a5f71eb304d9857942fca14152e9d9f9d299f71ead2abd5d3ee296e16b70feb87f1cf1f73ae92c7dc2bcc13e614730ab98202c2bd65142a07dc2d9481217f7b8579827cc28e615730405857ac2f56561ca3bdc21c427917b7b8f16854dab6f71fed05065adeeb3764b7bb6dd97aec112a4bbab1bdc5a1c5d921f1b0b8d91442daf716610a3085a02eaf73f570b40555eeb3762ff4b2bdc7e8475d1457b97648bdac533636e8b4bddb6ecbd75497b8f568bfd2e2f716911a8e545ee38060a230569505ee395a7ad2bf3dc5a0428e61d5115e6539ee3cda7d10bb3dc76e42fb1567b8b8e9c934818241430a0985b6494f709dd30015c9ee3d220aa50a64589ee2e3a1ed90b6c95e543ed2441aa63ddaf043c25747b964a89f82a8f714c50a9b9d17438dd787b840087f442fa21f1125265c1ee8f2257bb1f708731c3d8e0a1b0f8d879ec15b65390abddc2d1c3e8e0a1b0a8d87d6c2af65390a5ddc745461424791179258eee3e3a1d130a898528c77816dbb84ad85d6c14361f1b04438731c298e3f90acddd14443836091b0b8d8286c2a361f1b0e2394582bd773c390b04853c4712237911fc859aee10021d1905a890202b57714010f6082704381214850e7887012857717b10ed29a2ec8a7608870e438286c2a36095b0f3d8536c71fd68bb8a848b2544c922f2518688702281774791229d89f845e4a1f4718508acfaae771e2d05168719cf2757b3b8bb1873c42a896b3b85329d1f43a3230b519d485b648cfa13eaae9dc2bcc13e614730ab9857ac3d963b34a29dc98a43e39793b848482c4ca9360bad0bd682bdc3f3e0889044982a4c3e6e173f04df9e8ec151e1cf9391d5e8ee3dfa2c951de48bc94aaa5723b8aac87b4490767cdb0562853142d5e096f0e5185d8c39e2715b0f0987454d077176531cd520ee3e3a59db0fbe825f43aba08870a438721c150e168717648286c3c36151b058d87c6c12b616db0f3d87fec138e143b0e5d84f1c29b61d3b0b6385fec2e3630a130955676e592a27e139768bc94168e17470fa38c28414361e1b0a8d87e6c2a7614bb0b7d8731c3b8e17db04fd8261c2b8e157b0efd96ecaf9b708010a179e56c277a1c7d3e268b2544fc2086b0535899245e4a0b470ba387d1c28e60b7318508286c3c36151b05798792c2b5608eb0eb987aec2776157b0fe885f442a3a0923289982d442fca16af0b4085da416821f04bcadd016ce2b6096f24adc29948b35715b8bb1873c498b60b470ba387d1c298e219d050d8786c2a361f1b0e0d87d6c3d7617bb09fd8201c2af6175b185085514e5d61404a62dc7c743c2615130451825f43aba148717648786c28761fbb25e482d1280b71f1d0e32874548b36096f0bb285d8c39e2639b370d8784c2a2616c70451825f4f051639b8a8482d1c298e0a1b0f8d87d6c2eb615490ed8870228b371d190b6c958cc29160a8b0f45851cc3ce60b730df98262c10961d4b0e7587bcc385608010b8e87f442fa20b510b40855c43e221f410e2286f64296a0a630e9e9ffe2a9371f1d20199552c277a1f7d04be87574110e14870e4382a1c2d0e0a1b0f0d8546c16361f1b04ad85b6c37b6173b0edd879ec2bf61ffb0bc38711c128e0b4704e38776c28761cbb0fdd859ec2c0e13c70a6d874ec2d8e15bb0bfd85c6caf964beb0e9b5b86e2e261f650bb185d4c2e461e12a30dc242414ca1d19260d911ac291614a50a398202cd8322394ae0dc79942cca481aa60dc5c74af2a16d931f09106e3ae6089905b9829ac2f39481b84848522c151614730f398202c3d561ef305d5856243fa21f4909f685472f7d714910be8850a42b114beb8a8485c4c61422ec92ca9984ac10724bc9283587c943c2a72eb0a029fbac49da1fa50bd285d4c2a925c6b0e7c8723afdd7088f3d7592bac29ee1bb724da9472c14ca0876bd75c2b14ce5651cb055752baebcd654eab975c5004394617b11c7f870242a1a14a10b26857042c8154eb8a02943ac2c9e13cf05cf85cbca3962bb50437543aeaed60aaf0f678213ca39672f90e97829946169576b85899e5ac4fba082f0fc787b64767a51cb3f7c9944c291630b50f8885244139e14731c6e8799414061f92bcb5d11ac2bca0a6504b2905ac3a9e51cb0a27505ae2ad24f7d34be579ae2a1217130ad287e942f4a14050ba985524b8d60b9f041782abc88d60a650f3785dc4b8f95c6b84b186fb43ee21e130e0485e342f99446b840088934616a1ed90b6c85da4c019506b8eca87194c65614052a95893b4d65659ab0adb8583c141e1e0f0452916ac15e609f30a39855cc2bd61ecb19d485854118a090f0bb1873c43a8945ab8be885d4444d159abbf5599aac2c9e33dd0b9782294158a6c2cbf55c20042e3a1c6909db85edc158a24b4b355c54242e261fed2a55855243b621c093ea5873c429da08ed05728520c29660a0d05a1552ae280215090b89873943ee208a90bb285ca42ea61c090b9186ec42c820aa114088500cf656672b8a6282b143a5d7b2b8a579944c129d6b2b8e47853dc173e5d2b041758cae394617b1247e8784aba570aaf0562954ac90fa1d4eaa95c5004ea2616410f0c852842d721c090441876c44519612b8a8485c4cf4561d950a72823942ea615490a76876c4fa957a2b8a00854242e261e151f5f859043d8215c10e04920ac2a1a164d0e268284c2ba6216d0ba9855243b0673c8a415c54242e2675b30fb8873c43fb215490f2c82194ef9757790ba955f2e2b3e148f0fbb82cdc167e090d18508ae7439f261cb0f9287854dfe614050e5782b14d39661b30aa7855a415223b3cb4e5c7f3ca396507d0b375472e39e25c7cb0e5c50042e261d950e329932cf996) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a92be9bc71dc3e3e5cd70af7534decd2e7996ba9bc2bcc13e614730ab985eacd6515937b31b924dad26f1d5f3c1b524de2e3a0b1325eb8530c158613df2bab86ffc2d6e409d267d82afacc6f08010fd98b804398e16c7050d8546c3876091b0e43930dc150273e70abb530de2e3a44370ece9cf9c27bd4437ac1b9e0ded84e0a9eac1bdcf9c2fbe153722888802427b236e92f699f7d4dbea1e4f0de7822bc38de787b045285b1414ca364ca5ebc2ddc10020909236b874dc2fc258fb1d748f3a475da17d10fe8822442d021c210ea885624101614730ad582c74c6a2094f0be7879b4107e1fdf0a56885ea8daf5cd70a6f5eb5e99f61fdead6bc25a4dbea151915165cb5e284a082504db58b5e395a6b7aa16bc74fc82f6083eae6bc2004121244d72c7d85f4479d26116a26bc20042e3a16810448855543fa208b50b5a82bccfef6093d0a3984f2c38697757a67d87ddaaeaf15b32a0c890a4fb4e4b570bfb9b52296af08010b8e82c4ccd2e77173ccb8530c39860ac30a4e8724c8b2e1ccf2acb84ef494ae17d10fe89d69c3e22080b0a0585a0428e60a730e90824842b561cab04d585334bb061d1ca52bc200415e616f30f79827cc28e60a730f39855cc1016098b09e582c2c3dd617ab399482c743a3a1de50e6285b142d6e1f6f35cb95e5c2d0177978568852a2af2f09090aaa82db4116a67290ac45ae5e10021c010b74902745e3a0b6d055f85f64cb0e0b510a8c9ee0aab2f66193e8b85f8a8b2f14392d4b5e65ee1064ba7330c85ad48d9a1ef304f9851cc3ce615730e7587bac2f5650970e8e59a5e2e3a169d044e92b9ab52f171d05899dc5cba2e13bd330c85ad415e61ef304f9851cc3ce615730e7587bac2f561d1d284b8530c398617e2a84bc5c741626179d3f6387b742fc658670e095dc5e2e3a1f45041285714378a1c370a1b85adce106179d2d8199864fa2f21e10f755745e100209090b8e82c4cfaa2149d0e499385c2fa21fd104488f3a42d0261178e9087544116a158914d1913729c2f0801057985bcc3de609f30a39829cc3ce6157304058262c1096176b0ef982c2c3dd617ab0dec9cca4163a1ee50e6285b142d6e1f6f05749bf9c2d0232cd05b6930643d616fe7848487ffc16da4c190ac482afc3aa265870b4182664d37973e78b5985a543f662e012a0c890a4398e16c7050d8546c13361c3b048d8721c8e067da730f39f18c6dd161e78b8e9039c2d3a1e9d044e92b9c136e45112f6984f64fbea200936fa9a19a95cf171d058986ef4cc320ab5386385bcc3de609f3059e829cc3ce615730a7587bac2f5617e30a0982c7429a644f0a073c50042e3a1f1d2cb391444136e16b709eb85e74974e708305ae87084cc3216b50eae87f843de61edd04e0879cc13b21eeb0bcc8704c398a1c36acb3c20042e3a0b132f6984f64fbea200904b485464dbea2a2d343393e9c1602179d3841998642d6a46cd3f6387bcc13e61edd0a39879cc2ae61ceb0f7585eac2fc61c130e8e9619e286632e8b433c53bc2f5e140f0b67854bc14ca08a504628d934f0f54fa7a5d384edc376e08770bdb82994398a08a538d352e9e1002171d0b4085e74e10647acbed3c21ac80a21c6ab6d3c7d3cf54e0a2ebad3c24243fa23429040085f443fa21d510f8885a02e34f161526868732c3d9609cb0a39855cc16e6080b04f987eac7f521d1cbd53d87b4f0f60af30b79851cc14e660690bc588f62f94f0801235691bb42d014ca7b0f694332e94f1eff0ad9937b2c94f08010b8e82c4c3ffe0b7904ca9b49c133a159d0afe877f437fa1d9305c9853fc27f21ef90efc87a3c145e1f4f30f69e7b4f0f61681057982d4428e667fcb693c7ffcd24e0869053b825dc37ee13f9280e876dad24f73c709fc87be43bf24e27058985e4c15ee1f9f28e35389e12120b132e13858943c4a09250a3b873bc3e1216930a879cb34f83a141525a35709ec84e6c27840085c74172a179521ae5909efc8e7fc70af285f94282a5d3b24da94c74141e45ab0b075ff1e1002171d25e3851a438d215b73aae84ef4f78f1cd92de3c522c50520a8aa5e3d4074111d73c78fff84fdc2a3e095f0f3f940742b1e16f904fc878bc299e61ed2c7d9e1eab38f1cad34bd5a71e27b265050eec5c71ef18e171ca8e3d4074151d61c78b8985cb456417ec7840085c74b98e42c70b5a82ad43ce61bd50bea859cc38d67baca563c2c743a3a096d0ab69bff2858f1c0b05d59d872b98f17cb0415851cc3ce6080b0af582eacac3978c7a336879549a8d68c78b398f8048a3970c7840093d1c2d6a086b05aa851cc8d9a1680a7a3c20042e3a16b5055a82d543aaa16810fea85e72968f08730e399c43428e60a730ad5826acc1396d478bcc875729a8f5147045a5d51ebd061400aaa3c5d942fd9654784058282c28e60b730ad585fac67521d1ca8a3c24f42f3a175d31c85f91e3cee165f0b87873e4a03976478ba38b1143d096647849e85e728c8f1ff50a6f5e91ef792179cad23c25542c0608f4a523c780c2d4a0938a923c21cc2ce614730f39856ac381613eb3b365d11e3f3e4386aa23c5c4c3836091b050d8546c138e16c70ba982e947e0960478a008236c29b61cdb0f0d8546c16361cbb048d82cecff917b878e43909f47b196b878bcd8276c57b173878a8d826eaa70f1ea30b518520a870f1e57057b851fc2afe1f7f3ad69c7242dbd6587acc38731c990616c6acc3c54242e2649070bf0914443ec21ee10e0d8586c12361d1b050d8786c2a360b1b0ecd85b6c37b61c3b0f3d857ec3ff61c4704e387eec288e14db0add85fec13b230a12d838785416ca1f650bb285d4c2a9214ed0ed884f24ce0e16513e418d854123167078ff69190c28a20a0cad83c7654860e6d071e80872e43f4a72a8a183c54243b4a384126c15b41e3e3a1405048c87914107a143d09f8873c43de23fb4a483c50043e3a1dd90e1d828ec2c761e3b050d8786c2a360b1b0e0d87d6c27f608870a4d87b6c100e157b0efd8591c16b630a1106a85ab43e5a150d300387654dbf6) (ReplayFast.packedGroup 6 0x7fef0ec751c7e111e080104849c87cf23e511f0a408720415120b570aeb82e5c2a2e1f170ad987b142a5a6f4ebc8fc200412121c110ef387b147679511fbb0f9687c15ee15f70abb8503c2a5a669cbb0fc7e7c14be0a9f0faf854b4d26d5a1f85899dfbc3b2640f6b90fc527c3d8a4f00b10fc7ffc2bfe1ce70a6b84fdc2a3e095f0a7f9dfbc2b1d441f8fff84fd43fea6bef1dc49007c3bbe0a35043a5007e8c3214debff7c7ffcefde65ef0aff53fbe12ea3b88bbf7db7bc29be1fff051a851d45d021e3eb5f7c7c743ffe16cd0f668dda415661ddf0a5e851d2dbdf1fff27a1854b427fe65ef9bb4825d42d9a3b88acf7c7c742e2617fd0ffe8200c10ba09ff0a5f961bcb25e5d6f0bd88728cf6de5cef04ad8556c2eb60a1b0f0d87c6c3d7613bb0a63982bab9df14010e048782429e268ef050d8266c3b76400304085a3be28021c1b0f5d859042b825abb09dd86eec3c361f1b0ba38701c3c2609cd0b265edbe3a2a30a12bdd87d6c29b60a1b0a8d876ec137660aeaeb7c56bc158a4fcf31e78233c98de1e1b0aad87eec2cf6097b0b0385d1cbcde0b6f3ea79306abcdf1cf10bb18784cd4de1d1518509ecec29b673870a025a9be3b2a20d50e0485d9416ca1db10dd885e34f9964f82a637c50042fb61f3b0f5c85ae427821e18ac37c7c94112a1e1530d7856bc158a63cf3ed782dbc39e2176335d78256c14361ebb0bdd96ebe280a7b3ab5d7c70243b62757d050d8266c168e7caebed7dacecfa9e162f313d84ef4f89a154304358711c28e60a1b0579852eccc9e17d0b0d7c5ec4394615a5279787d6c29b62825050d8546c1336095b0ded876ec168e09bb3e579d51c380a1684be57c500439e21763106a870243c261bb10bc68204415421ca10fe682d14c2861e06b057c5ec439461e13054285d8c38094f2f8a8487c942b4a1da5046785524a5f61f710e048756c2eb6151b0f8d8591c298e15430f0984ef42ec60b6f0a6294f3ce1f1592f89de9f1342a86086b0e35829ac148e14730f3982dcc3c360af30e05875cc3e761fd13ad382c443d7208ceb917c7094ae75522f84cd970bcfded422f84ad9b6ecb85f0a1b0443914ea985f14010a84876c4376215490bb2876543cf6157b050d8546c3836346b0ead8590439423be8a7e7c2424114a44f90ab4879cc3db23b3d0f798702cf7d630b4a9e7d706c616963cf840085c742bca17e519d48c2d4449a15eb09f586fac28e61e730ab98742c2f961c6b327e9330cf89a1ed90b6c9d7f4143a5acf0e60823a4e03a14b4ad67c20042e3a16810f7485c842bba14b4a167c7f14384a1436ae67d193c65fa0a91044887244d19e627b22bb858b4fa9d68cf840089f0c2d021f190b6c9640c2c5a37a2afa7c73c438116f4f8e8c9640c2db1774fb13d8522c151614730f398202c1316084b0ea5857ac2d961bd920a75f53e100209090a4582a2cb83614730f398c2d410e6080b0f798529448fd714f9e7487f4411226820a0a7c242414ca3e810e8c85854294a472912f95993e2aa21578a327c24b496f17a4f8b8e87b642db21f6928015c93ea21e16d8a927c5c7429ba780d3b3d82362b89f13f53ed3825d4a48e58fb256496a74ba1e177705bb8267ceeee242922a1879cc2f9e1ef9324795ddc111e09fd365b59e3ef7023b69057a82d0415616b8fbae485622971f14010f8e90a3c27b21dd916249263c14361c1b041d97b4cdbea164104ac820842b7a1474a4c7c256c3ff61d070f048c2843b5209a90a6d93e0c2a361bfb106259a3e2f62428f3efa8706c12360a1b0a8d8256c29b6548ea147c70ec3c760a1b058d87d6c16b6548f985087822c91f488f09fc87be43bf25ff704475223ea48e1777318785bf43a7d408f8e4389b2455a95f0f8e1d858ec3c760a1b0a8d82c6c110e1cc70b238231c76427de10aa154c3ebe424b7ab187c90a4a0ee1fb30e9f5743e29be0b7729239d83aea1f171d23369491cfada0b1d0e8e907c428e617cb22b65443e2e3a1c13253d8504afc1f171d0faa87d7411194e0fa9649bc62ec1f24292e6b5583e4ba271c727a35183efb4e24292828934dad41f6d4923369491c95925a9d0abb9dddc48526b770f3995ddc3e1d540f8e6f87cb415bd440f8e12992daf01f17f52c7d85f42d01f1ff536135203e2f866ffcb807c236437720a390e1c974ec2ba15ff7baa185fd4f1f61f8ebbfbcff74296e16b7292351fde3d1e1d8f050b85fd4f1f60a0eb9fbc8784b83153f785488bde437a232fd1b5e82bcadbef1fc50e519ea4c3a261f153b23517de10e609731126851cc2ae6148b0f2592ea42c967ac0bf7bc266c85ee159ab77bc223c147e17cf04a7852bc576a0a6ebd7bc733cc3da092eb57bdf69cb78e4b773bbb98bde3ce65776a17bc286c16360887046389f8299ef0a1b3c7b8221c4c9164f7859b913de385a1736bc7bc595c385a1c56b47bdd954801a75f4b87bc7be43bf240f6b07bd4ddc121140f78b8e82c4c2bfa1dfd0dfe9b69aeeef1c0b1fe455dde3d8a567ab3bbc209413b147778ec786ffc3d8a7328b5bbc5564f16d4b7785758a0a43dd553778579827cc28e61573040585eac163a79290e8e555deea6e7f7b059f515deb206627abcbbc2004280209090e1f8719c10ae6cb70447963ecea8617d10fe88f3a475d217cf04488253c2d0246430e10875442c82158904059951c28e615ab058e879b43fbe3d690b6a82cb43a6e5b4d26a189fa4673d5077840082424387e6cb704479d50cb53a4ac92c7d8f3a475d217cf0be887f44129e08910b40870843aa2158904058502c381665470a39829cc3ce615ab04d582c74c6a25d830b36879b43fbe3d6905ba87f4c165a1d37355b885ec3e8a1c252b3d874fad56f27e926f097c84a88e1d3f0a5787b14e49a6e82b65bc24fca96e08250e9b552de27de4bd6b25bd350c135a42b4bc5bc28fcd26e5b370b4a82094e5ae6737279b95cdc3e3e575709ef53cde38ee57570abb55cde9a6e1536b39bc5bdc16fe4d370f6f56cdefa6e59370b7b82dfcb9ae1edeb19bc7cfc3d5a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x154ef7a0c5a542b2a49a9170063d0610aebe410b1f874dc3a7ede410e1287ecc881e1df90f7caf503b68313f5042b874dd5683a94104ca872543bf21ef90b1f9713c285a5c4f6f20af9057a81fd41af909671b7a831fdf0e9f9bbdc385a790d041f735061136095b0ffd8741c7af5d5418b898706c12360a1b0a8d8711c2d8e3606dca0c75742b06265ecca0c5c4c39e2fa40d4a0c58fcb89e142d6f20af9043fbe91418e16820fc3a7e1fb340a0c7094a61dfe418a58a00037c83092d6720779063a1ace410e9fab9063f666d94e720c58b5cc82724d17099150c69ea7a4ef320c21ac28e60af31d768b84bf48325950e0485d4c3f4a4c2ef520c5c4c7d2a2d9517648bf1441aa22a104ad8556c3ab60a1b0f0d8546c2a761ebb0bdd8211c2af61647041c896542ea61fa50f818d85498dda44184528f8a3888315912d21611063ffe1bff0b3e87ecc881e096b0efc829cc399e2bdd04a5822943a09904189de823f42afa16fd77c0874fc8c9e1d370b5687f7bdf031f1d0b89afa0411861ec304e18570c3b8609d7052985ffc3d6e464f0b5fa160547020a9518508236c3c361fbb0b0387c1d9b02b58152c068e074b021dc5106a8256c143617bb050385c1d6b02cd818fdf858b42feadd00dac0c7fb439e215452aa385f334b0308ef0bfa9733b0b0327e90dda876d43836161b050d8786c3ff6143b0fdd8581c2c9a1ef10bf887f349d921fbf6680823bb7d0314010a8485c4d550215310e9885cc411ae17e70eeb8ba048c9e08870e2b8286c12b61ffb04a38c4fc376a38fad540c58fc2e3a0b1317408221c390e1687050d8546c3e36095b0a6d85c6db10214c30e6185adc37fe1fe3185089fa5d1020aeb04f587dbc28e61573043985a2caf29d881cf80b22043a7de8818a8487714d191c881a32782cdc614227e90bfab74049f9e162d190982cfcee9e2b9d0ee2859bb3e031d0d0e9b89fa45d921dc50bfa93f3db602154d7d80b74045c26774f05377ec0629de7d4f313d76c06100209096180853bcc4f6148b0545851cc3ce60873040587bcd9001c301ee80858b43cde774f17097740696ee5bc720c89c93c8181cd018b16915db1a030a9f0a96828b43c5a1f5f0acf870948a76097d0a4382a1c5d921e1b058d856ec3fea793b0a8a877e43df254eb04528593b420315090f8e84f142ec60b65590082d1c2e8e1f47050d8786c2a361f5b0f5d85eec110e1cc729e48201c2af614053301821642a8a1d5d05788228c15aa7332d900c7c75a002091333018228c158e16c70f0d8546c3f7609bb0e43850143aba085904a27d006114a26bd3fff97063280308010484857ac27d617eb0a39879cc16e60af30b398282d900317d11e7487f4460fe1588e800c9f846b7e61c6f000c57e47fd277fee000d82442a2580018a529fef2ffff15652e9d57ffe2e2614bb0e639df2aefff57c90a18820c4280215090ac882e4448821640b9ffc2004121257710ac4854743aa221f50ad5537fe39461fc50e89557fe38060ad2b2ffc5c7410d666470e9585834468149ff8bfa9491ae3ff171d058985e8c10c61f930de185e72ddff171d214182c4aedff1d950b8987a14290a16a339d487012d5ff1fff055b52bfe3e3a177d057e87572c5ff0b13058e8e6243a395cff847e8590c108614430abe941a2c9ff2e010e6385b1c1436151b0e1d8721cfbe950ff8e7c828fc127e5c4ebfbfc7ffca37e5e7f0e0d8246c53360a1b0a8d87e842fc2095b0b6387024e37e1cf10b598b804cc06176f0aff8739c29ae13f70a8f8257c3cfe14ff09ff8563c398a1ea90e7c85fd4e47d5e7f8a00854242e2627e917648a0943c1222a104ad8556c14361e1b0f5d85eec140e1edb09dd8201ce37e0b1539df99efc2ea61d330a9996efc279a14f10fb8873c42c8215490e0285214150a13c104c691deacf7f17130b6987b4c12995bbf8b89874cc2a66082cb9dfc50043e3a1713056a85b543aba16410a78926fc380a0a850b51876342ea61d330de6526fe39c67ffcb8dfd72fc5f5551bf851a93afc4fd22ec90f04931e4dc7d4ebf8f8e8706c2e36299b050d87c6c136a095b0ffd85a1c38121d5d0f6687a8c2c995cbfb79f9bb7cc3be27e9047082784383647e915148286c969a46430fbd85e1ca70e1fb5056a9ede2de7f14013c1f8bb2453361e091f4a88a845d02095b0aad8756c28ea0a1b0f0d8546c2daa1ebb050385c1c2776157b0b208765429e215090b8987fb4b47e17530b51923f454a2082cb71fc50043e3a0a350b1a875742c821ea31d0a568fe2e261cb30f99820b2e47f0801197e82a443922089113e185a046f4668211d659dddcb53a62f6bc1fc7c742e2627e9047085f842f6a15b50e0d8586c12361d1b0b8d8286c3c36151b058d87c6c12b61dbb0f3d850ec170e14db0b63856ec2d0e1c091c7f873c4380a0a850b5187a8c2ea61d5d0a72852cc3e663544b0efcbb2453363e9517408b5a2ddbf17e12a5498dec13fa299b1f4a9fd24bb495adf8e54874542f5209a90ed48c2848f221f5b046d8536c39b60adb050d8786c2a360b1b0f8d8256c3b761f7b0ffd8741c388e085b0a1d872ec2c0e0b8709e38246c13760b3b0f639d67c14121fa113f4914448c8e090938af8522439120b57056b8575c172e0a170ad9854b439f25cbcb8afd197c142a4b810e7c8789c2a1e1e8f0ec785e3c3e1e152d2ef85197ea8be0801048487c0411021c11050887d9c2dce1de70fd38789c3d8a152d34a95517eb73e785f2c2f8537af0bf1cef3b0f5617e2e3a0b132fcf856743b260b930f7f854b4e94d5f9f8ef7874fc2b66152d0f62912f4e88e4b7723bb56e7e151e150f0f478763c2f1e0b0f0adb87c3c2b66152d23075367e688a151cbacfc53c439e21df127c1870149faa14850542825a428321fe909f485a8c49da163f0f8e85c4c3ffe1d5d0fec85d4c3ec6429f294f997bc2b1d529f84b09afbc9fdd429f8b8e82c4c883e621f04c18dda43dda16cd0ae68bf7c389a0a590b36876f4277a2e81238f87674173a1e930ac985b9c15ae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bdb0edd87fec28761fbb0a6d856ed5e22086d0e3687abc3dbe4f437470850b43e7e17b10e51829335e2314010f68b9c442b0217816f08a5c46102235a4f388f1c454e23142d680871c462802d31104c08229c10ce161927a187fd5d1c2573b0b3387c550a21d31198508537dc6234f430ffaba38543c20a2d2a4d853142a2a1f157a88874bcb75e0aaefa88f0e84ea8e4bc94288859bc167e17631a8a614462f621ca30f426e4462f4e1d970e2f87cbc2d3e4f437470850b562230a2d0ecfa1b842f3e08950f4a9edbb02239411042b8719d5c21de118a16826b49e861796d708c50043e3aa4110a2a8715438be1f2f7d08850b4135a4f430b4f7e8462e26bc114370ba38551c2169f0a6287ed428de1f7b0e7d8286c16361cc704638544de1c21d12de08c7454112a1e9504d4876a46142a2e10fad85a7c1436a0e0ca08c5054c79e80e0d208c70fd3021c411a7a1850b5e5c1f8118bb1873c481ba17cccc08f77842ba21ef30f39852bcf99a90116808d3d0c29bd90118a16aa585efc21d15044a87a5413521da923c895eec8aeaa2e156b09f783efc3a3e14bf0b5f863c5a14decbf0c500439be1ff5327e828b4ae7614c5059f854542cde17630e789671cd1424a1d0e04910cc394267e8d1f0c500477927ee30bd8bb584dbeddde18ba8852bcf99a09090bfa97064ea8672331e0a8fe6415e616f354708207428e60a730ef2951ec10161e0b0e6f9c5ec2b11f1e1854885c742cea63332d239b8cb43c373f7327e707868a761f3f04438728c2f620a1b0ffd829335dc375470f4273b86c6561e1539757db86280215090e20829042a621d3154b0870230dc314010f8e8515414aa1d810e2e907f43b3dcae18e5185ec4b9ddf2e1fbb093d0c3c5a1f3ec970d830dd1c21c56d170c54243e3a17130aa495eed61c24791056d8544c3a264dff0f8d8528c3d8e383d0ba98798d31c21d5d0bcf8767c385a4f42cc70c23ddd1c31e2d27a16a38714c217777070623862ee21e44f870c7c8c45e9b0e185d287c8caf7643e0f070c267d81c1a0e18fbd87ed381c3af610e9f603862bca17e54bb06fd863d6609b30af285f94d1edaf618e1287ecc387eb760fbb0c5ec4ee85b7618e3384fbd96c1976199d48c2d4449a15eb0ef59fbe428e60a7305c58512d16c1ab618bb1adc8396c385610a6f62d861002171d7eb085c64163217593e3485a042eba6ff4feb0c2004e01e08d905a88cf63dac309c114df6b586398e16c7050d8546c168e1c8726ff98eec39be1c2d056f615862dfa09ad0b1fba58413aee160f4b0c215dccc1a96184ad85d6c14361f1b04438731c298e7b54f0b0c50042a121f1d0b8987b0c375e43e105a38531c14361f1b0e0d87d6c2eb627e91850ad683ccc3ae415530ae984295d8661a98787a55fa81ba61edd09f335fa8234e52e276a98748c27ccd0a57629863ffe1dff05738735c37ee1d1f0aaf825fc39fe1daf09ff8777c3f8a09ad6230b8184675213eb0f39913e4277a7ccd5230c4fd4a5f5c4618a00854242b2a66030e6385b1c3d8e0a1b0a8d87c6c12b6091b056d89fa56b41e061edd0a7e852742168761d087c6c2e3627e8cfd0c7ffcf99afd4109fa86efd77421cbf0e169a31c958e60f70ad5851cc101675a6ddd0d73947869dba18e8a822543d2a30a123c895eec15b693a1119f9ed5327431f1d05be873f43ab9c3a18a0085424110e1c870b438286c2a361f1b04ad8536c2e36b5a18b04878242b6213b11584696863e3a0b130fff82814158a08a50ab4bc284277a44f90f6c879cc391630b50ac587e2c27d60a730af28252c29d6f4a10eff82b9c39ae1bf70e8f8557c12fe1cff09ff8709519421ddf04d682df439fa1d5d04438721c2d0e0a1b0a8d87c6c12b614db0b8d8c2844fd22ec90f04ba204397e1f310bb787c143cca16230fc9632876942d720fa50e64850941b4a1b3c1878b5f6421e030b018248c47e984a1ec508703c2dfa1d76ec50c537c2dfa08df047f84f9c393e9040f850c70fc27de2fab0f8ea3c842cba1e5d04ae8539c13fe992152108577db682cf2184d6baf031e43099f0bbba9c836e43c0013d9d75c86abda2d812c6185f634e43a32109fa854fd3641fb2185898aed43cca87c0cd90c542566421c494c90a9085b6821796d990e64854842ffc10e33aad0346431f1d0b89ae4843d8609c30af38275c2ffe1fb30e129f274168e0a1b0e0d87d6c614285214c9086f7b0a4309ad13f495353724308570e33ba48332431ff572107a48700421ff522fba9085224214df63e0874fb22431ef90a6f874fc135a9bc16110a988429161c8b0a39829cc3896094b73108201447ea1f0d0a8279886130a6ef6d310c24258442148b0e4582a2c616a14730539879cc1016090b0af58782c175660fd0ac485245fc81c221840082364fb921ed93e348788de8421e730aa592554cf85f4218ac587e2c2d96524f0b0a790877f824fced210c5794675230b50af584fac37d67dc90f6c851cc3ce615733e3482e2c3c960a4b0ec598b04c2aa0804c010f9f05ff83b7c127e76ff06c9fa7c4d0f39829ac3de61c0b05b9875cceb4db7c18a6f87ef49e22c4c0f3e0c74d4a5f6dbc0e3e0c7ecc881d87c18bec9291c3f25bbc1e2209790bb7831ed151e066f075c821fdef5e0c7c742e2617fd0ffe8235c13fe1fb30e12b33041285a3c18400824242e3a0b134a00ab304b1f65bc7121490644a0a24b773bbb9e03cea861fd12e0c8f3a43ce608910ba595ddc2d022fa30ea88548412421f690ac485b64f8d2080b0a059951c3c7a14730539856ac13566351058e9760c3cda1e330e22beb058d8209ad0a56821fb8d8309b7055682cdbf583c2c1696085f9c136e1fd70b9b82cdc106e1c370efca8403a583085777a0a83043bf27976e160c7c742e261ffd0e5b827fc3f661c2535a16b306285a8f40e660c711c2c8e0a1b0a8d8706c3eb627e918509faa389830b137a008d524114a15692e0c89af415222f1d2e9d84ee412ca2919179c8d1147cc9a0c18589879b43ada1f937a0085b3d5c82) (ReplayFast.packedGroup 6 0x147f0ffaa99c379e3171d7a78826742b3a1e8f0ffa8258481edf4f18ffab53c369e30ac53c7e753c7cc62d1b14278ae3c44c12f1b0c278c56ddf1e3096123ae6e3c79c626926ec78c76b43ace09570b7b8507c10be0a7f05bf85d3c2d1ee0f184b0adf4341e3c1b10a16870fdaae214dedfb8ce8055ae23a010e1d828ec2c760a1b0f0d8546c3eb616fb0e6387b6c3e761d7b04fd855ec3bf6ab711850a4dc356e317130ff687e942ea61d8314268283326e315090b8987fb43b2a14e5047285d4c2a921f0336a5828335ae31c3b0b1d8286c2a3608871ef4755c63fea13ef042b8719c1626d2710a33a25c417260b570f478258439f2475cc4b8e99c502e21e970e778757c161ed1b104b0bc6c302e309096f38872253961de71c738851dc2b6e0961324091d731ce396710447825843bdec430cb38c2c4c2b2686b0d338c795c15ee1f9f0abf9d6b4151e15ab05d5851cc3ce608730435820ad0361d2718a12874dc287e093f0fcb828fdb8e1fc718a39821cd9c61dc718ef7bb1c338e3154105587b1c628ce8470d638c79b43caa1f750495854ac28e60a730af5876ac67524c18c238f98c5a362cdb10f36879548cdac870d438ccea4858dc8718f4f820041212171d058990b5c16eea3b10a398202c145614ab0af5859d46752766d216398e443b561e730539822ac2a561f7504a085a042faa16210f9a85d742f3a1e3d0e66827b42bda1f930ac48234c1692168cd1d8c20042c1615ab256387874136617e55798a02c4dff9cdb18b8ebc6c43caa466d045a85ad4127a0b772b0785e746752175d0af586fac28e615730495878ac9cf5f1b18400b86c42e39d1b18be588bb44ba1e1b185ca85e541169c1b18a1fafac3036373cd471893d1b7d6346470589b2ac42b2616e704f387b5c3e3e0b7f09ef878b42d6e1c255a58a1ac7d9621d8efd58c79b43caa403d0a468cea47ca2172ae558c242599621c310a44872242f8e1c9704ab86f9c172e1c250f16ad2c539630a177658c73e412c2473ce658fd2c519631c250e9b7d2c7a962c930da58d66eda661d4b1fc588215c387e1c6709f7966ec3a6df8b1f058870fc38cec8b0cc58c5c9c3a4e2b5b17ad722c627de90b0c458c53e43ef20a4f1d008773b2163d3310e9b782c62a120a490b24a8cc30163717b0f1085a037e63163b0fa388025526213d8d798c5c743ffe09b319d4857ac37d614730ab985f2c125615ab0eb5878ac3e6a1e1d273d859d4dffa175d048187a443ee9d331af8788025ea6213d8d198c5f9c6b4a5f0f04ad85d6c401213d9050d87c6c110e14c754987d4c62802408f549882d1c298e0a1b0f8d8706c3eb6175b1850878253fa21608d498db34c3e39c931e51887e858c62913110a0a84c322631fa704b08789b4263fe3104f7825842a1dfe31fb18a78c412c21e8ecf18f98c59c6209610adb738c6daf60800c718d1e0c1001f6318f87855dc13be3fdd7318c59ccb4da68c6e318c78b4385a7b7b0af785e5c10ce1edf25bd82b7b946382310f169edec2bde17970f6f8277c13de1fa774e8608c708620a3f0a33877bda86214def618c7f443cda3ce9044882c74bffa73feea18e90c42b6e648124de690c6111ec4318e7c93d0b086308010b8e82e543f2a08550ad3873bc14be1c9d058782a7c7fe20a1524de780c63f26517b0bce700c62fdee9d0c018c4fe45f55ffd18a128223b7fa32ec9334777f46282abf60cfe8c56846c11efd189ec877659fa31be936a363f46384a14250beb6df462ab21d374be8e96846caa17770f8e85c4c3ffe1d3f5ce8855743d8609c304a98554c2bce09d70eff86ebc3f66fdd104d685bf5c2c1fdd18def93d0c285a1e2d0516a87843c2616bf0fdf85314168e14c70bd8823bc14361f1b0e789943373a32fab0fd982a4593a1e9d18a169c8bc29bdc9d1f6a884fd5f5a21d350b7e826b551c214c509f78267c2a1217130fe8963ed2da2146d0e3687abc2adef7617c08898932da31c670b1f8215d5c8286611a727eb462a12171349a8bcb4569a2152505928247d3721f2d18a8485c4c10da1c6d0b3f87abc3dbe60ed0f16850b43e7e17b10e51bdd84149a453b140e87feb69a31ed1297d87f443de61e736c68850b43d5a1cad2abb763462c7e9f510b8b85e5d00a260ed7470993f4145a453b0e2b853142cae08870e518225c2ec64c7acfa8c537cc1dae8e1327e828b4e45e14c50f4a87c543c86eb5104538599c12ce1ca754b085ec4be9deb518a57aa5852fc217b10e519d174b9de1e6ec9a8c5e9c3b2e1eef0e2f87cbc2d3e60ed0a16878b56221ed51ccc887b45d722b5510f77ae4436aa315090b89aa54410da1c6d0b3f87abc3dbe4f437470b1044285ac1e0d4a8c5c4d3ca20b530a738235c2c5e15df0f7c93d0c3feae8e10a16828b4b3de13becf28c50050f22885104be87df48a7608870a438721c150e0a1b0f0d8546c1636099b04ad86f6c3b76143b0e5d87eec29b61d3b0adda9c4504a215810bc0a5c4304a3d051185087f6568a24f430ffaba385c6220a2d0f7c9526b68a31509547086f3c115e14c50f7cb0e8438de40fb040882d94276247913c418702310a3a7114028a7e45a0a31727043387be49e861ff52b9d601462e2e17977b708225525c19f91cbc887b3c115e1ef927a187fd5d1c20a2d2aa565e4629be4f430ffa8c785202187918a8485c4c2a4a0b254dc8ea644165deb918e9a85bf4135aa8e10ef2ad644387e13ef61c88539dd781c391842bb3644114e17270f7c915d4280617f52bc873646881e7ccd0f7c87b3b6b2314010f8e8515438aa17a70ecb87bbc38be1e5f7d0887cbb332315b909f7bfa43532315ef27a1ba384285a17ef0bd88728c78aa0a85229d8a0743b75fe918f8e85c4df9221e5d0ffe8754c29ceb6910b7eb3c836d2315df27a187fd4285a0a2d0fe8a878415e616f30f7987b943bca14c50a39829cc3ce64ca735a1828ac10d6152b054584ef5e3c1fc918a8487c742e2681110b7e825f43efab9110eae8221c290e1c8705438286c3c36151b058d8266c12b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa730452855a42f161e38c1d4e06a4161e1e8f0e878249c2b6e148f05078583c391e17d70ffa8f355a002422f0fd082d1d95c252fb22d58286c3c1e09f30f5d822942ae614050f65aad84121e0a65046285853035309615f14be2a43a6e1e9f6d548289c3eee14f76800908bc168ecae1050d85edc3d7617bb0562850151b91daa9dbe88553c3a4e1f8f0ea787fd5a002422f05a38286c3d7617bb657085014109ea4a955b082b14f89a144f04358746428e6563305798522dc95366bb0be8692a6280a084f0562a9723f1531c770b77858dd2fa20a4ef454c6f1c282e15970fababca42c2db0a989de825f43efacf290de38505c152e15970aab87d5c71aa17975794f83c4122dcf29cd9482a7c2bde31290def8219c3dbe1cdf0abb8277c13de16df0fd3a1023365309090589828b5b1e289290bc98559c16ce0af70e0f87e7c28fe1d7f044482a4c2e7e0a8f0f9b826fc285e0961229d87fd4845e088705438286c1636099b0edd82d1c2b767caf3057825bcce56495ac494f58a58252a129709482585fc51e1298f53a04a3425309274094704a6282281298ffaae8a3fc53ae295f14c5c74133a159d0ffa9c3db5c531ff55d148289c174eb7d10e93758a63dce1ff70b8f82d7c15fe0b8f707882b3b74530909229d8221c290e0a87050d8786c1636099b04ad86f6c3b760b470fdd856edf05216890b5387d9c14ce1e270fe38799c2a4e0b274ce4982bcf95e1f2733958aed4294df829c4148289438ee16ef0f0f8743dc1e20a4ec414c2424162699c90e9ba3f242c4a09250a3b873bc143e1bef0a8787fbce29a7caf305799cab1f93a7c90a478567c3eee08bf4be88553b4f9332893aa3a1444280addc9058787a3c2b6e0a0f0b078723c3c1e52fb22d59ecec114a09f30487855cc14ca08c5192677726f5d6780346e4a97251a02172ec6e4c53dc376e17b709db9ecec576a0876d2e4e5f443f1e1d4f04279186cf676144ecce4c7e8412c2148f176485f5b1393fd8973a487e855d921e950e4a84fe4171e168f0e878249c2c2e148f580485f5b5d93171373648254c2d7e0b8f0f7e850951c91e6c9d564870c4392e09570a2b8285c3dfa142524bd86f9b559313ef0e1fbb3243dfa453b166a8e354124e1c870a8d8536d1fa217d70f568c2846511ecc9c664850fc8c8ee4c8c664c279c3dae0abf0ec7850955a91e4c98f4fba32428221bc705338789c284a4cfb0fe37a3271fa2b0c90b0b8523c92f61d36d864c74dd6e9280c924bd8599dfe921cdec064e0e2438adff49bbab933ecc5ae08bf059fb38c42ce61e737ba4c4fad50e1b7498f5382a5c99f61beef3a4fcd24174e15970b778217c16be159f058787bf4284a13f9267d878dbe69314df0fcbb3524118609e70f6b87c7c16fe0abf0ec787bf4284a13f956a4d33ec2d6dcd498a33a6524144a1ea7054b8507c2e3e1bef0a8787bf4284a13f9267d828db32931ed10ffa9929d1fa2f7897f2482cdc291e1c570b3385fbc2d7e2cd53d6b7f926111e1efd4724aa92416ce15570e0fb0e231c931f1d0b8987b0c138615530af38275c3d6e16130f5682d1c5f4a0a1b0e0d91443549308570e33a492544921e1f267d852db24931c773bab84f5b44938c4904bab31243fda16370f5691444f5266a110e0d7312699f61d36c624e61243d5a163704ba87fb4e9f658fb4dc4820dc7402163b3308ab5c330937a937024afcc42a3616c709f78bfd47dc23dad3a7d78126110e1687050d87c6c3876171b04baabe2488a63d20d7c4e22c4a48e69a13b077de262e2617670eab85dfc2ca61f3f0b47822dc3dfa63370f56bae2337131f7922a17ae263fdad38922888706c143615fb3f6974e263fda7ed30afd9548c3bf5c389a67d87cdb07131ead70587f6262ab20a3f0ef7870fc1002171d54c4851a438d214270ff382bdc2fee157704b087fd439f284f130ce84ef4282a7bc6d4c4d191c27deb4090a6f824251e120b790f4a87c54392a1df90f7c82585951214890be385b5c28ae473d0df384ef43efa453b0f568221c65120a1b0ded876ecea8e8511058b82b157411ca89f9448569db611f2898589a6224118609930b738279c157e092f0e679ebdc8e7a787b09de87df48a76d209044382b142d6e0a1b09d787ab465121bdb0edd8728c2f62aee0cc44c20041212c4090e08828442c220b270a938774415e616f30a39829cc1096178b34a987b943bca1bb90eac878e31e131ed10e7c82585f812fb0975848230c3dce16d762047ec262b4e1e976d84c7e7c3abe680ef584c24242a12f2090a4482a2415ae1457239e9cc74277a097d0fbe914ec37ce08870a438721c150e16870e1287ab414361e1b0a8d82c6c3e362ec904ad85b6c37b6173b0edd879ec3ff60b4704e3850ec39761fbb09e38536c3a7616c70add85fec2e3630a13095b3b8410724bc90a8b85014162e0ac54d04ae824aa561e150bd2a23842a91ba098f0b8229484059a098f8b8d8f4e8fa1f252a9562826dc36715af904e08242dce5c9ce904c2bcc3de614730f39821ccf94d82098a33b1023f81314110be382e9c13cec408f604c23e56fa1ac09b3c1919b4142a7c4d3a876d02638621bc70acb87b5c2f2ec40984b0b10c308130b790e4a877e43c9eb7d10fd0854dc3d5a8809bf718bb248a75b0098f568c7d46512453af004c70945d91a0098a9f824241626eef109de87bf5a7e2098905538525c28ee1cef050f82c7c3e1214930b49827bc2a1e1e2d04b0873e43fea1e552e2685ad4282a082b122893063a7e3171d0589a37c429860ac309ef8763c3c5a09610ffa87954ebda2c510b5a637c63f2e08010484ae7c438221e110f4487d9c3f4e1e2d51786e7c6147e7b4150f882c3c151e15b70f87878b43feae63168d8b38c4e18da1f1ebf0850fc29bedef105bba7bc3bde30961340767bc612c2e8e0f778e83c416f21df909fc87be429be09090f16877bdb5e21489050b87fd412c249bced78f2bc42dce1d8f0ffabe3c395e308010484b0bc438221e110f4487d9d45e31ff5563870bc779e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa39059b85f5ce582c8d8d51cf87655c82148ec51cc5f9c2c2e17e1746c748e7047209ad70ec8723c161eac38c11cc78dc89eecc38de1cc55643da21cf909f7a50e358731c2d661cc5fd52802780f2c7d8cea5d8619439dc1cb036410ae1c670fefab9043a6db839840085c743a1a83d90f4a872543bf21ef97f2c826b5b2b2b7d909fa824fd87b2d3d905ca85e543f2a085505cf8f3942c9e28711ea86df662e3a0b1359ec8530c2d861ed70a4e85a74399e7ccd09d78af74158a17f50548a11047679b3d98f4fb4f67d3b21d4f0fc7870b4ea85c3d98acbb596307b31c67042b824fc3d3ecdd90a16a4504c9edcdd9ccec84fd4101ae63168d8963edb3b21eb304d9857942fca1415275076766fb4e5076ccecf7f4553b1e9d98a1cadf4353b317f524ffb46c4f2edf1d98fd085fd43d3e093f776c7876627f2b4b0d0ecc20041282cd58c0ecc20042e3a0b130fff82505edb1eed9cd6c873e429f2ffd14dac7db662a821d41057a85a3439ba39f0d36cc50042a12d3310488854443a22a658cd6ce33647fba82d946588542579b20a490fab85f9c6b4a5247267b8256b05b3142d04d69dfdb79b3acd9051f820fc385a5246d66cc74dcfdc61fdec66cfe36411ce1f570f0f87a3c284a13f90a5b826b5a661f8d9c7e8a036581b2c8d9746cc585c27f28b58e46cf83643d2a13f90e8785f5c63ea148ef06cc4fbc38ce9358e06cc26b58d8180d98400874343cdae3592c7da6d6415223f571c898750576b233a90af586fac28e615730495878acad19bb59858e956447aa19b5993caa2d6427de1c6769ac62d662c2e17e704d6b82c3a6b37ff549ace42c4111de3598a16993dc5c4a1c2d15129e3dc391e13f969987b566115a13ef62ac735663a821f74c6acc2c44112239130e108f40427b23ee9055c71567dcb21e950e4a908bde2b1d959851382e9c16ce08e704f3a5f443a4df1598e33850042a1281590a98874c438121d36c0acff5043a6dfe598f1b84f5c2d6e14b765cc7b9671962f658d72cc242416260b6d33607d96638ce08574b2c759676fa20916cb2cd4c3c3a6de6599ad285f9b4cb31f790a7ca62c30cb30801048482744392208910ac48e44c2c421628c52cc50042a1217135004a2724285a8f6967f4b9e642a621d310b98829242c9209d70ac085e04171217970e2b828b42cae17e70e12908bd833235a50e0487b44112a522f040887bf4e8f65ee32df282d1c2e8e1f47050d8786c2a360a0704038571c3bf65b7b2fb985d4c5ca215430b7a87bd43899e799cecc87d14278a1c250b5b878dc3f8ebd990aa6a2e651fa1cb99f60487f5b173315370f9b852dc27ae0a372167870dc39f21ff504b0b36637b331537051685cdb3b3313ef0a9f870fd4b31cd99b1e79f53cc4f67c4d0435851cc15e6714ed2ccf666438ce088f0f7ead2c43a6dd9998aaca466428221ea704738279c10ce1ff504b095ceb2333e6990b5baba6429bdc1998e6385b1c1436151b05a38721c8a76d000d74cc28b43f8e1f370a5b828dc3fea09612a4d79a662e3a0b136d8c87674173a14c30e6185b0c132615930b7384f7c157e0a2d0f68a2025ca3217bf04b0908bc90761cf90ffa824bdf1321ccf3d7b9e1ec2de60a7304a5a1264275ecae10f0a90aeb09330ac552207e2676e322c9517929d1ec168e17470fa38286c3c36151b0f5d85eec398e13bb0abd944cd3282672b09d787dbc14ca1d190fc28752d7fd20b4adb8cc54242e261f7d229d8221c290e1c870543b04642d0ddb198a6f828b5ca321ed104b0a2864845ef519241db646449da1def0b8e82c4d9a32099d0ace8764c3ece1ff5207b734663fea146739177d46614ce08bf0df787fd58061e5198e8a822548f22453b25dd9c1ec167dd9198a8485c4d2432483b0fbe914ec110e14870e4382a1c2d0e2ec9608cc286c3c36151b058d87c6c37b6173b0edd879ec3ff60b470b038536c3a7616c70add85fec2e36cee1041c954ac3f4a17a50ba9971ac2a918a198ff78799c3b7e1ff53917648662e3a0b133d4984fd428ce1def2b9d826742b3a1dfd0dfe876fc39f2422f241db4004592a0a2f05a385d1c3e8e2f25050d8786c2a361ebb0bdd8731c2776157b2899a6504135e672b0eb79e3b41096144b5ff4c51cc14e60af30a45871cdc951cfe98400824243fda14810e40870c439120a890be38725c12ae0b57056b85b5c172e145705168295c37ce1c253d1d908bc142ea2e90f68920ec12c21cf90a8ba0ba503d23bc9680097b8ce07a7293164a82d1c2e8e1f4717928286c3c36151b0f5d85eec398e1edb09dd8571c2af61dfb2899a65043e2e6b3b0f929642b03d31f7d229d8221c390e0a870b438bb241436151b058d87c6c37b6173b0edd879ec3ff60b470a6d874ec2d8e15bb0bfd85c6d1412cee1041c99cac3e2e552b0f929aceb45d31d15044a902eb05d3c8e9229d8221c390e0a870b438bb241436151b058d87c6c3b761e7b0ffd82d1c29b616c70add85fec2e368a09677099cac6c79c8e9e8009c0f4592a0b470ba387d1c5e4a0a1b0f0d8546c3d7613bb0abd944cc6c7a715b0e789a0eb1ed30801048482de43d2a15150f8a872543bf213f90f7c86fe50ad214810e40870c414621e310be38725c12ae0b57056b85b5c172e1457050b8785c145a0961052b86f9c845ecae1058b82294158a15690a829080cd0fa1e4ac2b4c5c741626ba690ece82e74118614c30b618264c2b2616e704f387b5c3e3e0b7f09ef82afc3b1e1ccf0497828b412c21ff50bdf85adcc3da422f3c3db2b842de613af053982b141296a440dd34ec2a590d21dad0ab382d9c2aae0af70e0f87e7c28fe1d7f0b6f85cfc151e0b4f0a17828b412c21ff504df87cdda002422f05a3b2b84143616af0f5d82b14280a64fd55b0879cc12de1ef30e8c958ccf0f5c869cfd482a7c2bde1bdf0bcb8219c3dbe1cdf0abb8277c13de1fa7420487c3b3f5308010484828b5b1e21def7454b58a5075214110e08828442c2216a705338789c3f8e1e670a9382584845e15d1657085bcc3e4e) (ReplayFast.packedGroup 6 0x1fa564428fa544542d2b90ba9851d412b61bed056a8286c3aba1dc71bb4685170c8a1dc50a1f877bc3d52ae45051f824fd6889ae4584008242438220a110b0882c9c294e1e271f4087de46fb986458f8e8fa55367222a1695c8b65558f21d957520851d412b6155b056a8286c3c361d5d0a9d829ec140e1d870bed87cec10724f035582826f41059b4458fa2870943b8a63010f4fbe1142a2ec104fc22c7e5c16ee088f0bbcbe1e5e08a1bc97fc2852bbe08b08010a57829bc14ca80450b4082245f9718045dac28cf33ff0b15090f8e87fb4445e14750e3a82b543abad585050d82a6c3f361f5b050385c1c2da215490bd0876c4137a313f0fe6820b42ab61e8d0bf68786c3fa61edb09e482c4416ee088f0bbcb6d0416263c991fee829bc3f260a655ac2c72944499d5858a848256c627e1db121fe88a330b0bbe0574c2a6614104a457accc2e5215bd09e9858b8985c543c2a1fa5644288a85a57217530fb88256c37da0a1b0fcd8576cef2dde858a8487c742e26d4856642876243ee282850b6a86ec5620a313f050d8756c16b61f9b0aed8211c398e151b058d82b445c0216470e7d8bf8428ea1753051a8c9d3050b14010b208706c12360a1b0a8d9d2a44519cc858a00bd9e5090ae3050b2075217c012e104ca42c771439e2f4797520ab1e3090b1c1b14cd8286c384a1dc504adb4214627dc8858a8485c542f4a28250aa474216280215097082b8c142c824f830e0d8586c12364643050d8786c2a361bdb0b9d87dec3ff6143b05c3874ec2d8e0a59041c88ad42b92ab05056a89583560b1f1d0b89875743c320a350b5c87c0de209e3058a8487c742e2616d558828286c3eb6083b0a9d8761c398e1549052c820e45c021f911dfd820643aba0a3512f2851d4750208fb0f0d87cec98de36957882c7e0c506db1058f8e87dec41f6cd40f082c221c4dda8c04e082c6edc2a5ea7790b076f816280215090b7e823f45d0208870e4385a1dda720a1b0a8d87c6c2e2a095b0b9d87dec3ff609470a6d874ec2e3608390b2085b543762313f0fb8855243f221eb91b4a8710c134608750f6685933d80b15b97c7cb5fe5c1f18c058a008221c150e1687050d82c6c3e36089b04ad85b6c3ff61d0704a385fec2e363e3f0b206201637620819189fb35042ab60a1b0f0d87e6c2bb6083b0a9d852ec3e7635e90f2c890fc2d720acd0b3c852a3aff314010f40858d429e2fef960fcbafe43fee847953bc82e3bd7f39df95efcacfe44cba1c2519cf6cfe63e3a1c750a3a82b553df21d5d047285344527dbdf9f69c85c546f9d9df98a8485c4c11fa2e8104438521c390eed39050d8786c2a3617150ecd8256c37b6173b0eed8536c2d8e313f0f0c876c414a2154904dc853445fc22606e0fcc77ddcef2098eff7cc20942b3209fd2ea467be62a121f1d0b89a0be414361d9b04ad86f6c2e76313f695c878643b6217150aa4829446f9e08db056d826e43aba1e1b0f8d87e0c3e06145905c387b1c506d82f98a8487c743eb614bb050385c1c110e1d870e63855243aba2e010bd28560c28b2e9792d1f895bbf1f31fff47bc6e3e6280215090e0d87d6c110e1cc70ee3859042a9216d50fc8b0de3c1f31fff57bc87fdc3bfe847953bc82e3c104a09fd1f156bde63ffe877947bcc4fddaef2a77951bc75de63ffeb33909ff79de7e6f2a7798e7c8b84d80f1877985bb858fd66f2937904478709439f21d3f13f7b01e3e6f3cd3904ff6cde6104a09fd189d64de65d922e8110bd68de64eae2ef6e1bccba045c023bfb10bd8245443f59d798a0087c743f2216410b0d85c6c3c361f1b0b0385a1c5d021d5d1e128dabc2b062fdf045c8550bd2f315090f8e85c4c3eb614bb050385c1c110e1d870e63855243aba2e010ba985e9428b21f0312b78550c122a29c0fb3cc76c437624f82eb3cc57ac1036f3b8f33cc2c4c3f46a8790fc9619e6280215090f8e853c43ee216410aa485b54376209910a1082864107a1ddd177a8593384f32e812e7f91e44112aed38ee3cfb4e558f22e8177a06b1e64cbaed39174088c93e8f32d951700850042d8e79910a8d87b0478518479e69c85ffbf0f3cd390e9f6e1e610027f830b1482c843ae1a87989f5879cc2ce6f0799fee82a2c38d6724d2bca781e638d6f4b8d03cc5fd580f349ff715c601e721721c0effdce2ee42d6615b367dc875dc37ea99b8e7dcc200412121fff7adcaaee437eab5390518824c4132e09570bab8535c2baefab154c46aee63ffec2b90eef62ee6f592bdb8f9dcc5c7416266eff0a3187e8c2f3a1f930eb687294abfdbdb9e6dc8537df372edb9ccdcbd6e56a71cdb98fffb56e429adf5b98fffa52e439cdd5b98a6fa66e5f372cd394a5c8575d6a71f9b98f62829f4d2a2a9b8ccdcc709c102eb538d4dcc20041212d1b90e0882845c971d1b98400824256a7216310498a0ae42e3a6cd1435c8218c2f3a09550f9a82d343a3a15ab05d5851cc3ce615eb38ff9050b0d730b130a0982bac3dd614730f39852ac2bd60bab04669bd441639d2b98f968a095ea71e2b98e7c8ff74d5edc2b9e69c85f7b057309612a247f2e639f23fdd197e772e69592764331a88504c2b563e5138ff7d2e63dd6724d0a09752e63d8ae4b8ca5cf34e43bcde4b98e7c86f4415e61ef304f9851cc3ce615730435857ac3dd641430bd59c934c5fe1412c85cc7b8d7671e0b9848482c4c7fba0a610e39859cc14e61e7304d58702c2c5613eb0ac4859d4294a602d0e4888474449a1e0335d488af3767317770f54b34e336731e7b0abd8286c2a361f5b0eadbd4e36673cd3917d574ce62df25ed2c99cc221c390e1687050d8546c3e36145b0a6d85c6dc001ed398443880947121cd398fd98267d2a71f5399ded854236a7352474718ab0232a73163f452c874d42dfa1c3f5c9c7e4e6e4f61588dc9cc54fddab21f970a33850fc3bde0b7778ec828fd78728fd1451c84fbd3c7209e70b5b8763c135ae1d8cf1cf18e416f2b6390e9b826b56962088edb1cc209c124e09ad2f8785f854db1c6398e33b48e581b2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13d90b40870ec38423f57050d9c0651ab2153b5fb8820e3052b1fff04f2853e4ef520903258e9fdc3592b451132bd87fc438361e4f050d827a42b4a6a28d24ae4c55b12a1fa10fb08a75cd41dd89584008bdadbc2a47031004982a4d41eab150f2782a447eae1bd10b40875055e2aa36504578c28464c27df4d78ac2295d62a1cdf14cdb4ce4dbea1bcf0e3785d4414ca66790b0a934343a3a66c30e657ac563cdabb58d58ad15ec6eea09e90e6f871bdcaca08aec98ac53e43ef21e4f0de7b7455bc2a470313fd774568a221f610e0d8a75d9a2b0a1b39489190bea2b142d0a96824b5922a1fa15c8ab14565926f164c28ac6f7c2fc20b8edc8ac73e43d5217f5391f828157c81c91597b5899743da2fa156f0a8beadc22bfe1509fc82e3df3ca1f0eff0ac54fddc2af164ef0ac721c4d92ed38f70ae38543a2acb650fef63857da72dc79174087f7c111e861510d769856435e61df430ac6ec4971dfa158aac854fc3d52b9e505bc87a543e2aed395eb285fd412121509058985c4c3ffe95e50e5fb4ae4504a155b0ead8786c2a3613bb040385aedabca0a050bd89c8fc14c208611fee821cc38e616730a39829cc3ce60af305c587d2c399615cb0495856ac3ad61cf30a25826ac3ed6158b0b1584fad67ca17f90a67856e4152217d90de8884f43ea21c290fc986f242a3a1fd30aa4859b42ea66b870b5195acb67cb0909058987ffc28720af90dec878bd6bca1d0904b285d442c2a1bb9043c826942e324528daf2c84746101d5e58fffb13932bcb1df90f7cbe7943c9e53f70de77e7965d022f44dcf2eb395da72bd650fef87ffc504a17f54d728777c39f2c4e50a8485c4c3ffe0a050bd89fdfce47e15a505d28769410c23fdd0a6785d4c2a9208730e3982a443fa61bc90a39829ccda1a3e98cd72cb80439f214df1740bb194140a17b1391f9fdfc7fba15a50439b5494129e14730be782a445ef23ddcd672c56543a2a08950bfa87ffddeca1cbf0e7cb3d9589cb1daf5f20be3967fba08730e39859cc28e60a730f398732c2b96092b0ad5875ac2fe6150b0a2582d2c3ed61c0b0ac584fad1ec9ef658fefb2d9429bdcf658bd896b7b1ecb0b130502b82e44fde09650ba88585569e21ca50dec87e4c10f2414f0ef682a0d70f1cb65e13cac89316cb47037eb284f643bb21d2f0e78a259346cb1f0f045791c0dfacbad653efa6f596398e20251bc8675963cda4e0ef6b2d2bfcd38dad658e0d89174143614f10fb88256c70a21e08f2b2c24b438461e6d233692b2410260b1d0ad5876ac28e60a736b3c6259648ba6df4f8b2c54b429bdb1658a39b6993a2cbcc650e068ba04110e1c870b43a4ce41436151b0f8d8226c3b36145b04ad86f6c3ef61ffb0a6d85c6d4ccb1431433c8c4fc3b621bb104a87699629161ccb0575853642c2a1ca50f02b99e43fc5d2658a008542414e2313f0ed886ec42a9216410de4870842ae1ec658e9a858fd98cb381f5912bc895224a81416fd2893b42fea1ea96c3287b45e74a17ceec32c28fc127e143f4432877bd1f49886584008242438220a110b0887c9c2a4e1e270de8822942ad22db8efd2ebe943c1e16c50bc76be963d8a0ac50bd763e963d3e094f05bb87e5c111e0a911e4c852bd898233a904528ff745ef2224d179c8a4655cb24d9ef9d2c7c742b72339f6a9287d14122a17150ee2bcc95a90a3c254452879042daa1bb10a3a828d43abad8a5050d87e6c1076153b0a5d879643fb2243f0f3c97ffc3f0615510e6887d4c15461bc90fb88c4fc2ab61e1b04c3870f412d21ea9040082425978ac6a50e0885a243ece16e70f938529c513a1526e352c77bc1002094f515282c3c3b1e1e0f050b87a3c2b6e090f04528cf34152229b53abd68a97f94a1e9f3180bb293f94b08010a4082d5c61d60b16f652c5c74162694a50ace857f4135e43110eb7652962e3ac4a505ce8aef3894bb8a50bdb8c27410edb8a5d3bc874fbb14b089b04ad85b6c3ff61d071cef6229628021f1d0b208706c2c36091b050d8786c2a361bdb0f438216c28761cbb0b03874ec2d8e1c190feca1c9428ea0ad50eae8560c5fbd87258f8e85c4c146a1eb50eae8b77c3f061d8311bd870f3e64b14010f40858d429e2147570928221c290e7b87050d8786c2b061d8304ad8581c3a8e0ae3171e8c4fbaa4b14010f8e8bb24c3bed2b9196f8256c3d0216350a788286c28eae125056a878543aba15833814644962d2a2d94f092c54243e3a814119cf851d415aa1d5d0ac1851650c4a0915149f9811cd03214d1050d8552412b61db1189f61897a572265f0ead8286c2a3628bf2c14853b43b626b86f912c50e56849b2258f8e85654152a17a918508bb247d2a61df0fad8bf1465be0a1b0b1a853c428ea0ad55ca06d097284a1c0d5de065096280217f54ea2a161526f21f450b4a824542e2a1c250ee2b5214673e3c254ce2859043836161b048d8286c3c36151b04ad85b6c2bf61ffb0f438711c138e085b0eed850ec3976160709e38536c3a7616c70f54b2f15cb8a0aa75f628543b978b0909058982eb42f5a15670f2b82bdc3f3e147f0abf87dfc151e4b810b57825bc2b66151d0ad582eac28e61e730439bc1e3cb8b14675f6282c3c3b1e0a170f47bfb1454a999c58a8487c742daa1bb15882851d414360a355c7c875743b121f710581a2013fd8b15b376026fb1639f21def0fcbb3b142b66f878e762c7a7c2a121f1d426287dc413e236af0aa48734428ea1655056a875753af2158309e4875e5aa82166d0a8c8dda43dda151d0ad5876ac175614730539879cc10e6086b0a9582a2c2d562ddd05bb8ff74a1fe16d90e96824fce49984c5840085c743e3a1713189f87cc43b62f679114686f24595e0a350eae8b77c5ef60b03041e859e43b0609690a5485d4c3dda17d30b36854742b561dab05d585eac28e60a730f39855cc10e61bf30ea5857ac12960a8b04f98f3742ae269a90e34829a42bee17f70bdb821dc281e25f30a826751628021f1d0b89870843d0216350a78bafe57bf2a1450b8a852543c2a) (ReplayFast.packedGroup 6 0xb9151fee821cc38e6167304b9851cc14e61e730ab98732c2b96092b0ad5875ac2fe6150b0a2582d2c3ed61c0b0ac584fac2c96d26547b287fe4732a1d2eeafac200412121e0f04878283c14ca08a5054885854ba761fd10e6582b2c37a23f571c89851cc14e617510aa08202c3c166b8eff7ac223c280217790fefbb1950b0a2e810e1087a0429e20887050db56143792f044e37ac56e575eaa7790e476ebd735eaa77913ce66bd7a2ca27ef1276850e5d8098af58b1fa4dd3e5eb1ec529fb6cbd63f4217e104c7b8bd63d8ab914d17ad0644a48e708368ba7f3d63d8ae2d4de7ac6fd5f4aaa0d56bbaa33d4a48e98f4c67ac6f94102a24d104058702c28e61e73057587fac38d6b17538418504b31eb42c731a8906449592c7d50f39856ac3b5670830ef2873143fe60b2b0555851cc14e6160d0515854ac1036167558bab35d42fc5d7758400879b43caad1b169ba98d44832252470ad5876ace1061473053987cd41456152b673a74dd6102a8f54c9bae5f543fca08150f72877943d8a16c50e62a39d437ea152d562a735d6100209090b8eba5d42c420971041485a042e9a09410ea086f5411ea1cdd0bce7a5d6100208cd0a668fd243c428694d8baf57542e39d1758400879549832d1b10f9a856ac3c4214730b40874ac2a822b697d58739d63c42c694c73ac20041212c235605a8553514ea1fa10bfa927fcf01e58fb31a88f3a43fa215ab04489f9eb14eb080104848bead70ea13f913ca877e43df217f524ff91fdc1522160f2c7d98d4437a23f570ba8856ac3b5616810a39829cc2a82080b0f05b61d370ebe8750447761d62b120b6d0a647a1d7af6a1bdf047786ebc13fa90755e5a85afb20eb16ad0bd890a3c8106200909ec8706c48ba0b9909f48286c2ee24f8304ad876a441a9d7b58a8485c4c3fda96b50457871bdab6a470304438721c2d0e0a1b0a8d87c6c12b61e7b04838536c2d8e171b1850ba2045c0215ad0bd88202537aa17710b51855242ea61da524e8756d6280215090ff69c325d4aa33550e1d828ec2c761e3b050d8786c2a360b1b0e0d87d6c3d761cc709dd855ec2a0e64ff1850ba2042b5a17b1040485dc411e215490b208769427d276fecb5ac27f5856a1d2f7d5aaf2d4395dfab58b568bb247d2a3355106a856542f5230a132c38236c2f320b990f0d85dec6f69c2b5de5a87f7c2d5abfd0de5ac79b42fea58fb292398d442b561dab0a39829cc1016090b0515854ad5169c4b58a008776427b2e8b505cc84fa45001e8b5f7e887c73516b08010484b30e42ceaa1d90b408fd5c39223441432c702d63ffec635639a877fc377e1ddf0ac7876bc2ede1cf10a568bdadbc2a245d257fa00c4d38dc735d99a87efc37be0b8f0477873c413fa14ad09fc8bdac48ba4082d99ae98d4111e8135056f822bdba6a7ac92c7d9491d9a69dd35ea2a8737dbc2a3d0f3347734d610021e6d058e856ac3b56147305398202c12160a2b0e95877cc2a561f2b15b4b30e42ceaa1d90b408fd5c392286594d2a9fdc42f861c8cc09ac27f4107e14ad17b5b7854c1521dd945b28c28429b6151b048d97fd4dbea1d2ed31ac4fe56729c6358fd0a14542feacc392c7d97065946a2795591a728d63ffe1ddf0bf08563b646b2c930f879503cee923d0f3507708d6285a162d049687ffd8a2a84350eff87efc37be0b8f047786ebc2d7e2f6b09fc827f453362ca8c21afc5959faac035441a8723c5ed6de15132eb8453106b09fd2047b80d46fde2f6b708a780d6155e668f1972700d63ffe1bbf0e5f8563c3b5e2f6b6f0a8a66ddac9cfd58f4a8beac27f2f9e5769c8723b2faba655122cb69555ba9c7d5a0c892b24e106141338ff8704b37ab14010a848221c390e1687050d8546c3e36095b0edd8536c2e3608090bb8823c42a92164109f496b235bab083f66eaf0b542feaa0d5716aae753abab08630bce82c4c2f4671ff0fc98700cbe81b9d58f5490644959242c731a8879cc2b561dab059582aac2ad6147305398583410160a2b0a95859d42e3a0b13436a8204c382617a3043187e4c2f3a1d6d0e01823742ee986d5848485c7416261fff38ff8504c3eba1e7d32ff824f411a6174d30168d103c5abae551268a795385ab1e6d0bfabf3561212171d058987ffd41aa8f5520c892b24858e63514eb2879cc2b561dab0555851cc14e6080b0a0d854ac16d6d0d538ff87d742f86ed550bce74356102617a30431bbd5341ab15eb0bf5851cc16e615ab050589344c6a1ef55858987e4db6aa8f558b5486f9449a2080b0e05851cc3ce615ab057587fac38d68554edaac20042e3a4191256490b1cc6a29d650bce879cc3b56175d046e84fcc11560a730b46854ac1036678ef6aac7e4c2c7a093d04f688d05e2aa093305868240cc4f22e41057a615563cdad955240785873b2ab171d05898204c38261e3d0bd1b80c3e2ab0909048e85d342b561dab0b86851cc14e677a90f05989e5f2719e55a08e9c935b971ae558e058282c3ce60b730e359050dc0f217eb38ff699562a9af5150a9fae953f4ab1bf5452a6e957e8aada558dfaab15334ab9c7104007a9563e3a200967e884f6314ab925512689d43c83227082c92ac5c7410161c0b0a39879cc2f9616730e3598944e1067a46d62ac7aa493fece3136a47d15728aa803159ca75156295a540eca2ac5c743e3aa3950a56ace542fc22f6b132eb785495fe60a90f5485fd483224ac953ca879b53aca0b1d0ad5876ac28e60a730e9587cac56d27e0f0bce828f43c7a1d5d040986fa4384614aed3cacbead4c2a1fdec3cac7aa540f1fb958b8e879b53aca7e0f0bce878f42c7a08130be1a0a53672b1ea90bfa927fdc572088ed1cac7ffc3bbedd950aac87aa5ff71dd958f8787b441002171d0f5485fd493fe41912c7d92b25492a540f0f96879b53aca0b1d09de856ac3b5614730539828ac3a56152b0f9582dac56d27e0f0bce828f43c7a163d040984f0c2f861c230457ab255052acc397d4a8793c15223f57634ac59d50d2ba1d90b407ea561002143904f48569503b2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db70ad5876ac27f209fd0a39829cc1016090b0515854ade15a08f70deb820942fc267770b5690a3c2f621fb70b62ae75314db1fff4e368739c15ce14d70e6b8747c2abe097f7b968563dc31a0ab6ce36c5005675a14410a0885f1c29ce15e70433bdcb4832252472c7da8334c6a2a0d57ba48249c2b561dab0f3984fe413fa1473053982cac1556080b0485828ac2a56081b505687d143fca1ee50ef285b14398ab17504138229c394e17e17b56b22b42c1a16670b5685ec4627e0a71046695dc42ceae974d9d6c7c742e26ff2d0aac84fe43f2ecdad0aae8254c2aa61ee704ebb86343d6dcdad8a00b1ab414821bc7046b85e5ca48e58fb506698d4541aa09fd0ad5876ac28e60a7304058242c1456152b505687d143fca1ee50b62873142fce1717044b85f85ed5a35a50b56b22b438adf6ad84ad82d6c14360b1b0443878edd4a9c6ad8a0087c75515a14550e2a8769c3dde1c5f0b4f9491cb1f6a0cd31a8a835413fa15ab0ed5851cc14e6080b0485828ac2a56f0ad0ecfae7542d8a09370f9785f842d5a14750fbd873ec14360b1b0fad82d6c6142840cd456c70fd1159c8ad8f36aa2d3115b13ef70567c2b63cdafcd50ff287b955169e0adc056874db415bb9d50f36bf353015b146770c67fcb76e5ae32d7b96870c4392e099704ab85d5d8e59f72dfe7aa83336e5b161704c785a3c3a1e170f6396f8cb5265ad32d0fa287f943dca1de50f6285b14398a7ec9050ba39d3a65b1f9766ea64cb63f2ec8ccf196c200412121c110508b52e43c4dbd2d8e9a8519c12120b137a16b88b5245a1ec5053ebe4b42c4a1e25058f8258439f2534cfc96c20042e3a0b1379168530c158616c3056b852742d3a7329204e94da415d616eb0f75827ac28e60a730f39855cc10e61df305858252c1756142b471882c742d6a0ab505b6855542d0216b10b9097c7415b213e5047c940b3e45bbdb90f2bad334eb59922df616a08b3c45b0a770f7b8203d3371822d8fff857fc29ae151f0f3fbb6e3d85bc4cd5466b34e4293ea18cfa16e23343dc61f977c16829dc3dee080f5e7aa8333f05b1fff5416857fc2a3e1e7f562a6a0b7605a093f0a1f877bd79e9b02d8589b3734118609930ac98279c3dae1f1f0baf82dfc2dfe17bf0ec7a133427f21ed10b5b820943e5a637b2381a0f343f4245110e0d8246c1436151b0afd8711c2d8e2e012bab87de429f2092f0e6796dec4b0183cdde668a66c5ed61dd909ec99a3da6725ad6e6e6c7c742e26f9cd0f2e8754c16a614e7046b8587c38fe898cfce6c242416261ed16666a7335919a0a250b12824943d4e0a970a0f85c7c3e1216930a8787fbc27f2e2cd260c8747437de0a37041287cb4c6f6470359668713c29f20a91796687e859c622f6b09ec821cc12d2147305c5878e3e59b6f412e0c6cb37799a4511668a8706bc59b15ab0a39821cc10d6ce313c786f3363e5ae0cd22bd67336eb5a43877e38856ab999b1d9705778517dbe99b4cd8ad5851cc10e6086b47189e3c3899bcd390fbf613362e3a0b130a6182b0c27be409d055f6a3379a721bfee466c56cd419988cd8fffb433500f21bf6e866cbeac3d52f878f066d8dec8e05a0cd8f71b06353b1a1777042bb7d372e9a1c9509fcb76350f2a168f0e8785c3d15ea17d6cba6c50043e3aac4d0fa287b142d8a1cc50bfaab155aa9a14550e2a85e9c3dde1c5f0bcf824dc2d3e170f0a3785f84295a1cf104fe851d43ef61cfb050d82c6c3eb60b5b17ce7553638ce14010a8485c4dec9a146d0e36859fc2efe1edf0adf822dc2d1e2a170f57855bc2fc214ad0e789c325896a33550e1d8c4fc143613b10e0d8281c2c8216350de67d9363a6e14010a8485c4d15ea1d2505928247c113e15ef040f8743c3f5e0b2f0a5685f8413fa1cf13864b12d466aa1c3b189f8286c27621c1b0bdd8590417321e44d626c7aa5109a17f5562aa1e55b09a1eef0e2f85e7c126e169f0b87b51555e19d84d8e1f84fbc111e1c6770c6874db109b09090b8e879b5a31a17f543ca963ec83224ac94eb282c742b561dab0fd5851cc14e60b730405828ac3a5608cb0a9587cac16d609cb15b4bee54fc1ecc390bce878f4102616750be18708d43b239131fab82a44392209a50ac4989e42c29dd8dc3ca8249b3b1b1fff0eff82b9c39ae1bf70e8f8557c12fe1cff0ddfb66342feaac5543caba6342b1dd98d8fa2a2bd4d5fde98d8fff82adc104af454c4c6e8634131ee18d0e5b7463637eaa2f57d2a78636104a8af4d0c6c5565ff71c18d8a16854b4125a17f50f8e85c4c3ffedf0d0b2e8797412ba17fd0ffe8200c3aa60b530a738235c39fe085d0e5b84efc2bbe14bf457aacbd43e8a1c95054a85a542e2a08250be287715d8ca098f0ad782dbc277ac48d0f54b8bd439f23fdd13f7821cc3a320a6558b271236381a0b430e238291c2c8e1e47050d8786c2a361f1b0e0d87d6c29360b9b0bed8201c98de1d5b0a7d8296d4cc9df0d8f5485ddc133ef70cd786c5f84104a09fd1a5d7dc363ffecb0d05738735c3a3e097f055ba2bd43e8a08250be28563c3da21cf96af272c363a6ecd0d0fd0bc5942fc2dd0d4186bf435c5ea168ec186f8bd4124dfd0df17a8585d3a19dd0df17a8743b3a1b8af50fa2ae454111dcd0de88682de4392a13f90efc87be5321ab90d0bcb857bc3dbe8af4dc86c70fd921ab10ccc86c249c2e4ef2f50e937243613aee6591c2abe793621b13ef49ba74436387edc0d0412b38357c1a17974f068a6737c1bee0d0a6fa783613fab60cf706c5fbc2cce9374e706c207c5cca165749ba6d836280215090f8ebf0343a62173104ebb996412b6155b05ad8286c3c360b1b05038221c5d3a1e3b0e7d8f09415aa1eb5186287763f81b1c6709f7a2bd3b81b08570e33854fd881a15ef0f87a2bd43d8a5ea90f68ae45439f2f8e4e206c4fbd7019840d8be285ec43c11b80dc57a87d14152a17150be2877158dea1ed16082a0034391e0aaf0bbcbe3957229800dff7a893b5abea1fdf76328ba04110e1c870b438286c2a361f1b04ad8536c2e36) (ReplayFast.packedGroup 2 0xef785c7566da159d0fb382d5dc6d9b36d8fcb8519c16eea36cf1b6c28fd46db1e9f0a1f824fc12ea1ea956b6a23342b668d6cd6b6e23342b66d56cc6b6c5fd43dc6097572b6755b63dc6162d60c6795b628021f1d0fffaf4b514da16690f348709c2c4e08170e0b859dc13ee1bf70ebbbdcb4a48e58fb506698d4541aa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b48 : f 48 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 65, 77, 78, 97, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 48 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 78 ||| 2 ^ 97 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h65, h77, h78, h97, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R3.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b38 b39 b48 b96 b103


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xbfe).1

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
theorem Packed32Bank.L2Proof : Packed32Bank.R2.H2 := by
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

end Packed32Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L3Proof : Packed32Bank.R1.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b32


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

end Packed32Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L4Proof : Packed32Bank.R0.H2 := by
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
  have b48 : CertH5.Sinz.extAssign p w 48 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b48


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main (Packed32Bank.R2.main (Packed32Bank.R3.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof) Packed32Bank.L3Proof) Packed32Bank.L4Proof)
